import { catalogArg, diagnosticAt, primaryLabelArg, relatedArg, suggestionArg, SourceDiagnostic, quoteSource } from "../diag/index";
import { jsonObjectGet, jsonArrayGet, jsonArrayLength, jsonAsString, jsonAsNumber, jsonIsArray, jsonIsString, jsonIsNumber } from "estatic:json";
import {analysisJobs,profileBegin,profileEnd} from "../analysis/index";
import { forkWorker, finishWorker, waitWorker, temporaryDirectory, poll, pause, terminate, readText, writeText, remove, hostError, progressDetail, environment, contentHash, syntaxIdentity, publishRecord, readSnapshot } from "../platform/index";
import { attachModuleRecords } from "./module-records";
import { AttributeKind, EdgeRole, NodeKind, isCallableNodeKind, isExpressionNodeKind, AstNode, nodeBegin, nodeEnd } from "../parser/index";
import { EffectAnalyzer } from "./effects";
import { resourceType, resourceSubstitution, resourceFields, ResourceFields } from "./ownership";
import { nativeNumericLiteral } from "./numeric";
import { ModuleGraph } from "../modules/index";
import { BindingResult, BindingSymbol, bindingChild, callableBinding } from "../binder/index";
import { CheckResult, NativeCapture, BorrowLease, argumentParameter, readonlyMethodReceiver, getMetaNodeIndex } from "./model";
import { dynamicType, looseType, bytesType, memoryMode, memoryInner, memoryValue, ownedType, borrowedType, readonlyType, semanticElement, semanticTuple, splitTypes, functionClose, functionParams, functionReturn, argumentType, fixedArraySize, fixedArrayElement, localBinding, genericBase, genericArguments, replaceType, canonicalSymbol } from "./types";

// "#12" o "#12<...>" → 12; cualquier otro tipo → -1.
export class FlowFinding {
 module:number;node:number;message:string;root:number;
 constructor(module:number,node:number,message:string,root:number){this.module=module;this.node=node;this.message=message;this.root=root;}
}
// Caché de los flujos por función de cada módulo (#344). Un módulo se reutiliza si
// coinciden su clave semántica (contenido + interfaces de lo que importa) y los
// cuerpos de otros módulos que su análisis reprodujo con precisión.
export class FlowCacheState {
  enabled: boolean; keys: string[]; ids: string[]; tokens: string[]; hit: boolean[]; findings: FlowFinding[]; hits: number;
  constructor() { this.enabled = false; this.keys = []; this.ids = []; this.tokens = []; this.hit = []; this.findings = []; this.hits = 0; }
}
export class SafetyState {
  // Estado por símbolo, disperso: solo los que no valen 1 (inicializado y
  // disponible). Antes era un array con una entrada por símbolo del proyecto,
  // y cada copia del estado (en cada rama) copiaba cientos de miles.
  // localsZero: en el flujo global las variables locales empiezan sin
  // inicializar (0) en vez de 1; así no hace falta guardar una por una.
  slots: Map<number,number>; localsZero: boolean; paths: string[]; resources: number[]; exit: string;
  constructor(count: number) { this.slots = new Map<number,number>(); this.localsZero = false; this.paths = []; this.resources = []; this.exit = ""; }
}
export class SafetyEdge {
  source: number; target: number;
  constructor(source: number, target: number) { this.source = source; this.target = target; }
}
export class EscapeSite {
  module: number; node: number; vertex: number; reason: string;
  constructor(module: number, node: number, vertex: number, reason: string) { this.module = module; this.node = node; this.vertex = vertex; this.reason = reason; }
}
export class LifetimeStore {
  module: number; node: number; vertex: number; scope: number;
  constructor(module: number, node: number, vertex: number, scope: number) { this.module = module; this.node = node; this.vertex = vertex; this.scope = scope; }
}
export class SafetyCallSite {
  module: number; node: number;
  constructor(module: number, node: number) { this.module = module; this.node = node; }
}
export class SafetyArgument {
  parameter: number; module: number; node: number; root: number;
  constructor(parameter: number, module: number, node: number, root: number) { this.parameter = parameter; this.module = module; this.node = node; this.root = root; }
}
export class SafetyTarget {
  module: number; node: number;
  constructor(module: number, node: number) { this.module = module; this.node = node; }
}

// A separate semantic pass: no syntax, binding or type table is annotated here.
// Flow joins preserve possible moves; provenance is a monotone graph keyed by
// symbol identity, independent of source order and aliases.

// Estado de un path de proyección: no usa el checker, así que es una función
// libre (un método obligaría a prestar el receptor de forma mutable).
function setSafetyPath(state: ref<SafetyState>, projectionKey: string, value: number): void {
  if (projectionKey == "") return;
  for (let at: number = 0; at < state.paths.length; at = at+1) if (state.paths[at] == projectionKey) { state.resources[at] = value; return; }
  state.paths.push(projectionKey); state.resources.push(value);
}

export class SafetyAnalyzer {
  graph: ModuleGraph; binding: BindingResult; result: CheckResult; effects: EffectAnalyzer; arguments: SafetyArgument[];
  offsets: number[]; nodes: number; edges: SafetyEdge[]; seeds: number[]; escapes: EscapeSite[]; owners: number[]; trace: boolean; resourceTypes: Map<string,boolean>; resourceIndex: ResourceFields; valueTypes: Map<string,boolean>; carrierTypes: Map<string,boolean>; plainTypes: Map<string,boolean>; defaultReads: Map<number,boolean>; valueDefaults: Map<number,boolean>;
  substitutions: string[]; substitutionTypes: string[]; memoryPath: string[]; borrowSources: number[]; leases: BorrowLease[]; tries: SafetyState[]; breaks: SafetyState[]; continues: SafetyState[]; returns: SafetyState[]; sites: SafetyCallSite[];
  visits: number; traceContracts: boolean; crossContracts: number; rootModule: number; deferFlow: boolean; flowFailed: boolean; bodyDeps: Map<number,boolean>; collectFlow:boolean; findings:FlowFinding[]; moveLines: number[]; moveModules: number[]; moveNodes: number[];
  // Índices para no recorrer todos los símbolos en cada llamada analizada:
  // símbolos de cada función (por vértice, en orden de sid) y nodos que son
  // ClassField. Se construyen en el primer uso.
  fieldScopes: number[]; indexed: boolean; ownedStart: number[]; ownedSymbols: number[]; classFieldNodes: boolean[];
  // Campos de instancia por ámbito de clase, en orden de sid.
  fieldStart: number[]; fieldSymbols: number[];
  // Visibilidad: símbolos exportados y referencias de tipo por nodo (vértice).
  readonlyReceivers: Map<string,boolean>; memoReceivers: boolean; classFieldSymbols: boolean[]; localSymbols: boolean[];
  // Para access(), que se llama en cada lectura y escritura: capturas por valor (función y
  // símbolo) y préstamos del programa por origen. Los de las llamadas en curso van detrás,
  // desde fixedLeases.
  // Variables que comparten su función y las closures que salen de ella: viven mientras viva alguna.
  sharedSymbols: Set<number>; valueCaptures: Set<number>; leaseOrigins: Map<number,number[]>; fixedLeases: number;
  visibilityIndexed: boolean; publicSymbols: boolean[]; publicVisited: Set<number>; typeRefStart: number[]; typeRefs: number[]; moduleReach: Map<number,boolean>;
  constructor(graph: ModuleGraph, binding: BindingResult, result: CheckResult) {
    this.graph = graph; this.binding = binding; this.result = result; this.effects = new EffectAnalyzer(graph,binding,result); this.arguments = []; this.offsets = []; this.nodes = 0;
    this.substitutions = []; this.substitutionTypes = []; this.edges = []; this.seeds = []; this.escapes = []; this.memoryPath = []; this.borrowSources = []; this.leases = []; this.tries = []; this.breaks = []; this.continues = []; this.returns = []; this.sites = []; this.arguments = []; this.moveLines = []; this.moveModules = []; this.moveNodes = []; for (let k: number = 0; k < binding.symbols.length; k = k + 1) { this.moveLines.push(-1); this.moveModules.push(-1); this.moveNodes.push(-1); }
    for (const m of graph.modules) { this.offsets.push(this.nodes); this.nodes = this.nodes + m.cached.result.ast.nodes.length; }
    for (const s of binding.symbols) this.borrowSources.push(-1);
    this.owners = []; for (const scope of binding.scopes) this.owners.push(-2); this.trace = false; this.resourceTypes = new Map<string,boolean>(); this.resourceIndex = new ResourceFields(); this.valueTypes = new Map<string,boolean>(); this.carrierTypes = new Map<string,boolean>(); this.plainTypes = new Map<string,boolean>();
    this.defaultReads = new Map<number,boolean>(); this.valueDefaults = new Map<number,boolean>();
    this.visits = 0; this.traceContracts = environment("ESTATIC_FLOW_CONTRACTS_TRACE") == "1"; this.rootModule = -1; this.deferFlow = false; this.flowFailed = false; this.bodyDeps = new Map<number,boolean>(); this.crossContracts = environment("ESTATIC_FLOW_CONTRACTS") == "2" ? 2 : environment("ESTATIC_FLOW_CONTRACTS") == "1" ? 1 : 0; this.collectFlow=false;this.findings=[];
    this.fieldScopes = []; this.indexed = false; this.ownedStart = []; this.ownedSymbols = []; this.classFieldNodes = []; this.fieldStart = []; this.fieldSymbols = [];
    this.readonlyReceivers = new Map<string,boolean>(); this.memoReceivers = false; this.classFieldSymbols = []; this.localSymbols = [];
    this.sharedSymbols = new Set<number>(); this.valueCaptures = new Set<number>(); this.leaseOrigins = new Map<number,number[]>(); this.fixedLeases = 0;
    this.visibilityIndexed = false; this.publicSymbols = []; this.publicVisited = new Set<number>(); this.typeRefStart = []; this.typeRefs = []; this.moduleReach = new Map<number,boolean>();
  }
  index(): void {
    if (this.indexed) return; this.indexed = true;
    for (let v: number = 0; v <= this.nodes; v = v + 1) this.ownedStart.push(0);
    for (let v: number = 0; v < this.nodes; v = v + 1) this.classFieldNodes.push(false);
    let owned: number[] = [];
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) {
      const o: number = this.owner(this.binding.symbols[sid].scope); owned.push(o); if (o >= 0 && o < this.nodes) this.ownedStart[o + 1] = this.ownedStart[o + 1] + 1;
      const module: number = this.binding.symbols[sid].module; const node: number = this.binding.symbols[sid].node;
      if (this.binding.symbols[sid].kind == "ClassField" && module >= 0 && node >= 0 && this.vertex(module,node) < this.nodes) this.classFieldNodes[this.vertex(module,node)] = true;
    }
    for (let v: number = 0; v < this.nodes; v = v + 1) this.ownedStart[v + 1] = this.ownedStart[v + 1] + this.ownedStart[v];
    let cursor: number[] = []; for (let v: number = 0; v < this.nodes; v = v + 1) cursor.push(this.ownedStart[v]);
    for (let sid: number = 0; sid < owned.length; sid = sid + 1) this.ownedSymbols.push(-1);
    for (let sid: number = 0; sid < owned.length; sid = sid + 1) if (owned[sid] >= 0 && owned[sid] < this.nodes) { this.ownedSymbols[cursor[owned[sid]]] = sid; cursor[owned[sid]] = cursor[owned[sid]] + 1; }
    const scopes: number = this.binding.scopes.length; let fieldScope: number[] = [];
    for (let at: number = 0; at <= scopes; at = at + 1) this.fieldStart.push(0);
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) {
      const s = this.binding.symbols[sid]; let scope: number = -1;
      if (s.kind == "ClassField" && s.scope >= 0 && s.scope < scopes && this.attributeOf(s.module,s.node,AttributeKind.IsStatic) != "true") { scope = s.scope; this.fieldStart[scope + 1] = this.fieldStart[scope + 1] + 1; }
      fieldScope.push(scope);
    }
    for (let at: number = 0; at < scopes; at = at + 1) this.fieldStart[at + 1] = this.fieldStart[at + 1] + this.fieldStart[at];
    let next: number[] = []; for (let at: number = 0; at < scopes; at = at + 1) next.push(this.fieldStart[at]);
    for (let sid: number = 0; sid < fieldScope.length; sid = sid + 1) this.fieldSymbols.push(-1);
    for (let sid: number = 0; sid < fieldScope.length; sid = sid + 1) if (fieldScope[sid] >= 0) { this.fieldSymbols[next[fieldScope[sid]]] = sid; next[fieldScope[sid]] = next[fieldScope[sid]] + 1; }
  }
  node(module: number, id: number): rc<AstNode> { return this.graph.modules[module].cached.result.ast.nodes[id]; }
  // Lecturas de un nodo sin copiarlo: node() devuelve una copia del AstNode
  // (atributos, aristas y tokens) en cada llamada.
  kindOf(module: number, id: number): NodeKind { return this.graph.modules[module].cached.result.ast.nodes[id].kind; }
  attributeOf(module: number, id: number, name: AttributeKind): string { return this.graph.modules[module].cached.result.ast.nodes[id].get(name); }
  childOf(module: number, id: number, role: EdgeRole): number { for (const edge of this.graph.modules[module].cached.result.ast.nodes[id].edges) if (edge.role == role) return edge.node; return -1; }
  report(module: number, id: number, message: string): void {
    // Con --ref-objects no hay préstamos de objetos: todo lo que se comparte tiene su contador.
    if (this.graph.modules[module].refObjects) for (const code of ["E4101","E4104","E4203","E4204","E4206","E4207","E4208","E4209","E4210"]) if (message.startsWith(code)) return;
    // Durante los flujos por función, cada hallazgo se anota con la función raíz
    // (antes de deduplicar) y se publica después, agrupado por módulo (#344).
    if (this.collectFlow) { this.findings.push(new FlowFinding(module,id,message,this.rootModule)); if (this.deferFlow) return; }
    const token = this.node(module,id).start;
    const candidate = diagnosticAt("checker",message,this.graph.modules[module].file,this.node(module,id));
    for (const d of this.result.diagnostics) if (d.file == this.graph.modules[module].file && d.token.offset == token.offset && d.code == candidate.code && d.message == candidate.message && d.generatedId == this.node(module,id).generatedId && d.generatedToken.offset == this.node(module,id).generatedStart.offset) return;
    this.result.diagnostics.push(candidate);
  }
  origin(sid: number): number { let at: number = sid; while (at >= 0 && this.binding.symbols[at].target >= 0) at = this.binding.symbols[at].target; return at; }
  reference(module: number, id: number): number {
    return id < 0 ? -1 : this.binding.files[module].valueTargets[id];
  }
  helper(module: number, id: number): string {
    if (id < 0 || this.kindOf(module,id) != NodeKind.CallExpression) return "";
    const sid: number = this.reference(module,id);
    return sid >= 0 && (this.binding.symbols[sid].module) < 0 ? this.binding.symbols[sid].name : "";
  }
  owner(scope: number): number {
    if (scope >= 0 && this.owners[scope] != -2) return this.owners[scope];
    let at: number = scope;
    while (at >= 0) {
      const s = this.binding.scopes[at];
      if (s.kind == "function" || s.kind == "arrow") { const result: number = this.offsets[s.module] + s.node; this.owners[scope] = result; return result; }
      at = s.parent;
    } if (scope >= 0) this.owners[scope] = -1; return -1;
  }
  vertex(module: number, id: number): number { return this.offsets[module] + id; }
  symbolVertex(sid: number): number { return this.nodes + this.origin(sid); }
  directRoot(module: number, id: number): number {
    let at: number = id;
    while (at >= 0) {
      const n: rc<AstNode> = this.node(module,at);
      if (n.kind == NodeKind.IdentifierExpression) return this.reference(module,at);
      if (n.kind == NodeKind.NamedArgumentExpression) at = bindingChild(n,EdgeRole.Value);
      else if (n.kind == NodeKind.SpreadElement) at = bindingChild(n,EdgeRole.Expression);
      else if (n.kind == NodeKind.MemberExpression || n.kind == NodeKind.IndexExpression) at = bindingChild(n,EdgeRole.Object);
      else if (["ref","constRef","move"].includes(this.helper(module,at))) at = bindingChild(n,EdgeRole.Args);
      else return -1;
    } return -1;
  }
  root(module: number, id: number): number {
    let at: number = id;
    while (at >= 0) {
      const n: rc<AstNode> = this.node(module,at);
      if (n.kind == NodeKind.IdentifierExpression) {
        let sid: number = this.reference(module,at); let remaining: number = this.binding.symbols.length;
        while (sid >= 0 && remaining > 0) {
          let source: number = this.borrowSources[sid];
          if (this.borrowedSymbol(sid) || this.binding.symbols[sid].kind == "receiver") for (let a: number = this.arguments.length - 1; a >= 0; a = a - 1) if (this.arguments[a].parameter == sid) { source = this.arguments[a].root; break; }
          if (source < 0 || source == sid) break; sid = source; remaining = remaining - 1;
        } return sid;
      }
      if (n.kind == NodeKind.NamedArgumentExpression) at = bindingChild(n,EdgeRole.Value);
      else if (n.kind == NodeKind.SpreadElement) at = bindingChild(n,EdgeRole.Expression);
      else if (n.kind == NodeKind.MemberExpression || n.kind == NodeKind.IndexExpression) at = bindingChild(n,EdgeRole.Object);
      else if (this.helper(module,at) == "ref" || this.helper(module,at) == "constRef" || this.helper(module,at) == "move") at = bindingChild(n,EdgeRole.Args);
      // #241: new Uint8Array(ref(buf)) es un préstamo de buf.
      else if (n.kind == NodeKind.NewExpression && borrowedType(this.result.files[module].types[at]) && bytesType(memoryValue(this.result.files[module].types[at]))) at = bindingChild(n,EdgeRole.Args);
      else return -1;
    } return -1;
  }
  projectionKey(module: number, id: number): string {
    let at: number = id; let currentModule: number = module; let suffix: string = "";
    for (let remaining: number = 0; remaining < 128 && at >= 0; remaining = remaining + 1) {
      const n: rc<AstNode> = this.node(currentModule,at);
      if (n.kind == NodeKind.IdentifierExpression) {
        const sid: number = this.reference(currentModule,at); if (sid < 0) return ""; let substituted: boolean = false;
        if (this.borrowedSymbol(sid) || this.binding.symbols[sid].kind == "receiver") {
          for (let a: number = this.arguments.length-1; a >= 0; a = a-1) if (this.arguments[a].parameter == sid) {
            const argument = this.arguments[a]; at = argument.node; currentModule = argument.module; substituted = true; break;
          }
          if (!substituted && this.borrowSources[sid] >= 0) {
            const symbol = this.binding.symbols[sid]; const init: number = this.childOf(symbol.module,symbol.node,EdgeRole.Initializer);
            if (init >= 0) { currentModule = symbol.module; at = init; substituted = true; }
          }
        }
        if (substituted) continue;
        return "s" + numberToString(sid) + suffix;
      }
      if (n.kind == NodeKind.MemberExpression) {
        const member: number = this.result.files[currentModule].members[at]; suffix = "/f" + (member >= 0 ? numberToString(member) : n.get(AttributeKind.Member)) + suffix; at = bindingChild(n,EdgeRole.Object);
      } else if (n.kind == NodeKind.IndexExpression) {
        const index: rc<AstNode> = this.node(currentModule,bindingChild(n,EdgeRole.Index)); let key: string = "*";
        if (index.kind == NodeKind.LiteralExpression && index.get(AttributeKind.LiteralType) == "number") { const value = nativeNumericLiteral(index.get(AttributeKind.Raw)); if (value.valid) key = "i" + numberToString(value.value); }
        suffix = "/" + key + suffix; at = bindingChild(n,EdgeRole.Object);
      } else if (n.kind == NodeKind.NamedArgumentExpression) at = bindingChild(n,EdgeRole.Value);
      else if (n.kind == NodeKind.SpreadElement) at = bindingChild(n,EdgeRole.Expression);
      else if (["ref","constRef","move"].includes(this.helper(currentModule,at))) at = bindingChild(n,EdgeRole.Args);
      else return "";
    }
    if (at >= 0) this.report(module,id,"E4104: no se puede estabilizar la procedencia del lvalue");
    return "";
  }
  overlaps(left: string, right: string): boolean {
    const a: string[] = splitTypes(left,"/"); const b: string[] = splitTypes(right,"/");
    for (let at: number = 0; at < a.length && at < b.length; at = at+1) if (a[at] != b[at] && a[at] != "*" && b[at] != "*") return false;
    return true;
  }
  pathState(state: constRef<SafetyState>, projectionKey: string): number { for (let at: number = 0; at < state.paths.length; at = at+1) if (state.paths[at] == projectionKey) return state.resources[at]; return 1; }
  readPaths(module: number, id: number, state: constRef<SafetyState>): void {
    const projectionKey: string = this.projectionKey(module,id); if (projectionKey == "") return;
    for (let at: number = 0; at < state.paths.length; at = at+1) if (state.resources[at] != 1 && this.overlaps(projectionKey,state.paths[at])) this.report(module,id,state.resources[at] == 2 ? "E4102: acceso a un agregado o campo movido parcialmente" : "E4103: agregado o campo posiblemente movido parcialmente");
  }
  writePaths(module: number, id: number, state: constRef<SafetyState>): void {
    const projectionKey: string = this.projectionKey(module,id); if (projectionKey == "") return; const depth: number = splitTypes(projectionKey,"/").length;
    for (let at: number = 0; at < state.paths.length; at = at+1) if (state.resources[at] != 1 && (splitTypes(state.paths[at],"/").length) < depth && this.overlaps(projectionKey,state.paths[at])) this.report(module,id,"E4102: escritura a través de un campo padre movido");
  }
  initializePath(state: ref<SafetyState>, projectionKey: string): void {
    if (projectionKey == "" || projectionKey.indexOf("/*",0) >= 0) return;
    for (let at: number = 0; at < state.paths.length; at = at+1) if (state.paths[at] == projectionKey || state.paths[at].startsWith(projectionKey + "/")) state.resources[at] = 1;
  }
  restorePaths(state: ref<SafetyState>, saved: constRef<SafetyState>, sid: number): void {
    const prefix: string = "s" + numberToString(sid);
    this.initializePath(state,prefix);
    for (let at: number = 0; at < saved.paths.length; at = at+1) if (saved.paths[at] == prefix || saved.paths[at].startsWith(prefix + "/")) setSafetyPath(state,saved.paths[at],saved.resources[at]);
  }
  samePaths(left: constRef<SafetyState>, right: constRef<SafetyState>): boolean {
    for (let at: number = 0; at < left.paths.length; at = at+1) if (left.resources[at] != this.pathState(right,left.paths[at])) return false;
    for (let at: number = 0; at < right.paths.length; at = at+1) if (right.resources[at] != this.pathState(left,right.paths[at])) return false;
    return true;
  }
  projection(module: number, id: number): boolean {
    const parent: number = this.binding.files[module].parents[id]; if (parent < 0) return false; const n: rc<AstNode> = this.node(module,parent);
    return [NodeKind.MemberExpression,NodeKind.IndexExpression].includes(n.kind) && bindingChild(n,EdgeRole.Object) == id;
  }
  edge(source: number, target: number): void { if (source >= 0 && target >= 0) this.edges.push(new SafetyEdge(source,target)); }
  carrier(text: string, seen: number[]): boolean {
    if (seen.length == 0) { if (this.carrierTypes.has(text)) return true; if (this.plainTypes.has(text)) return false; }
    const result: boolean = this.carrierInner(text,seen);
    if (seen.length == 0) { if (result) this.carrierTypes.set(text,true); else this.plainTypes.set(text,true); }
    return result;
  }
  // Ámbito de los miembros de cada clase, interfaz o unión (por vértice de su nodo).
  indexFieldScopes(): void {
    for (let at: number = 0; at < this.nodes; at = at+1) this.fieldScopes.push(-1);
    for (let scope: number = 0; scope < this.binding.scopes.length; scope = scope+1) {
      const item = this.binding.scopes[scope]; if (item.module < 0 || item.node < 0) continue;
      if (item.kind == "ClassDeclaration" || item.kind == "InterfaceDeclaration" || item.kind == "TypeAliasDeclaration") this.fieldScopes[this.offsets[item.module]+item.node] = scope;
    }
  }
  carrierInner(text: string, seen: number[]): boolean {
    if (functionClose(text) >= 0) return true;
    if (genericBase(text) == "Promise") return true;
    if (memoryMode(text) != "") return this.carrier(memoryInner(text),seen);
    const contracts: string[] = splitTypes(text,"&"); if (contracts.length > 1) { for (const part of contracts) if (this.carrier(part,seen)) return true; return false; }
    if (fixedArraySize(text) >= 0) return this.carrier(fixedArrayElement(text),seen);
    const generic: number = text.indexOf("<",0);
    if (generic > 0 && text.endsWith(">")) for (const part of splitTypes(text.slice(generic+1,text.length-1),",")) if (this.carrier(part,seen)) return true;
    if (text.endsWith("[]")) return this.carrier(semanticElement(text),seen);
    if (semanticTuple(text)) { for (const item of splitTypes(text.slice(1,text.length-1),",")) if (this.carrier(item,seen)) return true; return false; }
    const unions: string[] = splitTypes(text,"|"); if (unions.length > 1) { for (const item of unions) if (this.carrier(item,seen)) return true; return false; }
    const sid: number = canonicalSymbol(text);
    if (sid >= 0 && sid < this.binding.symbols.length) {
      if (seen.includes(sid)) return false; let next: number[] = seen; next.push(sid);
      const s: rc<BindingSymbol> = this.binding.symbols[sid];
      if (s.kind == "UnionDeclaration") for (const edge of this.node(s.module,s.node).edges) if (edge.role == EdgeRole.Variants) {
        const variant: number = this.binding.files[s.module].declarations[edge.node];
        if (variant >= 0) for (const payload of functionParams(this.result.symbolTypes[variant])) if (this.carrier(payload,next)) return true;
      }
      if (this.fieldScopes.length == 0) this.indexFieldScopes();
      const scope: number = s.module >= 0 && s.node >= 0 ? this.fieldScopes[this.offsets[s.module]+s.node] : -1;
      if (scope >= 0) for (const member of this.binding.scopes[scope].symbols) {
        const f: rc<BindingSymbol> = this.binding.symbols[member];
        if ((f.kind == "ClassField" || f.kind == "InterfaceField")) if (this.carrier(this.result.symbolTypes[member],next)) return true;
      }
    } return false;
  }
  // Recorrer objeto.walk(), un método generador, es recorrer el objeto: no se modifica mientras tanto.
  generatorObject(module: number, id: number): number {
    if (id < 0 || this.kindOf(module,id) != NodeKind.MemberCallExpression || genericBase(memoryValue(this.result.files[module].types[id])) != "Generator") return id;
    const member: number = this.result.files[module].members[id]; if (member < 0 || this.binding.symbols[member].node < 0) return id; const method: rc<AstNode> = this.node(this.binding.symbols[member].module,this.binding.symbols[member].node);
    return method.kind == NodeKind.ClassMethod && method.get(AttributeKind.Generator) == "true" && method.get(AttributeKind.IsStatic) != "true" ? this.childOf(module,id,EdgeRole.Object) : id;
  }
  resolved(text: string): string {
    let value: string = text;
    for (let at: number = this.substitutions.length-1; at >= 0; at = at-1) value = replaceType(value,this.substitutions[at],this.substitutionTypes[at]);
    while (genericBase(value) == "pack") { const parts: string[] = genericArguments(value); if (parts.length != 1 || genericBase(parts[0]) != "pack") break; value = parts[0]; }
    return value;
  }
  borrowedSymbol(sid: number): boolean { return sid >= 0 && (borrowedType(this.resolved(this.result.symbolTypes[sid])) || this.effects.borrowedSymbol(sid)); }
  borrowMode(sid: number): string { return this.effects.borrowedSymbol(sid) ? this.effects.borrowMode(sid) : memoryMode(this.resolved(this.result.symbolTypes[sid])); }
  transferType(text: string): boolean {
    const value: string = this.resolved(text);
    if (this.resourceTypes.has(value)) return true; if (this.valueTypes.has(value)) return false;
    if (!this.resourceIndex.built) this.resourceIndex = resourceFields(this.graph,this.binding);
    const result: boolean = resourceType(this.graph,this.binding,this.result,this.resourceIndex,value,[]);
    if (result) this.resourceTypes.set(value,true); else this.valueTypes.set(value,true); return result;
  }
  transferValue(module: number, id: number): void {
    if (id >= 0 && this.transferType(this.result.files[module].types[id]) && !this.freshTransfer(module,id)) this.report(module,id,"E4101: transferir ownership requiere move(lvalue), también tras sustitución genérica");
  }
  freshTransfer(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id);
    if ([NodeKind.AsExpression,NodeKind.SpreadElement].includes(n.kind)) return this.freshTransfer(module,bindingChild(n,EdgeRole.Expression));
    if (n.kind == NodeKind.SatisfiesExpression) return this.freshTransfer(module,bindingChild(n,EdgeRole.Operand));
    return [NodeKind.AwaitExpression,NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression,NodeKind.ArrayLiteralExpression,NodeKind.ObjectLiteralExpression,NodeKind.TernaryExpression].includes(n.kind);
  }
  parameterProperty(module: number, node: number): boolean {
    this.index(); if (module < 0 || node < 0) return false; const v: number = this.vertex(module,node); return v < this.nodes && this.classFieldNodes[v];
  }
  memoryType(module: number, id: number, text: string, position: string): void {
    const key: string = position + ":" + text; if (this.memoryPath.includes(key)) return;
    if (this.memoryPath.length > 128) { this.report(module,id,"Límite de análisis de tipos de memoria excedido"); return; }
    this.memoryPath.push(key); this.memoryTypeInner(module,id,text,position); this.memoryPath.pop();
  }
  memoryTypeInner(module: number, id: number, text: string, position: string): void {
    if (text == "") return;
    if (text.startsWith("...")) { this.memoryType(module,id,text.slice(3,text.length),position); return; }
    const mode: string = memoryMode(text);
    if (mode != "") {
      if (borrowedType(text) && position != "parameter" && position != "local") {
        const where: string = position == "global" ? "una variable global"
          : position == "field" ? "un campo"
          : position == "return" || position == "retorno" ? "un retorno"
          : position == "argument" ? "un argumento genérico"
          : position;
        this.report(module,id,"E4203: un préstamo no puede almacenarse ni retornarse en " + where);
      }
      if (borrowedType(text) && memoryInner(text) == "DataView") return;
      this.memoryType(module,id,memoryInner(text),"argument"); return;
    }
    // #241: un DataView no posee bytes; solo existe como préstamo de un ArrayBuffer.
    if (text == "DataView") { this.report(module,id,"Un DataView solo existe como préstamo: ref<DataView> o constRef<DataView>\nayuda: new DataView(ref(buffer))"); return; }
    if (functionClose(text) >= 0) {
      for (const p of functionParams(text)) this.memoryType(module,id,p,"parameter");
      this.memoryType(module,id,functionReturn(text),"retorno"); return;
    }
    const contracts: string[] = splitTypes(text,"&"); if (contracts.length > 1) { for (const part of contracts) this.memoryType(module,id,part,position); return; }
    if (fixedArraySize(text) >= 0) { this.memoryType(module,id,fixedArrayElement(text),"argument"); return; }
    if (text.endsWith("[]")) { this.memoryType(module,id,semanticElement(text),"argument"); return; }
    if (semanticTuple(text)) { for (const p of splitTypes(text.slice(1,text.length-1),",")) this.memoryType(module,id,p,"argument"); return; }
    const sid: number = canonicalSymbol(text);
    if (sid >= 0 && sid < this.binding.symbols.length) {
      const owner = this.binding.symbols[sid];
      if (owner.kind == "UnionDeclaration") for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Variants) {
        const variant: number = this.binding.files[owner.module].declarations[edge.node];
        if (variant >= 0) for (const payload of functionParams(this.result.symbolTypes[variant])) this.memoryType(module,id,payload,"argument");
      }
    }
    const generic: number = text.indexOf("<",0);
    if (generic > 0 && text.endsWith(">")) for (const part of splitTypes(text.slice(generic+1,text.length-1),",")) this.memoryType(module,id,part,"argument");
    const unions: string[] = splitTypes(text,"|"); if (unions.length > 1) for (const p of unions) this.memoryType(module,id,p,"argument");
  }
  memoryContracts(): void {
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) {
      const s: rc<BindingSymbol> = this.binding.symbols[sid]; if ((s.module) < 0 || (s.node) < 0 || s.target >= 0 || s.name.startsWith("__meta_obj_")) continue;
      const text: string = this.result.symbolTypes[sid];
      if (s.kind == "Parameter") this.memoryType(s.module,s.node,text,"parameter");
      else if (localBinding(s.kind)) this.memoryType(s.module,s.node,text,this.owner(s.scope) < 0 ? "global" : "local");
      else if (s.kind == "ClassField" || s.kind == "InterfaceField" || s.kind == "UnionVariantBinding") {
        this.memoryType(s.module,s.node,text,"campo");
      }
      else if (callableBinding(s.kind)) this.memoryType(s.module,s.node,text,"firma");
    }
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let id: number = 0; id < this.result.files[m].types.length; id = id + 1) {
      const n: rc<AstNode> = this.node(m,id); const sid: number = this.binding.files[m].declarations[id];
      if (this.binding.files[m].nodeScopes[id] < 0) continue;
      if ((n.kind == NodeKind.ForOfStatement || n.kind == NodeKind.ForInStatement) && n.get(AttributeKind.Await) != "true") {
        const source: number = bindingChild(n,n.kind == NodeKind.ForOfStatement ? EdgeRole.Iterable : EdgeRole.Target); const root: number = this.root(m,this.generatorObject(m,source));
        const binding: number = bindingChild(n,EdgeRole.Binding); const bindingSymbol: number = this.binding.files[m].declarations[binding];
        if (root >= 0 && bindingSymbol >= 0) {
          let lease: BorrowLease = new BorrowLease(m,bindingSymbol,root,this.owner(this.binding.files[m].nodeScopes[id]),nodeBegin(this.node(m,bindingChild(n,EdgeRole.Body))),"constRef");
          lease.end = nodeEnd(this.node(m,bindingChild(n,EdgeRole.Body))); this.leases.push(lease);
        }
      }
      // const it = objeto.walk(): el objeto está prestado hasta el último uso de it.
      if (n.kind == NodeKind.VariableDeclaration && sid >= 0) {
        const value: number = bindingChild(n,EdgeRole.Initializer); const object: number = value < 0 ? value : this.generatorObject(m,value); const root: number = object == value ? -1 : this.root(m,object);
        if (root >= 0) {
          let lease: BorrowLease = new BorrowLease(m,sid,root,this.owner(this.binding.symbols[sid].scope),nodeEnd(n),"constRef"); lease.end = lease.begin;
          for (let at: number = 0; at < this.binding.files[m].valueTargets.length; at = at+1) if (this.binding.files[m].valueTargets[at] == sid && nodeEnd(this.node(m,at)) > lease.end) lease.end = nodeEnd(this.node(m,at)); this.leases.push(lease);
        }
      }
      if (n.kind == NodeKind.ArrayLiteralExpression || n.kind == NodeKind.ObjectProperty || n.kind == NodeKind.TernaryExpression) for (const edge of n.edges) if ([EdgeRole.Elements,EdgeRole.Value,EdgeRole.ThenBranch,EdgeRole.ElseBranch].includes(edge.role)) {
        if (this.transferType(this.result.files[m].types[edge.node]) && !this.freshTransfer(m,edge.node)) this.report(m,edge.node,"E4101: un agregado no puede copiar ownership; requiere move(lvalue)");
      }
      if ((n.kind == NodeKind.VariableDeclaration || n.kind == NodeKind.UsingDeclaration || n.kind == NodeKind.ClassField) || n.kind == NodeKind.AssignmentExpression || n.kind == NodeKind.ReturnStatement) {
        const value: number = bindingChild(n,n.kind == NodeKind.ClassField ? EdgeRole.DefaultValue : (n.kind == NodeKind.VariableDeclaration || n.kind == NodeKind.UsingDeclaration) ? EdgeRole.Initializer : EdgeRole.Value);
        if (value >= 0 && this.transferType(this.result.files[m].types[value]) && !this.freshTransfer(m,value)) this.report(m,value,"E4101: transferir ownership requiere move(identifier)");
        if ((n.kind == NodeKind.VariableDeclaration || n.kind == NodeKind.UsingDeclaration) && sid >= 0 && this.borrowedSymbol(sid) && !this.binding.symbols[sid].name.startsWith("__meta_obj_")) {
          const root: number = this.root(m,value);
          if (root < 0) this.report(m,id,"E4208: no se puede demostrar el origen del préstamo local");
          else {
            this.borrowSources[sid] = root;
            let lease: BorrowLease = new BorrowLease(m,sid,root,this.owner(this.binding.symbols[sid].scope),nodeEnd(n),memoryMode(this.result.symbolTypes[sid]));
            for (const r of this.binding.references) if (r.target == sid && r.module == m && this.owner(r.scope) == lease.owner) {
              const offset: number = nodeBegin(this.node(m,r.node)); if (offset > lease.end) lease.end = offset;
            }
            // Si un uso ocurre dentro de un bucle que contiene el préstamo desde fuera,
            // el préstamo permanece vivo hasta el final de ese bucle (evita mutación en el back-edge).
            const nodes = this.graph.modules[m].cached.result.ast.nodes;
            for (let lid: number = 0; lid < nodes.length; lid = lid + 1) {
              const ln = nodes[lid];
              if (ln.kind != NodeKind.ForStatement && ln.kind != NodeKind.ForInStatement && ln.kind != NodeKind.ForOfStatement && ln.kind != NodeKind.WhileStatement && ln.kind != NodeKind.DoWhileStatement) continue;
              const lStart: number = nodeBegin(ln);
              const lEnd: number = nodeEnd(ln);
              if (lStart >= lease.begin && lStart <= lease.end && lEnd > lease.end) {
                lease.end = lEnd;
              }
            }
            this.leases.push(lease);
          }
        }
      }
    }
    // Alias use extends the source lease, including aliases declared later.
    // Cada préstamo cuyo inicializador nombra otro (alias) le alarga la vida.
    // Se propaga hasta el punto fijo: mismo resultado que relajar todos los
    // pares en L pasadas, pero sin el coste O(L³).
    let aliased: number[] = []; let head: number[] = []; let next: number[] = [];
    for (let i: number = 0; i < this.binding.symbols.length; i = i + 1) head.push(-1);
    for (let b: number = 0; b < this.leases.length; b = b + 1) {
      const symbol: number = this.leases[b].symbol; const init: number = this.childOf(this.leases[b].module,this.binding.symbols[symbol].node,EdgeRole.Initializer);
      aliased.push(this.reference(this.leases[b].module,init)); next.push(head[symbol]); head[symbol] = b;
    }
    let changed: boolean = true;
    while (changed) {
      changed = false;
      for (let b: number = 0; b < this.leases.length; b = b + 1) if (aliased[b] >= 0 && aliased[b] < head.length) for (let a: number = head[aliased[b]]; a >= 0; a = next[a]) {
        if (this.leases[b].end > this.leases[a].end) { this.leases[a].end = this.leases[b].end; changed = true; }
      }
    }
    for (let a: number = 0; a < this.leases.length; a = a + 1) for (let b: number = 0; b < a; b = b + 1) {
      const left: BorrowLease = this.leases[a]; const right: BorrowLease = this.leases[b];
      // #241: varias vistas sobre el mismo ArrayBuffer conviven: ninguna puede cambiar su tamaño.
      // Una lectura (constRef) junto a una vista tampoco: ref<ArrayBuffer> sí choca (podría reasignar los bytes).
      if ((this.bytesView(left.symbol) || left.mode == "constRef") && (this.bytesView(right.symbol) || right.mode == "constRef") && (this.bytesView(left.symbol) || this.bytesView(right.symbol))) continue;
      if (left.module == right.module && left.owner == right.owner && left.root == right.root && (left.begin) < right.end && (right.begin) < left.end && (left.mode == "ref" || right.mode == "ref")) {
        // A reborrow through an existing handle is intentionally unsupported.
        const rSym: rc<BindingSymbol> = this.binding.symbols[right.symbol];
        const lSym: rc<BindingSymbol> = this.binding.symbols[left.symbol];
        const rNode: rc<AstNode> = this.node(right.module, rSym.node);
        const rFile: string = this.graph.modules[right.module].file;
        let timeline: string = relatedArg(rFile, rNode.start.offset, rNode.end.endOffset, "1. primer préstamo '" + rSym.name + "' (" + right.mode + ") empieza aquí");
        timeline = timeline + primaryLabelArg("2. segundo préstamo '" + lSym.name + "' (" + left.mode + ") entra en conflicto aquí");
        if (right.end > rNode.end.endOffset) {
          timeline = timeline + relatedArg(rFile, right.end - 1, right.end, "3. el primer préstamo '" + rSym.name + "' sigue activo hasta aquí");
        }
        this.report(left.module,lSym.node,"E4206: préstamos mutables/compartidos con duraciones solapadas\nayuda: termina de usar '" + rSym.name + "' antes de crear '" + lSym.name + "', o usa constRef<T> si solo necesitas leer" + timeline);
      }
    }
  }
  captures(): void {
    // Capturas ya registradas: búsqueda por clave en lugar de recorrer la lista.
    let captured = new Map<string,boolean>(); for (const c of this.result.captures) captured.set(numberToString(c.module)+":"+numberToString(c.closure)+":"+numberToString(c.symbol),true);
    for (const r of this.binding.references) {
      if (r.deferred || r.space != "value" || (r.target) < 0) continue;
      const s: rc<BindingSymbol> = this.binding.symbols[r.target];
      if ((s.module) < 0 || (!localBinding(s.kind) && !["Parameter","receiver"].includes(s.kind)) || (this.owner(s.scope) < 0 && s.scope == this.binding.files[s.module].scope)) continue;
      let scope: number = r.scope;
      while (scope >= 0 && scope != s.scope) {
        const owner = this.binding.scopes[scope];
        if ((owner.kind == "arrow" || owner.kind == "function") && this.owner(s.scope) != this.vertex(owner.module,owner.node)) {
          {
            const key: string = numberToString(owner.module)+":"+numberToString(owner.node)+":"+numberToString(r.target);
            if (!captured.has(key)) { captured.set(key,true); this.result.captures.push(new NativeCapture(owner.module,owner.node,r.target)); }
          }
        }
        scope = owner.parent;
      }
    }
    for (let c: number = 0; c < this.result.captures.length; c = c + 1) {
      const capture: NativeCapture = this.result.captures[c]; const text: string = this.result.symbolTypes[capture.symbol];
      const receiver: boolean = this.binding.symbols[capture.symbol].kind == "receiver";
      if (!receiver && (borrowedType(text) || this.transferType(text))) this.report(capture.module,capture.closure,"E4209: captura de préstamo/owner sin lifetime demostrado");
      const closureScope: number = this.binding.files[capture.module].nodeScopes[capture.closure];
      let mutates: boolean = false;
      for (let id: number = 0; id < this.result.files[capture.module].types.length; id = id + 1) {
        let scope: number = this.binding.files[capture.module].nodeScopes[id]; let inside: boolean = false;
        while (scope >= 0) { if (scope == closureScope) inside = true; scope = this.binding.scopes[scope].parent; }
        if (!inside) continue;
        const n: rc<AstNode> = this.node(capture.module,id); let target: number = -1;
        if (n.kind == NodeKind.AssignmentExpression || n.kind == NodeKind.CompoundAssignmentExpression || n.kind == NodeKind.UpdateExpression || n.kind == NodeKind.DeleteStatement) target = bindingChild(n,EdgeRole.Target);
        else if (n.kind == NodeKind.MemberCallExpression && this.mutating(capture.module,id)) target = bindingChild(n,EdgeRole.Object);
        if (target >= 0 && this.root(capture.module,target) == capture.symbol) mutates = true;
      }
      if (mutates || receiver) { const pendingPush = this.vertex(capture.module,capture.closure); this.seeds.push(pendingPush); }
      this.edge(this.symbolVertex(capture.symbol),this.vertex(capture.module,capture.closure));
    }
    for (let c: number = 0; c < this.result.captures.length; c = c + 1) if (this.seeds.includes(this.vertex(this.result.captures[c].module,this.result.captures[c].closure))) this.result.captures[c].mode = "reference";
  }
  mutating(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id); if (n.kind != NodeKind.MemberCallExpression) return false;
    if (["push","pop","sort","shift","unshift","reverse","fill","splice","setLength"].includes(n.get(AttributeKind.Method))) return true;
    if (n.get(AttributeKind.Method) == "take" && genericBase(memoryValue(this.result.files[module].types[bindingChild(n,EdgeRole.Object)])) == "Optional") return true;
    if (["Map","Set"].includes(genericBase(memoryValue(this.result.files[module].types[bindingChild(n,EdgeRole.Object)])))) return ["set","add","delete","clear"].includes(n.get(AttributeKind.Method));
    const target: number = this.result.files[module].selected[id]; const targetModule: number = this.result.files[module].selectedModules[id];
    if (target < 0 || targetModule < 0) return false;
    // Capture discovery precedes the effect fixpoint. Preserve its original
    // syntactic classification there: missing summaries are not proof that a
    // getter writes its receiver (which would turn snapshots into references).
    if (this.result.effects.length == 0) {
      let work: number[] = [target];
      while (work.length > 0) {
        const nodeId: number = work[work.length-1]; const item: rc<AstNode> = this.node(targetModule,nodeId); work.pop();
        let at: number = -1;
        if (item.kind == NodeKind.AssignmentExpression || item.kind == NodeKind.CompoundAssignmentExpression || item.kind == NodeKind.UpdateExpression) at = bindingChild(item,EdgeRole.Target);
        else if (item.kind == NodeKind.MemberCallExpression) at = bindingChild(item,EdgeRole.Object);
        else if (this.helper(targetModule,nodeId) == "move") at = bindingChild(item,EdgeRole.Args);
        while (at >= 0) {
          const receiver: rc<AstNode> = this.node(targetModule,at);
          if (receiver.kind == NodeKind.IdentifierExpression && receiver.get(AttributeKind.Name) == "this") return true;
          if (receiver.kind != NodeKind.MemberExpression && receiver.kind != NodeKind.IndexExpression) break;
          at = bindingChild(receiver,EdgeRole.Object);
        }
        for (const edge of item.edges) work.push(edge.node);
      }
      return false;
    }
    // Memoizado: recorre todas las capturas y resúmenes de efectos, que ya no
    // cambian durante los flujos.
    const key: string = numberToString(targetModule) + ":" + numberToString(target); const known: Optional<boolean> = this.readonlyReceivers.get(key);
    if (this.memoReceivers && known.isPresent()) return !known.value();
    const isReadonly: boolean = readonlyMethodReceiver(this.binding,this.result,targetModule,target); if (this.memoReceivers) this.readonlyReceivers.set(key,isReadonly); return !isReadonly;
  }
  within(scope: number, ancestor: number): boolean {
    let at: number = scope; while (at >= 0) { if (at == ancestor) return true; at = this.binding.scopes[at].parent; } return false;
  }
  // `this`, o un parámetro ref<T>/rc<T>: lo que se guarda dentro sigue ahí cuando la función
  // ya ha terminado (#529).
  outlives(sid: number): boolean {
    if (sid < 0) return false; const kind: string = this.binding.symbols[sid].kind; if (kind == "receiver") return true;
    return kind == "Parameter" && ["ref","rc"].includes(memoryMode(this.resolved(this.result.symbolTypes[sid])));
  }
  provenance(): void {
    let stores: LifetimeStore[] = []; let kept: Set<number> = new Set<number>();
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let id: number = 0; id < this.result.files[m].types.length; id = id + 1) {
      if (this.binding.files[m].nodeScopes[id] < 0) continue;
      const n: rc<AstNode> = this.node(m,id); const vertex: number = this.vertex(m,id);
      if (n.kind == NodeKind.CallExpression || n.kind == NodeKind.MemberCallExpression) for (const target of this.effects.callTargets(m,id)) if (this.effects.asynchronous(target)) {
        const summary = this.effects.summaries[target]; let position: number = 0;
        for (const edge of this.node(summary.module,summary.node).edges) if (edge.role == EdgeRole.Params) {
          const actual: number = this.effects.actualInput(m,id,position); const fallback: number = this.childOf(summary.module,edge.node,EdgeRole.DefaultValue);
          if (actual >= 0) this.edge(this.vertex(m,actual),this.symbolVertex(summary.parameters[position]));
          else if (fallback >= 0) { this.edge(this.vertex(summary.module,fallback),this.symbolVertex(summary.parameters[position])); this.edge(this.vertex(summary.module,fallback),vertex); }
          position = position+1;
        }
      }
      if (n.kind == NodeKind.FunctionDeclaration) {
        const sid: number = this.binding.files[m].declarations[id]; if (sid >= 0) this.edge(vertex,this.symbolVertex(sid));
      }
      if (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) != "true") {
        const sid: number = this.binding.files[m].declarations[bindingChild(n,EdgeRole.Binding)];
        if (sid >= 0) this.edge(this.vertex(m,bindingChild(n,EdgeRole.Iterable)),this.symbolVertex(sid));
      }
      if (n.kind == NodeKind.ObjectProperty) { const value: number = bindingChild(n,EdgeRole.Value); if (value >= 0) this.edge(this.vertex(m,value),vertex); }
      if (n.kind == NodeKind.IdentifierExpression) {
        const selected: number = this.result.files[m].selected[id];
        if (selected >= 0) this.edge(this.vertex(this.result.files[m].selectedModules[id],selected),vertex);
        else { const sid: number = this.reference(m,id); if (sid >= 0) this.edge(this.symbolVertex(sid),vertex); }
      }
      if (n.kind == NodeKind.VariableDeclaration || n.kind == NodeKind.UsingDeclaration) {
        const sid: number = this.binding.files[m].declarations[id]; const value: number = bindingChild(n,EdgeRole.Initializer);
        if (sid >= 0 && value >= 0) { this.edge(this.vertex(m,value),this.symbolVertex(sid)); stores.push(new LifetimeStore(m,id,this.vertex(m,value),this.binding.symbols[sid].scope)); }
        // #172: solo es almacenamiento global una declaración del ámbito del módulo;
        // la de un bloque de nivel superior (cuerpo de un for, {}) vive lo que el bloque.
        if (sid >= 0 && this.owner(this.binding.symbols[sid].scope) < 0 && this.binding.scopes[this.binding.symbols[sid].scope].kind == "module" && value >= 0) { const pendingPush = new EscapeSite(m,id,this.vertex(m,value),"almacenamiento global"); this.escapes.push(pendingPush); }
        for (const edge of n.edges) if (edge.role == EdgeRole.ArrayBindings || edge.role == EdgeRole.ObjectBindings) {
          const target: number = this.binding.files[m].declarations[edge.node]; const fallback: number = this.childOf(m,edge.node,EdgeRole.DefaultValue);
          if (target >= 0) {
            if (value >= 0) this.edge(this.vertex(m,value),this.symbolVertex(target));
            if (fallback >= 0) this.edge(this.vertex(m,fallback),this.symbolVertex(target));
            if (this.owner(this.binding.symbols[target].scope) < 0) { if (value >= 0) { const pendingPush = new EscapeSite(m,edge.node,this.vertex(m,value),"binding global"); this.escapes.push(pendingPush); } if (fallback >= 0) { const pendingPush = new EscapeSite(m,edge.node,this.vertex(m,fallback),"default global"); this.escapes.push(pendingPush); } }
          }
        }
      }
      if (n.kind == NodeKind.AssignmentExpression) {
        const value: number = bindingChild(n,EdgeRole.Value); const target: number = this.root(m,bindingChild(n,EdgeRole.Target));
        if (target >= 0) {
          this.edge(this.vertex(m,value),this.symbolVertex(target)); stores.push(new LifetimeStore(m,id,this.vertex(m,value),this.binding.symbols[target].scope));
          if (this.outlives(target)) { const pendingPush = new EscapeSite(m,id,this.vertex(m,value),"un campo que vive más que la función"); this.escapes.push(pendingPush); }
          else if (this.owner(this.binding.symbols[target].scope) != this.owner(this.binding.files[m].nodeScopes[id])) { const pendingPush = new EscapeSite(m,id,this.vertex(m,value),"almacenamiento fuera del ámbito de captura"); this.escapes.push(pendingPush); }
        }
      }
      if (n.kind == NodeKind.MemberCallExpression && ["push","set","add"].includes(n.get(AttributeKind.Method))) {
        const target: number = this.root(m,bindingChild(n,EdgeRole.Object));
        if (target >= 0) for (const edge of n.edges) if (edge.role == EdgeRole.Args) { this.edge(this.vertex(m,edge.node),this.symbolVertex(target)); stores.push(new LifetimeStore(m,id,this.vertex(m,edge.node),this.binding.symbols[target].scope)); }
      }
      if (this.effects.synchronousCallbacks(m,id).length > 0) {
        const inputs: number[] = this.effects.callbackInputs(m,id);
        for (const target of this.effects.callTargets(m,id)) {
          const summary = this.effects.summaries[target];
          for (let p: number = 0; p < inputs.length && p < summary.parameters.length; p = p + 1) this.edge(this.vertex(m,inputs[p]),this.symbolVertex(summary.parameters[p]));
        }
      }
      if (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true") {
        const sid: number = this.binding.files[m].declarations[bindingChild(n,EdgeRole.Binding)];
        if (sid >= 0) this.edge(vertex,this.symbolVertex(sid));
      }
      if (this.carrier(this.result.files[m].types[id],[]) || (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true")) {
        if (this.effects.suspensionNode(m,id)) {
          for (const target of this.effects.callTargets(m,id)) {
            const summary = this.effects.summaries[target]; const body: number = this.childOf(summary.module,summary.node,EdgeRole.Body);
            if (body >= 0 && this.kindOf(summary.module,body) != NodeKind.BlockStatement) this.edge(this.vertex(summary.module,body),vertex);
            for (let child: number = 0; child < this.result.files[summary.module].types.length; child = child+1) if (this.kindOf(summary.module,child) == NodeKind.ReturnStatement && this.owner(this.binding.files[summary.module].nodeScopes[child]) == this.vertex(summary.module,summary.node)) {
              const value: number = this.childOf(summary.module,child,EdgeRole.Value); if (value >= 0) this.edge(this.vertex(summary.module,value),vertex);
            }
          }
        } else if (this.effects.synchronousCallbacks(m,id).length > 0) {
          const arrayMethod: string = n.get(AttributeKind.Method);
          if (["filter","find","findLast","sort","toSorted"].includes(arrayMethod)) this.edge(this.vertex(m,bindingChild(n,EdgeRole.Object)),vertex);
          if (arrayMethod == "reduce" || arrayMethod == "reduceRight") {
            // reduce(callback, inicial?): el resultado viene del inicial o del array.
            let at: number = 0; let initial: number = -1;
            for (const edge of n.edges) if (edge.role == EdgeRole.Args) { if (at == 1) initial = edge.node; at = at + 1; }
            this.edge(this.vertex(m,initial >= 0 ? initial : bindingChild(n,EdgeRole.Object)),vertex);
          }
          for (const target of this.effects.callTargets(m,id)) {
            const summary = this.effects.summaries[target]; const body: number = this.childOf(summary.module,summary.node,EdgeRole.Body);
            if (body >= 0 && this.kindOf(summary.module,body) != NodeKind.BlockStatement) this.edge(this.vertex(summary.module,body),vertex);
            for (let child: number = 0; child < this.result.files[summary.module].types.length; child = child + 1) if (this.kindOf(summary.module,child) == NodeKind.ReturnStatement && this.owner(this.binding.files[summary.module].nodeScopes[child]) == this.vertex(summary.module,summary.node)) {
              const value: number = this.childOf(summary.module,child,EdgeRole.Value); if (value >= 0) this.edge(this.vertex(summary.module,value),vertex);
            }
          }
        } else if (n.kind != NodeKind.ArrowFunctionExpression) for (const edge of n.edges) this.edge(this.vertex(m,edge.node),vertex);
        if (n.kind == NodeKind.CallExpression) { const sid: number = this.reference(m,id); if (sid >= 0) this.edge(this.symbolVertex(sid),vertex); }
      }
      if (n.kind == NodeKind.ReturnStatement) {
        const value: number = bindingChild(n,EdgeRole.Value);
        if (value >= 0) { const pendingPush = new EscapeSite(m,id,this.vertex(m,value),"retorno"); this.escapes.push(pendingPush); }
      }
      if (n.kind == NodeKind.ArrowFunctionExpression && this.result.files[m].types[id] != "!meta-unrolled") {
        const body: number = bindingChild(n,EdgeRole.Body);
        if (this.kindOf(m,body) != NodeKind.BlockStatement) { const pendingPush = new EscapeSite(m,body,this.vertex(m,body),"retorno implícito"); this.escapes.push(pendingPush); }
      }
      if (n.kind == NodeKind.CallExpression || n.kind == NodeKind.MemberCallExpression || n.kind == NodeKind.NewExpression) {
        const knownPush: boolean = n.kind == NodeKind.MemberCallExpression && ["push","set","add"].includes(n.get(AttributeKind.Method));
        const root: number = knownPush ? this.root(m,bindingChild(n,EdgeRole.Object)) : -1;
        const localPush: boolean = root >= 0 && !this.outlives(root) && this.owner(this.binding.symbols[root].scope) == this.owner(this.binding.files[m].nodeScopes[id]);
        let argumentIndex: number = 0;
        if (!knownPush || !localPush) for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
          if ((knownPush && !localPush) || this.effects.canRetain(m,id,argumentIndex)) { const pendingPush = new EscapeSite(m,edge.node,this.vertex(m,edge.node),"callback retenido o retención no demostrada"); this.escapes.push(pendingPush); }
          if (this.effects.keepsArgument(m,id,argumentIndex)) kept.add(this.vertex(m,edge.node));
          argumentIndex = argumentIndex + 1;
        }
      }
    }
    this.shareEscaping(stores,kept);
    let risk: number[] = []; for (let i: number = 0; i < this.nodes + this.binding.symbols.length; i = i + 1) risk.push(-1);
    let pending: number[] = []; for (const seed of this.seeds) if (risk[seed] < 0) { risk[seed] = seed; pending.push(seed); }
    for (let at: number = 0; at < pending.length; at = at + 1) for (const e of this.edges) if (e.source == pending[at] && risk[e.target] < 0) { risk[e.target] = risk[e.source]; pending.push(e.target); }
    for (const site of this.escapes) if (risk[site.vertex] >= 0) this.report(site.module,site.node,"E4210: closure con captura por referencia escapa por " + site.reason);
    // A frame/closure stored outside a block can outlive the locals it borrows,
    // even when both declarations belong to the same function.
    for (const seed of this.seeds) {
      let reached: number[] = [seed];
      for (let at: number = 0; at < reached.length; at = at+1) for (const edge of this.edges) if (edge.source == reached[at] && !reached.includes(edge.target)) reached.push(edge.target);
      for (const store of stores) if (reached.includes(store.vertex)) for (const capture of this.result.captures) if (capture.mode == "reference" && this.vertex(capture.module,capture.closure) == seed) {
        if (this.storedOutside(store,capture)) this.report(store.module,store.node,"E4210: un frame o closure almacenado fuera del bloque sobrevive a una captura por referencia");
      }
    }
  }
  // ¿Se guarda la closure fuera del bloque donde se declara lo que captura?
  storedOutside(store: constRef<LifetimeStore>, capture: constRef<NativeCapture>): boolean {
    const scope: number = this.binding.symbols[capture.symbol].scope; return this.owner(scope) == this.owner(store.scope) && !this.within(store.scope,scope);
  }
  usedAhead(capture: constRef<NativeCapture>): boolean {
    const s: rc<BindingSymbol> = this.binding.symbols[capture.symbol]; if (s.kind != "VariableDeclaration" || s.module != capture.module || this.owner(s.scope) != this.owner(this.binding.files[capture.module].nodeScopes[this.binding.files[capture.module].parents[capture.closure]])) return false;
    const text: string = this.result.symbolTypes[capture.symbol]; if (functionClose(text) < 0 || text.includes("@")) return false;
    return nodeBegin(this.node(capture.module,capture.closure)) < nodeEnd(this.node(s.module,s.node));
  }
  // Una closure que modifica lo que captura y sobrevive a la función lo comparte con ella (#534).
  // `this` y los préstamos no se pueden compartir así: siguen siendo un error.
  // kept: argumentos que alguien se guarda en un objeto. El objeto puede vivir más: se comparte.
  shareEscaping(stores: constRef<LifetimeStore[]>, kept: constRef<Set<number>>): void {
    let sites: Set<number> = new Set<number>(); for (const site of this.escapes) sites.add(site.vertex);
    let done: Set<number> = new Set<number>();
    for (const seed of this.seeds) {
      if (done.has(seed)) continue; done.add(seed); let escapes: boolean = false;
      let reached: number[] = [seed]; let seen: Set<number> = new Set<number>(); seen.add(seed);
      for (let at: number = 0; at < reached.length; at = at+1) { if (sites.has(reached[at]) || kept.has(reached[at])) escapes = true; for (const edge of this.edges) if (edge.source == reached[at] && !seen.has(edge.target)) { seen.add(edge.target); reached.push(edge.target); } }
      let captured: number[] = []; let possible: boolean = true;
      for (const capture of this.result.captures) if (this.vertex(capture.module,capture.closure) == seed) {
        captured.push(capture.symbol); const text: string = this.result.symbolTypes[capture.symbol]; const kind: string = this.binding.symbols[capture.symbol].kind;
        if ((!localBinding(kind) && kind != "Parameter") || borrowedType(text) || this.transferType(text) || text.includes("@")) possible = false;
        if (!escapes && capture.mode == "reference") for (const store of stores) if (seen.has(store.vertex) && this.storedOutside(store,capture)) escapes = true;
      }
      if (escapes && possible) for (const symbol of captured) this.sharedSymbols.add(symbol);
    }
    // Una closure que se usa a sí misma, o a otra declarada después: al crearla su variable aún no
    // tiene valor. Si ninguna sale de la función, la variable se vacía al terminar (scoped): así no
    // queda el ciclo de la closure que se guarda a sí misma. Si una const autorrecursiva escapa,
    // usa modo "self" (sin Cell ni ciclo).
    let scoped: Set<number> = new Set<number>();
    for (const capture of this.result.captures) if (this.usedAhead(capture) && !this.sharedSymbols.has(capture.symbol)) { this.sharedSymbols.add(capture.symbol); scoped.add(capture.symbol); }
    if (this.sharedSymbols.size == 0) return;
    let selfRec: Set<number> = new Set<number>();
    for (const capture of this.result.captures) if (scoped.has(capture.symbol)) {
      let reached: number[] = [this.vertex(capture.module,capture.closure)]; let seen: Set<number> = new Set<number>(); seen.add(reached[0]); let escapes: boolean = false;
      for (let at: number = 0; at < reached.length; at = at+1) { if (sites.has(reached[at]) || kept.has(reached[at])) escapes = true; for (const edge of this.edges) if (edge.source == reached[at] && !seen.has(edge.target)) { seen.add(edge.target); reached.push(edge.target); } }
      for (const store of stores) if (seen.has(store.vertex) && this.storedOutside(store,capture)) escapes = true;
      if (escapes) {
        scoped.delete(capture.symbol);
        const s: rc<BindingSymbol> = this.binding.symbols[capture.symbol];
        if (s.kind == "VariableDeclaration" && this.attributeOf(s.module,s.node,AttributeKind.Mutable) != "true" && this.onlyOwn(capture)) {
          selfRec.add(capture.symbol);
          this.sharedSymbols.delete(capture.symbol);
        }
      }
    }
    for (let c: number = 0; c < this.result.captures.length; c = c+1) {
      const sym: number = this.result.captures[c].symbol;
      if (selfRec.has(sym)) this.result.captures[c].mode = "self";
      else if (this.sharedSymbols.has(sym)) this.result.captures[c].mode = scoped.has(sym) ? "scoped" : "shared";
    }
    let left: number[] = [];
    for (const seed of this.seeds) { let borrowed: boolean = false; for (const capture of this.result.captures) if (capture.mode == "reference" && this.vertex(capture.module,capture.closure) == seed) borrowed = true; if (borrowed) left.push(seed); }
    this.seeds = left;
  }
  // Con --ref-objects una closure ve siempre el valor actual de lo que captura, como en JavaScript.
  // Lo que no cambia se copia (un objeto, su referencia); lo que cambia se comparte.
  shareObjects(): void {
    let on: boolean = false; for (const module of this.graph.modules) if (module.refObjects) on = true; if (!on) return;
    let assigned: Set<number> = new Set<number>(); let used: Map<number,boolean> = new Map<number,boolean>();
    for (let m: number = 0; m < this.graph.modules.length; m = m+1) if (this.graph.modules[m].refObjects) for (let id: number = 0; id < this.result.files[m].types.length; id = id+1) {
      const kind: NodeKind = this.kindOf(m,id); if (![NodeKind.AssignmentExpression,NodeKind.CompoundAssignmentExpression,NodeKind.UpdateExpression].includes(kind)) continue;
      const target: number = this.childOf(m,id,EdgeRole.Target); if (this.kindOf(m,target) == NodeKind.IdentifierExpression) assigned.add(this.reference(m,target));
    }
    // Una closure que solo se llama y no sale de la función no necesita que su variable la sobreviva.
    for (const reference of this.binding.references) if (reference.target >= 0 && reference.space == "value" && !reference.deferred && reference.node >= 0 && this.graph.modules[reference.module].refObjects) {
      const kind: NodeKind = this.kindOf(reference.module,reference.node); if (kind != NodeKind.CallExpression) used.set(reference.target,true);
    }
    let shared: Set<number> = new Set<number>(); let kept: Set<number> = new Set<number>(); let selfRec: Set<number> = new Set<number>();
    for (const capture of this.result.captures) if (this.graph.modules[capture.module].refObjects) {
      const s: rc<BindingSymbol> = this.binding.symbols[capture.symbol]; if (s.kind == "receiver" || s.kind == "FunctionDeclaration") continue;
      const later: boolean = nodeBegin(this.node(capture.module,capture.closure)) < nodeEnd(this.node(s.module,s.node)) && s.kind != "Parameter";
      if (later && capture.mode == "scoped" && !used.has(capture.symbol) && !assigned.has(capture.symbol) && this.onlyOwn(capture)) { kept.add(capture.symbol); continue; }
      if (later && s.kind == "VariableDeclaration" && !assigned.has(capture.symbol) && this.attributeOf(s.module,s.node,AttributeKind.Mutable) != "true" && this.onlyOwn(capture)) { selfRec.add(capture.symbol); continue; }
      if (later || assigned.has(capture.symbol)) { if (this.immediate(capture.module,capture.closure) && !later) continue; shared.add(capture.symbol); }
    }
    for (let c: number = 0; c < this.result.captures.length; c = c+1) if (this.graph.modules[this.result.captures[c].module].refObjects) {
      const symbol: number = this.result.captures[c].symbol; const receiver: boolean = this.binding.symbols[symbol].kind == "receiver";
      if (shared.has(symbol)) { this.sharedSymbols.add(symbol); this.result.captures[c].mode = "shared"; }
      else if (kept.has(symbol)) this.sharedSymbols.add(symbol);
      else if (selfRec.has(symbol)) { this.sharedSymbols.delete(symbol); this.result.captures[c].mode = "self"; }
      else { this.sharedSymbols.delete(symbol); this.result.captures[c].mode = !receiver && assigned.has(symbol) ? "reference" : "value"; }
    }
  }
  // La closure solo la capturan ella misma y nadie más.
  onlyOwn(capture: constRef<NativeCapture>): boolean {
    const s: rc<BindingSymbol> = this.binding.symbols[capture.symbol]; const value: number = this.childOf(s.module,s.node,EdgeRole.Initializer); if (value != capture.closure || this.attributeOf(s.module,value,AttributeKind.IsAsync) == "true" || this.attributeOf(s.module,value,AttributeKind.Async) == "true") return false;
    for (const other of this.result.captures) if (other.symbol == capture.symbol && other.closure != capture.closure) return false; return true;
  }
  // El callback escrito en xs.map(…) y los demás métodos de array: termina antes que la llamada.
  immediate(module: number, closure: number): boolean {
    const call: number = this.binding.files[module].parents[closure]; if (call < 0 || this.kindOf(module,closure) != NodeKind.ArrowFunctionExpression || this.kindOf(module,call) != NodeKind.MemberCallExpression) return false;
    return this.result.files[module].members[call] < 0 && memoryValue(this.result.files[module].receivers[call]).endsWith("[]") && ["map","filter","forEach","reduce","reduceRight","some","every","find","findIndex","findLast","findLastIndex","sort","toSorted","flatMap"].includes(this.attributeOf(module,call,AttributeKind.Method));
  }
  indexVisibility(): void {
    if (this.visibilityIndexed) return; this.visibilityIndexed = true;
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) this.publicSymbols.push(false);
    for (const entry of this.binding.exports) { const sid: number = this.origin(entry.symbol); if (sid >= 0 && sid < this.binding.symbols.length && entry.module == this.binding.symbols[sid].module) this.publicSymbols[sid] = true; }
    for (let v: number = 0; v <= this.nodes; v = v + 1) this.typeRefStart.push(0);
    let vertices: number[] = [];
    for (let r: number = 0; r < this.binding.references.length; r = r + 1) {
      const module: number = this.binding.references[r].module; const node: number = this.binding.references[r].node; let v: number = -1;
      if (module >= 0 && module < this.offsets.length && node >= 0 && this.binding.references[r].space == "type" && this.binding.references[r].target >= 0) { v = this.vertex(module,node); if (v >= this.nodes) v = -1; }
      vertices.push(v); if (v >= 0) this.typeRefStart[v + 1] = this.typeRefStart[v + 1] + 1;
    }
    for (let v: number = 0; v < this.nodes; v = v + 1) this.typeRefStart[v + 1] = this.typeRefStart[v + 1] + this.typeRefStart[v];
    let cursor: number[] = []; for (let v: number = 0; v < this.nodes; v = v + 1) cursor.push(this.typeRefStart[v]);
    for (let r: number = 0; r < vertices.length; r = r + 1) this.typeRefs.push(-1);
    for (let r: number = 0; r < vertices.length; r = r + 1) if (vertices[r] >= 0) { this.typeRefs[cursor[vertices[r]]] = r; cursor[vertices[r]] = cursor[vertices[r]] + 1; }
  }
  isPublic(sid: number): boolean {
    this.indexVisibility(); return sid >= 0 && sid < this.publicSymbols.length && this.publicSymbols[sid];
  }
  // La interfaz que el parser crea para un tipo { a: T } o un objeto literal: no tiene nombre que
  // exportar (estatic_ts#501).
  anonymousType(sid: number): boolean { const s: rc<BindingSymbol> = this.binding.symbols[sid]; return s.kind == "InterfaceDeclaration" && (s.name.startsWith("__Obj_") || s.name.startsWith("__Lit") || s.name.startsWith("__Module")); }
  // De un tipo sin nombre solo tienen que ser públicos los tipos de sus campos.
  publicFields(sid: number): void {
    if (this.publicVisited.has(sid)) return; this.publicVisited.add(sid); const s: rc<BindingSymbol> = this.binding.symbols[sid];
    for (const edge of this.node(s.module,s.node).edges) if (edge.role == EdgeRole.Fields) {
      const field: number = this.binding.files[s.module].declarations[edge.node]; if (field >= 0) this.publicType(s.module,edge.node,this.result.symbolTypes[field]);
    }
  }
  publicType(module: number, id: number, text: string): void {
    // En código de Node, como en TypeScript: lo exportado puede usar tipos que no se exportan.
    if (module >= 0 && module < this.graph.modules.length && this.graph.modules[module].refObjects) return;
    for (let at: number = 0; at < text.length; at = at + 1) if (text.charAt(at) == "#") {
      let sid: number = 0; at = at + 1;
      while (at < text.length && text.charCodeAt(at) >= 48 && text.charCodeAt(at) <= 57) { sid = sid * 10 + text.charCodeAt(at) - 48; at = at + 1; }
      at = at - 1;
      if (sid < this.binding.symbols.length && this.anonymousType(sid)) { this.publicFields(sid); continue; }
      if (sid < this.binding.symbols.length && !this.isPublic(sid)) this.report(module,id,"E4401: la API pública expone el tipo privado '" + this.binding.symbols[sid].name + "'");
    }
    this.indexVisibility(); const v: number = module >= 0 && module < this.offsets.length && id >= 0 ? this.vertex(module,id) : this.nodes; const refEnd: number = v < this.nodes ? this.typeRefStart[v + 1] : 0;
    for (let at: number = v < this.nodes ? this.typeRefStart[v] : 0; at < refEnd; at = at + 1) { const ref = this.binding.references[this.typeRefs[at]];
      const s: rc<BindingSymbol> = this.binding.symbols[ref.target];
      if (s.kind == "TypeAliasDeclaration" && !this.isPublic(ref.target)) this.report(module,id,"E4401: la API pública expone el alias privado '" + s.name + "'");
      if (["ClassDeclaration","InterfaceDeclaration","UnionDeclaration","EnumDeclaration"].includes(s.kind) && !this.anonymousType(ref.target) && !this.isPublic(ref.target)) this.report(module,id,"E4401: la API pública expone el tipo privado '" + s.name + "'");
    }
  }
  publicSurface(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const sid: number = this.binding.files[module].declarations[id];
    this.publicType(module,id,isCallableNodeKind(n.kind) ? this.result.files[module].types[id] : sid >= 0 ? this.result.symbolTypes[this.origin(sid)] : this.result.files[module].types[id]);
    for (const edge of n.edges) if ([EdgeRole.Params,EdgeRole.TypeParameters,EdgeRole.Fields,EdgeRole.Methods,EdgeRole.Variants,EdgeRole.Bindings].includes(edge.role)) {
      const child: rc<AstNode> = this.node(module,edge.node);
      if ((edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) && child.get(AttributeKind.Access) != "" && child.get(AttributeKind.Access) != "public") continue;
      this.publicSurface(module,edge.node);
    }
  }
  visibility(): void {
    let seen: number[] = [];
    for (const entry of this.binding.exports) {
      const sid: number = this.origin(entry.symbol); if (seen.includes(sid)) continue; seen.push(sid);
      const s: rc<BindingSymbol> = this.binding.symbols[sid];
      if (s.module >= 0 && s.node >= 0 && (s.namespaceModule) < 0) for (const declaration of s.declarations) this.publicSurface(s.module,declaration);
    }
  }
  slotDefault(state: constRef<SafetyState>, sid: number): number {
    if (!state.localsZero) return 1;
    if (this.localSymbols.length != this.binding.symbols.length) { this.localSymbols = []; for (const s of this.binding.symbols) this.localSymbols.push(localBinding(s.kind)); }
    return this.localSymbols[sid] ? 0 : 1;
  }
  slot(state: constRef<SafetyState>, sid: number): number { const value: Optional<number> = state.slots.get(sid); return value.isPresent() ? value.value() : this.slotDefault(state,sid); }
  putSlot(state: ref<SafetyState>, sid: number, value: number): void { if (value == this.slotDefault(state,sid)) { if (state.slots.has(sid)) state.slots.delete(sid); } else state.slots.set(sid,value); }
  sameSlots(left: constRef<SafetyState>, right: constRef<SafetyState>): boolean {
    if (left.localsZero != right.localsZero || left.slots.size != right.slots.size) return false;
    for (const sid of left.slots.keys()) if (this.slot(right,sid) != this.slot(left,sid)) return false;
    return true;
  }
  joinSlot(result: ref<SafetyState>, sid: number, a: number, b: number): void {
    if (a == b) return; if (this.classFieldSymbols[sid]) this.putSlot(result,sid,3); else if (a == 0 || b == 0) this.putSlot(result,sid,0); else this.putSlot(result,sid,3);
  }
  join(left: constRef<SafetyState>, right: constRef<SafetyState>): SafetyState {
    if (left.exit != "") return right;
    if (right.exit != "") return left;
    let result: SafetyState = left;
    if (this.classFieldSymbols.length != this.binding.symbols.length) { this.classFieldSymbols = []; for (const s of this.binding.symbols) this.classFieldSymbols.push(s.kind == "ClassField"); }
    for (const sid of left.slots.keys()) this.joinSlot(result,sid,this.slot(left,sid),this.slot(right,sid));
    for (const sid of right.slots.keys()) if (!left.slots.has(sid)) this.joinSlot(result,sid,this.slot(left,sid),this.slot(right,sid));
    for (let at: number = 0; at < left.paths.length; at = at+1) { const a: number = left.resources[at]; const b: number = this.pathState(right,left.paths[at]); setSafetyPath(result,left.paths[at],a == b ? a : 3); }
    for (let at: number = 0; at < right.paths.length; at = at+1) { const a: number = this.pathState(left,right.paths[at]); const b: number = right.resources[at]; setSafetyPath(result,right.paths[at],a == b ? a : 3); }
    return result;
  }
  constructorClass(module: number, id: number): number {
    let scope: number = this.binding.files[module].nodeScopes[id];
    while (scope >= 0) {
      const current = this.binding.scopes[scope];
      if (current.kind == "function" || current.kind == "arrow") {
        const owner: rc<AstNode> = this.node(current.module,current.node);
        return owner.kind == NodeKind.ClassMethod && owner.get(AttributeKind.Name) == "constructor" ? current.parent : -1;
      }
      scope = current.parent;
    } return -1;
  }
  constructorFields(module: number, id: number): number[] {
    const scope: number = this.constructorClass(module,id); let fields: number[] = [];
    if (scope < 0) return fields;
    this.index(); if (scope >= this.binding.scopes.length) return fields;
    for (let at: number = this.fieldStart[scope]; at < this.fieldStart[scope + 1]; at = at + 1) fields.push(this.fieldSymbols[at]);
    return fields;
  }
  initializeFields(module: number, id: number, state: ref<SafetyState>): void {
    for (const sid of this.constructorFields(module,id)) {
      const s = this.binding.symbols[sid]; const field: rc<AstNode> = this.node(s.module,s.node);
      if (field.kind == NodeKind.Parameter || bindingChild(field,EdgeRole.DefaultValue) >= 0 || field.get(AttributeKind.Type).startsWith("$fieldof$")) this.putSlot(state,sid,1); else this.putSlot(state,sid,0);
    }
  }
  fieldsInitialized(module: number, id: number, state: constRef<SafetyState>): void {
    for (const sid of this.constructorFields(module,id)) if (this.slot(state,sid) != 1 && this.attributeOf(this.binding.symbols[sid].module,this.binding.symbols[sid].node,AttributeKind.Abstract) != "true") this.report(module,id,"Campo no inicializado en todas las rutas: '" + this.binding.symbols[sid].name + "'");
  }
  constructorField(module: number, id: number): number {
    const n: rc<AstNode> = this.node(module,id); if (n.kind != NodeKind.MemberExpression) return -1;
    const object: number = bindingChild(n,EdgeRole.Object);
    if (this.kindOf(module,object) != NodeKind.IdentifierExpression || this.attributeOf(module,object,AttributeKind.Name) != "this") return -1;
    const sid: number = this.result.files[module].members[id];
    return sid >= 0 && this.constructorFields(module,id).includes(sid) ? sid : -1;
  }
  // #241: una variable que es una vista (typed array o DataView) sobre un ArrayBuffer.
  bytesView(sid: number): boolean { if (sid < 0 || sid >= this.result.symbolTypes.length) return false; const text: string = this.resolved(this.result.symbolTypes[sid]); return borrowedType(text) && bytesType(memoryValue(text)) && memoryValue(text) != "ArrayBuffer"; }
  // El buffer b en new Uint8Array(ref(b)): crea otra vista.
  viewSource(module: number, id: number): boolean {
    let view: number = this.binding.files[module].parents[id];
    if (view >= 0 && this.node(module,view).kind != NodeKind.NewExpression) view = this.binding.files[module].parents[view];
    if (view < 0 || this.node(module,view).kind != NodeKind.NewExpression) return false;
    const text: string = this.result.files[module].types[view]; return borrowedType(text) && bytesType(memoryValue(text));
  }
  access(module: number, id: number, sid: number, mode: string): void {
    if (sid < 0) return; const handle: number = this.directRoot(module,id); if (handle >= 0 && (this.borrowSources[handle] >= 0 || this.borrowedSymbol(handle) || this.binding.symbols[handle].kind == "receiver")) return; const position: number = nodeBegin(this.node(module,id));
    const currentOwner: number = this.owner(this.binding.files[module].nodeScopes[id]);
    if (this.capturedByValue(currentOwner,sid)) return;
    if (this.leaseOrigins.has(sid)) for (const at of this.leaseOrigins.get(sid) ?? []) this.conflict(at,module,id,mode,currentOwner,position);
    for (let at: number = this.fixedLeases; at < this.leases.length; at = at + 1) if (this.leases[at].root == sid) this.conflict(at,module,id,mode,currentOwner,position);
  }
  conflict(at: number, module: number, id: number, mode: string, currentOwner: number, position: number): void {
    const lease: BorrowLease = this.leases[at];
    if (lease.end <= lease.begin || (lease.mode != "ref" && mode == "read")) return;
    if (this.bytesView(lease.symbol) && this.viewSource(module,id)) return;
    let live: boolean = lease.module == module && lease.owner == currentOwner && (lease.begin) <= position && position <= lease.end;
    for (const site of this.sites) {
      const offset: number = nodeBegin(this.node(site.module,site.node));
      if (lease.module == site.module && lease.owner == this.owner(this.binding.files[site.module].nodeScopes[site.node]) && (lease.begin) <= offset && offset <= lease.end) live = true;
    }
    if (live) {
      let rel: string = "";
      let bName: string = "";
      if (lease.symbol >= 0 && lease.symbol < this.binding.symbols.length) {
        const borrowSym: rc<BindingSymbol> = this.binding.symbols[lease.symbol];
        bName = borrowSym.name;
        if (borrowSym.module >= 0 && borrowSym.node >= 0) {
          const borrowNode: rc<AstNode> = this.node(borrowSym.module, borrowSym.node);
          rel = relatedArg(this.graph.modules[borrowSym.module].file, borrowNode.start.offset, borrowNode.end.endOffset, "1. el préstamo activo '" + borrowSym.name + "' empieza aquí");
        }
      } else if (lease.module >= 0 && lease.begin >= 0) {
        rel = relatedArg(this.graph.modules[lease.module].file, lease.begin, lease.end > lease.begin ? lease.end : lease.begin + 1, "1. el préstamo activo empieza aquí");
      }
      rel = rel + primaryLabelArg("2. acceso en conflicto mientras el préstamo está activo");
      if (lease.module == module && lease.end > position) {
        rel = rel + relatedArg(this.graph.modules[lease.module].file, lease.end - 1, lease.end, "3. el préstamo" + (bName != "" ? " '" + bName + "'" : "") + " vuelve a usarse aquí");
      }
      this.report(module,id,"E4207: acceso a la fuente durante un préstamo activo" + rel);
    }
  }
  capturedByValue(owner: number, sid: number): boolean { return owner >= 0 && this.valueCaptures.has(owner*this.binding.symbols.length+sid); }
  // Capturas y préstamos ya son definitivos al empezar el flujo.
  indexFlow(): void {
    this.valueCaptures = new Set<number>(); this.leaseOrigins = new Map<number,number[]>(); this.fixedLeases = this.leases.length;
    for (const c of this.result.captures) if (c.mode == "value" || c.mode == "self") this.valueCaptures.add(this.vertex(c.module,c.closure)*this.binding.symbols.length+c.symbol);
    for (let at: number = 0; at < this.leases.length; at = at + 1) {
      let list: number[] = this.leaseOrigins.get(this.leases[at].root) ?? []; list.push(at); this.leaseOrigins.set(this.leases[at].root,list);
    }
  }
  // Desde una closure que comparte la variable, la función que la declara puede haber terminado.
  outlivedBy(module: number, id: number, sid: number): boolean { return this.sharedSymbols.has(sid) && this.owner(this.binding.files[module].nodeScopes[id]) != this.owner(this.binding.symbols[sid].scope); }
  read(module: number, id: number, sid: number, state: constRef<SafetyState>): void {
    if (sid < 0 || (this.binding.symbols[sid].module) < 0) return;
    const s: rc<BindingSymbol> = this.binding.symbols[sid]; if (!localBinding(s.kind) && !["Parameter","receiver"].includes(s.kind)) return;
    const scope: number = this.binding.files[module].nodeScopes[id];
    const reader: number = this.owner(this.kindOf(module,id) == NodeKind.ArrowFunctionExpression && scope >= 0 ? this.binding.scopes[scope].parent : scope);
    if (this.slot(state,sid) == 0 && !this.outlivedBy(module,id,sid) && !this.capturedByValue(reader,sid)) this.report(module,id,"E4001: uso antes de inicializar '" + s.name + "'");
    if (this.slot(state,sid) == 2 || this.slot(state,sid) == 3) {
      // #153: señalar dónde se movió (la última transferencia vista de ese símbolo).
      const site: string = this.moveLines[sid] >= 0 ? " en la línea " + numberToString(this.moveLines[sid]) : "";
      const help: string = "\nayuda: si necesitas los dos valores, copia antes de mover, usa constRef<T>/ref<T> o reasigna '" + s.name + "' antes de usarla";
      let rel: string = primaryLabelArg("2. uso de '" + s.name + "' después de moverlo");
      if (this.moveModules[sid] >= 0 && this.moveNodes[sid] >= 0) {
        const mn: rc<AstNode> = this.node(this.moveModules[sid], this.moveNodes[sid]);
        rel = relatedArg(this.graph.modules[this.moveModules[sid]].file, mn.start.offset, mn.end.endOffset, "1. '" + s.name + "' se transfirió con move() aquí") + rel;
      }
      this.report(module,id,(this.slot(state,sid) == 2 ? "E4102: '" + s.name + "' ya no se puede usar: se transfirió con move()" + site + help : "E4103: '" + s.name + "' puede haberse transferido con move() en algún camino" + (site == "" ? "" : " (" + "línea " + numberToString(this.moveLines[sid]) + ")") + help) + rel);
    }
    if (this.borrowSources[sid] < 0) this.access(module,id,sid,"read");
  }
  callBorrows(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const params: string[] = functionParams(this.result.files[module].signatures[id]);
    const display: boolean = ["print","printError","write","writeError"].includes(this.helper(module,id)) || (n.kind == NodeKind.MemberCallExpression && this.result.files[module].types[bindingChild(n,EdgeRole.Object)] == "Console");
    const comparison: boolean = n.kind == NodeKind.MemberCallExpression && n.get(AttributeKind.Method) == "includes" && memoryValue(this.result.files[module].types[bindingChild(n,EdgeRole.Object)]).endsWith("[]");
    let roots: number[] = []; let modes: string[] = []; let argNodes: number[] = []; let at: number = 0;
    // #346: un método que modifica su receptor lo recibe como ref<T>; ningún
    // argumento puede prestar (o mover) a la vez una parte de ese mismo origen.
    const receiverRoot: number = n.kind == NodeKind.MemberCallExpression && this.mutating(module,id) ? this.root(module,bindingChild(n,EdgeRole.Object)) : -1;
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
      const position: number = argumentParameter(this.result.files[module],edge.node,at);
      const arg: number = this.kindOf(module,edge.node) == NodeKind.NamedArgumentExpression ? this.childOf(module,edge.node,EdgeRole.Value) : edge.node;
      const actual: string = this.resolved(this.result.files[module].types[arg]); let expected: string = this.resolved(position < params.length ? argumentType(params[position],this.kindOf(module,edge.node) == NodeKind.SpreadElement) : actual);
      if (position < params.length && params[position].startsWith("...") && genericBase(params[position].slice(3,params[position].length)) == "pack") {
        const bundle: string = this.resolved(params[position].slice(3,params[position].length)); const elements: string[] = genericArguments(bundle); const slot: number = this.result.files[module].argumentElements[edge.node];
        this.memoryType(module,id,bundle,"argument");
        expected = (this.kindOf(module,edge.node) == NodeKind.SpreadElement ? bundle : slot >= 0 && slot < elements.length ? elements[slot] : actual);
      }
      const root: number = this.root(module,arg); const mode: string = borrowedType(expected) ? memoryMode(expected) : this.helper(module,arg) == "move" ? "move" : (display || comparison) && this.transferType(actual) ? "constRef" : "read";
      if (!display && !comparison && this.transferType(expected) && (borrowedType(actual) || (this.transferType(actual) && !this.freshTransfer(module,arg)))) this.report(module,arg,"E4101: argumento owner requiere move(identifier)");
      // #320: un temporal sí puede pasarse como constRef<T> (en C++ un const T&
      // vive hasta el final de la expresión y un préstamo no se guarda ni se
      // retorna, E4203). ref<T> sigue necesitando un lvalue.
      if (borrowedType(expected) && root < 0 && memoryMode(expected) != "constRef") this.report(module,arg,"E4208: un argumento prestado necesita un lvalue con origen conocido");
      if (borrowedType(expected) && root >= 0) this.access(module,arg,root,mode == "ref" ? "write" : "read");
      // #243: el objeto de un rc<T> es mutable aunque la variable sea const (como shared_ptr).
      if (mode == "ref" && root >= 0 && memoryMode(this.resolved(this.result.symbolTypes[root])) != "rc") {
        const s: rc<BindingSymbol> = this.binding.symbols[root];
        if (s.module >= 0 && localBinding(s.kind)) {
          const declaration: number = s.kind == "ArrayBinding" || s.kind == "ObjectBinding" ? this.binding.files[s.module].parents[s.node] : s.node;
          if (this.attributeOf(s.module,declaration,AttributeKind.Mutable) != "true") {
            const dNode: rc<AstNode> = this.node(s.module, declaration);
            const dFile: string = this.graph.modules[s.module].file;
            const off: number = dNode.start.offset;
            let extra: string = relatedArg(dFile, off, dNode.end.endOffset, "'" + s.name + "' se declaró como 'const' aquí");
            if (dNode.start.lexeme == "const" && dNode.start.endOffset > off) {
              extra = extra + suggestionArg(dFile, off, dNode.start.endOffset, "let", "cambia 'const' por 'let' en la declaración de '" + s.name + "'");
            }
            this.report(module,arg,"E4208: préstamo mutable de una constante" + extra);
          }
        }
        if (readonlyType(actual)) this.report(module,arg,"E4300: préstamo mutable de readonly");
      }
      for (let i: number = 0; i < roots.length; i = i + 1) if (root >= 0 && root == roots[i] && (mode == "ref" || modes[i] == "ref" || (mode == "move" && borrowedType(modes[i] + "<x>")) || (modes[i] == "move" && borrowedType(mode + "<x>")))) {
        const prevNode: rc<AstNode> = this.node(module, argNodes[i]);
        const rel: string = relatedArg(this.graph.modules[module].file, prevNode.start.offset, prevNode.end.endOffset, "1. primer préstamo (" + modes[i] + ") de esta variable aquí") + primaryLabelArg("2. conflicto con '" + mode + "' en la misma llamada");
        this.report(module,arg,"E4206: argumentos con préstamos/ownership incompatibles sobre la misma fuente" + rel);
      }
      if (receiverRoot >= 0 && root == receiverRoot && (borrowedType(expected) || mode == "move")) this.report(module,arg,"E4206: argumentos con préstamos/ownership incompatibles sobre la misma fuente: el método modifica el receptor y el argumento presta una parte de él; cópialo antes a una variable local");
      roots.push(root); modes.push(mode); argNodes.push(arg); at = at + 1;
    }
  }
  targets(module: number, id: number): number[] {
    const callback: number = this.effects.arrayCallback(module,id);
    const sid: number = this.reference(module,callback >= 0 ? callback : id);
    if (sid >= 0) for (let at: number = this.arguments.length - 1; at >= 0; at = at - 1) if (this.arguments[at].parameter == sid) {
      const actual = this.arguments[at]; return this.effects.points[this.effects.vertex(actual.module,actual.node)].targets;
    }
    return this.effects.callTargets(module,id);
  }
  observable(summaryId: number, sid: number, module: number, id: number): number {
    const parameters: number[] = this.effects.summaries[summaryId].parameters;
    for (let at: number = 0; at < parameters.length; at = at + 1) if (sid == parameters[at]) {
      if (!this.borrowedSymbol(sid)) return -1;
      return this.root(module,this.effects.actualInput(module,id,at));
    }
    if (this.binding.symbols[sid].kind == "receiver") return this.root(module,this.childOf(module,id,EdgeRole.Object));
    if (this.owner(this.binding.symbols[sid].scope) == this.vertex(this.effects.summaries[summaryId].module,this.effects.summaries[summaryId].node)) return -1;
    if (this.capturedByValue(this.vertex(this.effects.summaries[summaryId].module,this.effects.summaries[summaryId].node),sid)) return -1;
    return sid;
  }
  summaryPosition(summaryId: number, symbol: number, module: number, id: number): number {
    const parameters: number[] = this.effects.summaries[summaryId].parameters;
    for (let at: number = 0; at < parameters.length; at = at+1) if (parameters[at] == symbol && this.borrowedSymbol(symbol)) { const argument: number = this.effects.actualInput(module,id,at); return argument >= 0 ? argument : id; }
    if (this.binding.symbols[symbol].kind == "receiver") { const object: number = this.childOf(module,id,EdgeRole.Object); if (object >= 0) return object; }
    return id;
  }
  summary(summaryId: number, module: number, id: number, state: ref<SafetyState>): void {
    const summary = this.effects.summaries[summaryId];
    if (summary.invokes.length > 0 && this.effects.dispatched(module,id)) { this.unknown(module,id,state); return; }
    if (summary.invokes.length > 0) { this.report(module,id,"E4104: resumen recursivo con callbacks simbólicos todavía no demostrados"); return; }
    if (summary.unknown) this.unknown(module,id,state);
    for (const sid of summary.reads) { const root: number = this.observable(summaryId,sid,module,id); if (root >= 0) this.read(module,this.summaryPosition(summaryId,sid,module,id),root,state); }
    for (const sid of summary.writes) { const root: number = this.observable(summaryId,sid,module,id); if (root >= 0) this.access(module,this.summaryPosition(summaryId,sid,module,id),root,"write"); }
    for (const sid of summary.moves) {
      const root: number = this.observable(summaryId,sid,module,id);
      if (root >= 0) { const position: number = this.summaryPosition(summaryId,sid,module,id); this.read(module,position,root,state); this.access(module,position,root,"move"); if (this.slot(state,root) != 2) this.putSlot(state,root,3); }
    }
  }
  // Una llamada se reanaliza con precisión si la función llamada declara un
  // default con lectura en tiempo de ejecución. Más abajo en la cadena de
  // llamadas solo importa si ese default (aunque se omita) toca variables
  // globales, porque el resumen incluye sus lecturas y daría falsos E4001 o
  // conflictos; el resto ya lo cubre el resumen. Antes era siempre transitivo y
  // `main()` reanalizaba el programa entero (#344).
  defaultsNeedFlow(summaryId: number): boolean {
    if (this.defaultReads.has(summaryId)) return true; if (this.valueDefaults.has(summaryId)) return false;
    if (this.ownDefaults(summaryId)) { this.defaultReads.set(summaryId,true); return true; }
    let declarations: number[] = [summaryId];
    for (let at: number = 0; at < declarations.length; at = at+1) {
      const target: number = declarations[at];
      if (at > 0 && this.valueDefaults.has(target)) continue;
      if (at > 0 && this.ownDefaults(target) && this.touchesGlobals(target)) { this.defaultReads.set(summaryId,true); return true; }
      for (const callee of this.effects.summaries[target].callees) if (!declarations.includes(callee)) declarations.push(callee);
    }
    this.valueDefaults.set(summaryId,true); return false;
  }
  ownDefaults(target: number): boolean {
    const declaration = this.effects.summaries[target];
    for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Params) {
      const value: number = this.childOf(declaration.module,edge.node,EdgeRole.DefaultValue);
      if (value >= 0) { const expression: rc<AstNode> = this.node(declaration.module,value);
        const unary: number = expression.kind == NodeKind.UnaryExpression ? bindingChild(expression,EdgeRole.Operand) : -1;
        if (expression.kind != NodeKind.LiteralExpression && !(expression.kind == NodeKind.ArrayLiteralExpression && expression.edges.length == 0) && !(unary >= 0 && this.kindOf(declaration.module,unary) == NodeKind.LiteralExpression)) return true;
      }
    }
    return false;
  }
  touchesGlobals(target: number): boolean {
    for (const group of [this.effects.summaries[target].reads,this.effects.summaries[target].writes]) for (const symbol of group)
      if (symbol >= 0 && symbol < this.binding.symbols.length && localBinding(this.binding.symbols[symbol].kind) && this.owner(this.binding.symbols[symbol].scope) < 0) return true;
    return false;
  }
  summaryReason(summaryId: number, reason: string): boolean {
    // ESTATIC_FLOW_CONTRACTS_TRACE=1: por qué una llamada a otro módulo crea una dependencia de cuerpo.
    if (this.traceContracts && this.rootModule >= 0 && this.effects.summaries[summaryId].module != this.rootModule) printError("flow-contract "+this.graph.modules[this.rootModule].file+" <- "+this.graph.modules[this.effects.summaries[summaryId].module].file+":"+this.attributeOf(this.effects.summaries[summaryId].module,this.effects.summaries[summaryId].node,AttributeKind.Name)+" "+reason);
    if (this.trace && (this.visits) < 40) { const summary = this.effects.summaries[summaryId]; progressDetail("frontend: precise "+this.graph.modules[summary.module].file+":"+this.attributeOf(summary.module,summary.node,AttributeKind.Name)+" "+reason); }
    return false;
  }
  // Un parámetro constRef<T> de un T sin propiedad ni préstamos dentro está
  // cubierto por el resumen: la función solo puede leerlo. La reproducción del
  // cuerpo añadiría un préstamo de la raíz del argumento mientras dura la llamada,
  // que solo importa si la función escribe en esa misma raíz.
  readonlyArgument(summaryId: number, module: number, id: number, at: number, input: string): boolean {
    if (memoryMode(input) != "constRef") return false;
    const inner: string = memoryInner(input); if (memoryMode(inner) != "" || this.transferType(inner) || this.carrier(inner,[])) return false;
    const summary = this.effects.summaries[summaryId];
    if (summary.unknown || at >= summary.parameters.length || summary.parameters[at] < 0 || summary.retains.includes(summary.parameters[at])) return false;
    // Declarado así: con un T genérico instanciado a constRef el cuerpo puede hacer más.
    if (this.result.symbolTypes[summary.parameters[at]] != input) return false;
    const argument: number = this.effects.actualInput(module,id,at); if (argument < 0) return false;
    const root: number = this.root(module,argument); if (root < 0) return true;
    for (const symbol of summary.writes) if (this.observable(summaryId,symbol,module,id) == root) return false;
    return true;
  }
  // Un parámetro ref<T> de un T plano (sin propiedad ni préstamos dentro) también
  // queda cubierto por el resumen si no hay efectos opacos, la raíz está inicializada,
  // no hay préstamos activos sobre esa raíz y no hay aliasing con otro argumento.
  mutablePlainArgument(summaryId: number, module: number, id: number, at: number, input: string, state: constRef<SafetyState>): boolean {
    if (memoryMode(input) != "ref") return false;
    const inner: string = memoryInner(input); if (memoryMode(inner) != "" || this.transferType(inner) || this.carrier(inner,[])) return false;
    const summary = this.effects.summaries[summaryId];
    if (summary.unknown || at >= summary.parameters.length || summary.parameters[at] < 0 || summary.retains.includes(summary.parameters[at])) return false;
    if (this.result.symbolTypes[summary.parameters[at]] != input) return false;
    const argument: number = this.effects.actualInput(module,id,at); if (argument < 0) return false;
    const root: number = this.root(module,argument); if (root < 0) return false;
    if (this.slot(state,root) != 1) return false;
    for (const lease of this.leases) if (lease.end > lease.begin && lease.root == root) return false;
    // Evitar ocultar aliasing entre dos argumentos sobre la misma raíz (E4206).
    let argIdx: number = -1;
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) {
      argIdx = argIdx + 1;
      if (argIdx != at && this.root(module,edge.node) == root) return false;
    }
    const obj: number = this.childOf(module,id,EdgeRole.Object);
    if (obj >= 0 && this.root(module,obj) == root) return false;
    for (const sid of summary.reads) if (sid != summary.parameters[at] && this.observable(summaryId,sid,module,id) == root) return false;
    for (const sid of summary.writes) if (sid != summary.parameters[at] && this.observable(summaryId,sid,module,id) == root) return false;
    return true;
  }
  valueSummary(summaryId: number, module: number, id: number, state: constRef<SafetyState>): boolean {
    const summary = this.effects.summaries[summaryId]; const call: rc<AstNode> = this.node(module,id);
    // Opaque calls still run unknown() through summary(); replaying a value-only
    // body cannot expose additional caller storage. Borrowed/resource inputs,
    // captures and defaults remain on the precise path below.
    if (summary.invokes.length > 0 || summary.moves.length > 0 || (call.kind == NodeKind.NewExpression && summary.unknown)) return this.summaryReason(summaryId,"effects invokes="+numberToString(summary.invokes.length)+" moves="+numberToString(summary.moves.length));
    const frame: number = this.owner(this.binding.files[module].nodeScopes[id]);
    if (frame >= 0 && this.attributeOf(module,frame-this.offsets[module],AttributeKind.Name) == "constructor") {
      for (const field of this.constructorFields(module,id)) if (this.slot(state,field) != 1 && this.attributeOf(this.binding.symbols[field].module,this.binding.symbols[field].node,AttributeKind.Abstract) != "true") return this.summaryReason(summaryId,"constructor fields pending");
    }
    let parameterAt: number = -1;
    for (const input of functionParams(this.result.files[module].signatures[id])) {
      parameterAt = parameterAt+1;
      const value: string = input.startsWith("...") ? input.slice(3,input.length) : input;
      if (this.readonlyArgument(summaryId,module,id,parameterAt,value)) continue;
      if (this.mutablePlainArgument(summaryId,module,id,parameterAt,value,state)) continue;
      if (borrowedType(value) || this.transferType(value) || this.carrier(value,[])) return this.summaryReason(summaryId,"parameter "+value);
    }
    const returns: string = this.result.files[module].types[id]; if (this.transferType(returns) || this.carrier(returns,[])) return this.summaryReason(summaryId,"result "+returns);
    if (call.kind == NodeKind.MemberCallExpression) {
      const receiver: string = this.effects.receiver(module,id);
      if ((borrowedType(receiver) && summary.unknown) || this.transferType(receiver) || this.carrier(receiver,[])) return this.summaryReason(summaryId,"receiver "+receiver);
    }
    // Defaults with runtime reads/effects require the precise supplied-argument path.
    if (this.defaultsNeedFlow(summaryId)) return this.summaryReason(summaryId,"defaults");
    for (const group of [summary.reads,summary.writes]) for (const symbol of group) {
      const root: number = this.observable(summaryId,symbol,module,id); if (root < 0) continue;
      const value: string = this.result.symbolTypes[root];
      // Un constRef que se vuelve a pasar como constRef: leerlo es leer el original.
      if (memoryMode(this.result.symbolTypes[symbol]) == "constRef" && this.borrowedSymbol(root) && this.borrowMode(root) == "constRef" && !this.transferType(memoryInner(value)) && !this.carrier(memoryInner(value),[])) { const at: number = summary.parameters.indexOf(symbol); if (at >= 0) continue; }
      // Un ref<T> plano que se reenvía como ref<T> o constRef<T> sin efectos opacos ni préstamos activos sobre esa raíz.
      if ((memoryMode(this.result.symbolTypes[symbol]) == "ref" || memoryMode(this.result.symbolTypes[symbol]) == "constRef") && this.borrowedSymbol(root) && this.borrowMode(root) == "ref" && !summary.unknown && !this.transferType(memoryInner(value)) && !this.carrier(memoryInner(value),[])) {
        const at: number = summary.parameters.indexOf(symbol);
        if (at >= 0) {
          let activeLease: boolean = false;
          for (const lease of this.leases) if (lease.end > lease.begin && lease.root == root) { activeLease = true; break; }
          if (!activeLease) continue;
        }
      }
      // A method's receiver already denotes the caller's authorized handle.
      // summaryPosition preserves that expression, and summary() checks every
      // projected access. Other borrowed roots still require precise replay.
      if ((this.borrowedSymbol(root) && (this.binding.symbols[symbol].kind != "receiver" || summary.unknown)) || this.transferType(value) || this.carrier(value,[])) return this.summaryReason(summaryId,"root "+value);
      // summary() checks each projected read/write against live caller leases.
      // A lexical lease elsewhere is not a reason to replay the whole body.
    }
    for (const symbol of summary.writes) { const root: number = this.observable(summaryId,symbol,module,id); if (root >= 0 && this.slot(state,root) != 1) return this.summaryReason(summaryId,"uninitialized write"); }
    return true;
  }
  unknown(module: number, id: number, state: constRef<SafetyState>): void {
    // A symbolic callback parameter is an obligation on callers. Definitions
    // with no concrete caller keep that obligation in their effect summary.
    const callback: number = this.effects.arrayCallback(module,id);
    let symbolic: number = this.reference(module,callback >= 0 ? callback : id); let remaining: number = this.arguments.length + 1;
    while (symbolic >= 0 && this.binding.symbols[symbolic].kind == "Parameter" && remaining > 0) {
      let found: number = -1;
      for (let at: number = this.arguments.length - 1; at >= 0; at = at - 1) if (this.arguments[at].parameter == symbolic) { found = at; break; }
      if (found < 0) return;
      const actual = this.arguments[found]; const next: number = this.directRoot(actual.module,actual.node);
      if (next == symbolic) break; symbolic = next; remaining = remaining - 1;
    }
    // it.next() avanza el generador que tiene prestado su objeto: ese préstamo es el suyo.
    const advanced: number = this.kindOf(module,id) == NodeKind.MemberCallExpression && this.attributeOf(module,id,AttributeKind.Method) == "next" ? this.reference(module,this.childOf(module,id,EdgeRole.Object)) : -1;
    for (const lease of this.leases) if (lease.end > lease.begin && (advanced < 0 || lease.symbol != advanced)) {
      let live: boolean = lease.module == module && lease.owner == this.owner(this.binding.files[module].nodeScopes[id]) && (lease.begin) <= nodeBegin(this.node(module,id)) && (nodeBegin(this.node(module,id))) <= lease.end;
      for (const site of this.sites) if (lease.module == site.module && lease.owner == this.owner(this.binding.files[site.module].nodeScopes[site.node]) && (lease.begin) <= nodeBegin(this.node(site.module,site.node)) && (nodeBegin(this.node(site.module,site.node))) <= lease.end) live = true;
      if (live) {
        const current: number = this.owner(this.binding.files[module].nodeScopes[id]); let reachable: boolean = this.owner(this.binding.symbols[lease.root].scope) < 0 || this.sharedSymbols.has(lease.root);
        for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args && this.root(module,edge.node) == lease.root) reachable = true;
        for (const target of this.effects.callTargets(module,id)) if (this.effects.opaque(this.effects.summaries[target].module,this.effects.summaries[target].node)) {
          if (this.owner(this.binding.symbols[lease.root].scope) == current) reachable = true;
          for (const argument of this.arguments) if (argument.root == lease.root && this.owner(this.binding.symbols[argument.parameter].scope) == current && this.borrowedSymbol(argument.parameter)) reachable = true;
        }
        if (reachable) this.report(module,id,"E4104: efectos opacos durante un préstamo activo no demostrados");
      }
    }
    for (let global: number = 0; global < this.binding.symbols.length; global = global + 1) {
      const s = this.binding.symbols[global];
      if (localBinding(s.kind) && this.owner(s.scope) < 0 && this.moduleReaches(module, s.module) && (this.transferType(this.result.symbolTypes[global]) || this.slot(state,global) == 2 || this.slot(state,global) == 3)) this.report(module,id,"E4104: efectos opacos sobre globals no demostrados");
    }
  }
  moduleReaches(from: number, to: number): boolean {
    if (from == to) return true;
    if (from < 0 || to < 0 || from >= this.graph.modules.length || to >= this.graph.modules.length) return false;
    const count: number = this.graph.modules.length;
    const key: number = from * count + to;
    const cached: Optional<boolean> = this.moduleReach.get(key);
    if (cached.isPresent()) return cached.value();
    let seen: Set<number> = new Set<number>();
    seen.add(from);
    let queue: number[] = [from];
    for (let head: number = 0; head < queue.length; head = head + 1) {
      const current: number = queue[head];
      for (const dep of this.graph.modules[current].dependencies) {
        for (let m: number = 0; m < count; m = m + 1) {
          if (this.graph.modules[m].file == dep && !seen.has(m)) {
            seen.add(m);
            queue.push(m);
          }
        }
      }
    }
    for (let m: number = 0; m < count; m = m + 1) this.moduleReach.set(from * count + m, seen.has(m));
    return seen.has(to);
  }
  suspension(module: number, id: number): void {
    const offset: number = this.kindOf(module,id) == NodeKind.AwaitExpression ? nodeEnd(this.node(module,id)) : nodeBegin(this.node(module,id)); const owner: number = this.owner(this.binding.files[module].nodeScopes[id]);
    for (const lease of this.leases) if (lease.end > lease.begin) {
      let live: boolean = lease.module == module && lease.owner == owner && lease.begin <= offset && offset < lease.end;
      for (const site of this.sites) {
        const use: number = this.kindOf(site.module,site.node) == NodeKind.AwaitExpression ? nodeEnd(this.node(site.module,site.node)) : nodeBegin(this.node(site.module,site.node));
        if (lease.module == site.module && lease.owner == this.owner(this.binding.files[site.module].nodeScopes[site.node]) && lease.begin <= use && use < lease.end) live = true;
      }
      if (live) this.report(module,id,"E4204: un préstamo vivo no puede atravesar una suspensión");
    }
  }
  consumeTask(module: number, id: number, state: ref<SafetyState>): void {
    // Una promesa dentro de un any se puede esperar las veces que haga falta.
    if (dynamicType(memoryValue(this.result.files[module].types[id]))) return;
    const root: number = this.root(module,id); this.access(module,id,root,"move");
    if (this.helper(module,id) == "move") return;
    if (this.kindOf(module,id) == NodeKind.IdentifierExpression) { if (root >= 0) this.putSlot(state,root,2); }
    else if (this.kindOf(module,id) == NodeKind.MemberExpression || this.kindOf(module,id) == NodeKind.IndexExpression) setSafetyPath(state,this.projectionKey(module,id),2);
  }
  awaitTasks(module: number, id: number, input: number, state: ref<SafetyState>, active: number[], detached: boolean = false): void {
    // await de una promesa de C++ (@cpp_native): no toca el estado del programa.
    if ((this.kindOf(module,input) == NodeKind.CallExpression || this.kindOf(module,input) == NodeKind.MemberCallExpression) && this.effects.nativeCall(module,input)) return;
    const sources: number[] = this.effects.taskSources(module,input); const before: SafetyState = state; let joined: SafetyState = state; joined.exit = "unreachable";
    if (sources.length == 0) { if (!this.effects.taskCollection(module,id) && this.kindOf(module,id) != NodeKind.ForOfStatement) this.unknown(module,id,state); return; }
    for (const source of sources) {
      let choice: SafetyState = before;
      if (source < 0) { this.unknown(module,id,choice); joined = this.join(joined,choice); continue; }
      const m: number = this.effects.sourceModule(source); const creation: number = source-this.effects.offsets[m];
      if (!this.effects.builtin(m,creation)) for (const target of this.effects.callTargets(m,creation)) {
        if (!this.effects.asynchronous(target)) continue;
        const summary = this.effects.summaries[target]; const owner: number = this.vertex(summary.module,summary.node);
        if (detached) {
          if (summary.unknown) this.report(module,id,"E4204: spawn requiere efectos de la tarea demostrados");
          for (const sid of summary.reads) if (this.owner(this.binding.symbols[sid].scope) < 0 && (this.transferType(this.result.symbolTypes[sid]) || this.slot(state,sid) != 1)) this.report(module,id,"E4204: spawn no puede retener un global con ownership o sin inicializar");
          for (const sid of summary.moves) if (this.owner(this.binding.symbols[sid].scope) < 0) this.report(module,id,"E4204: spawn no puede mover un global sin duración demostrada");
          for (const sid of summary.writes) if (this.owner(this.binding.symbols[sid].scope) < 0 && this.transferType(this.result.symbolTypes[sid])) this.report(module,id,"E4204: spawn no puede modificar un global con ownership");
        } else if (active.includes(owner) || active.length >= 64) this.summary(target,module,id,choice);
        else {
          this.sites.push(new SafetyCallSite(module,id));
          this.invokeTarget(m,creation,new SafetyTarget(summary.module,summary.node),choice,active,"resume"); this.sites.pop();
        }
      }
      joined = this.join(joined,choice);
    }
    state = joined;
  }
  invoke(module: number, id: number, state: ref<SafetyState>, active: number[], repeat: boolean = true): void {
    if (this.effects.builtin(module,id)) return;
    if (repeat && this.effects.arrayCallback(module,id) >= 0) {
      const n: rc<AstNode> = this.node(module,id); let object: number = bindingChild(n,EdgeRole.Object);
      if (object < 0 && this.effects.callbackInputs(module,id).length > 0) object = this.effects.callbackInputs(module,id)[0];
      const root: number = this.root(module,object);
      const leaseStart: number = this.leases.length;
      if (root >= 0) {
        const owner: number = this.owner(this.binding.files[module].nodeScopes[id]);
        let lease: BorrowLease = new BorrowLease(module,-1,root,owner,nodeBegin(n),"constRef"); lease.end = nodeEnd(n); this.leases.push(lease);
      }
      if (genericBase(memoryValue(this.result.files[module].types[object])) == "Optional") {
        let choice: SafetyState = state; this.invoke(module,id,choice,active,false); state = this.join(state,choice);
        while (this.leases.length > leaseStart) this.leases.pop(); return;
      }
      let head: SafetyState = state;
      while (true) {
        let iteration: SafetyState = head; this.invoke(module,id,iteration,active,false);
        const merged: SafetyState = this.join(head,iteration); let same: boolean = true;
        if (!this.sameSlots(head,merged)) same = false;
        if (!this.samePaths(head,merged)) same = false; head = merged; if (same) break;
      }
      state = head; while (this.leases.length > leaseStart) this.leases.pop(); return;
    }
    const targets: number[] = this.targets(module,id);
    if (targets.length == 0) { this.unknown(module,id,state); return; }
    const before: SafetyState = state; let joined: SafetyState = state;
    joined.exit = "unreachable";
    // Por una interfaz basta el resumen de cada implementación: repetir sus cuerpos cerraría
    // ciclos que el programa no tiene, y los tipos de la interfaz no son los de la clase.
    const dispatched: boolean = this.effects.dispatched(module,id);
    for (const summaryId of targets) {
      const summary = this.effects.summaries[summaryId]; let choice: SafetyState = before;
      const target: SafetyTarget = new SafetyTarget(summary.module,summary.node); const owner: number = this.vertex(target.module,target.node);
      if (!this.effects.implemented(target.module,target.node)) this.unknown(module,id,choice);
      else if (this.effects.asynchronous(summaryId)) {
        if (dispatched || active.includes(owner) || active.length >= 64) this.summary(summary.creation,module,id,choice);
        else this.invokeTarget(module,id,target,choice,active,"creation");
      }
      else if (dispatched || active.includes(owner) || active.length >= 64 || this.valueSummary(summaryId,module,id,choice)) this.summary(summaryId,module,id,choice);
      // A profundidad >= 2 sin préstamos léxicos activos ni efectos opacos/moves/callbacks, el contrato resume el efecto en O(1) sin perder precisión local.
      else if (active.length >= 2 && this.leases.length == 0 && !summary.unknown && summary.moves.length == 0 && summary.invokes.length == 0 && !this.defaultsNeedFlow(summaryId)) this.summary(summaryId,module,id,choice);
      // Experimento #344: ESTATIC_FLOW_CONTRACTS=1 resume las llamadas a otros módulos;
      // =2 resume todas (prueba de estrés de lo que el contrato aún no cubre).
      else if (this.crossContracts == 2 || (this.crossContracts == 1 && target.module != module)) this.summary(summaryId,module,id,choice);
      else {
        if (this.rootModule >= 0 && target.module != this.rootModule) this.bodyDeps.set(this.rootModule*65536+target.module,true);
        this.invokeTarget(module,id,target,choice,active);
      }
      joined = this.join(joined,choice);
    }
    state = joined;
  }
  invokeTarget(module: number, id: number, target: SafetyTarget, state: ref<SafetyState>, active: number[], phase: string = "body"): void {
    this.visits = this.visits+1;
    if (this.trace && this.visits % 10000 == 0) progressDetail("frontend: flow calls "+numberToString(this.visits)+" "+this.graph.modules[target.module].file+":"+this.attributeOf(target.module,target.node,AttributeKind.Name)+" depth "+numberToString(active.length));
    const owner: number = this.vertex(target.module,target.node);
    const substitutionStart: number = this.substitutions.length;
    let classScope: number = this.binding.files[target.module].nodeScopes[target.node];
    while (classScope >= 0 && this.binding.scopes[classScope].kind != "ClassDeclaration") classScope = this.binding.scopes[classScope].parent;
    if (classScope >= 0) {
      const scope = this.binding.scopes[classScope]; const declaration: rc<AstNode> = this.node(scope.module,scope.node); const object: number = this.childOf(module,id,EdgeRole.Object);
      const receiver: string = this.resolved(memoryValue(object >= 0 ? this.effects.receiver(module,id) : this.result.files[module].types[id])); const inputs: string[] = genericArguments(receiver); let at: number = 0;
      for (const edge of declaration.edges) if (edge.role == EdgeRole.TypeParameters) { if (at < inputs.length) { this.substitutions.push("@" + numberToString(this.binding.files[scope.module].declarations[edge.node])); this.substitutionTypes.push(inputs[at]); } at = at+1; }
    }
    const patterns: string[] = functionParams(this.result.files[target.module].types[target.node]); const values: string[] = functionParams(this.result.files[module].signatures[id]);
    for (const edge of this.node(target.module,target.node).edges) if (edge.role == EdgeRole.TypeParameters) {
      const token: string = "@" + numberToString(this.binding.files[target.module].declarations[edge.node]); let inferred: string = "";
      for (let at: number = 0; at < patterns.length && at < values.length; at = at+1) {
        const value: string = resourceSubstitution(patterns[at],this.resolved(values[at]),token); if (value != "") inferred = value;
      }
      if (inferred != "") { this.substitutions.push(token); this.substitutionTypes.push(inferred); }
    }
    const argumentStart: number = this.arguments.length; const leaseStart: number = this.leases.length;
    let saved: SafetyState = state; const returnStart: number = this.returns.length; if (phase != "resume") this.sites.push(new SafetyCallSite(module,id));
    this.initializeFields(target.module,target.node,state);
    this.index(); const ownedEnd: number = owner >= 0 && owner < this.nodes ? this.ownedStart[owner + 1] : 0;
    for (let at: number = owner >= 0 && owner < this.nodes ? this.ownedStart[owner] : 0; at < ownedEnd; at = at + 1) { const sid: number = this.ownedSymbols[at];
      this.putSlot(state,sid,(this.binding.symbols[sid].kind == "receiver" ? 1 : 0)); this.initializePath(state,"s" + numberToString(sid));
      const object: number = this.childOf(module,id,EdgeRole.Object);
      if (this.binding.symbols[sid].kind == "receiver" && object >= 0) { const pendingPush = new SafetyArgument(sid,module,object,this.root(module,object)); this.arguments.push(pendingPush); }
    }
    let next: number[] = active; next.push(owner);
    let parameterIndex: number = 0; let actualNodes: number[] = [];
    for (const edge of this.node(target.module,target.node).edges) if (edge.role == EdgeRole.Params) actualNodes.push(-1);
    let sourcePosition: number = 0;
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) {
      const position: number = argumentParameter(this.result.files[module],edge.node,sourcePosition);
      if (position < actualNodes.length) {
        let value: number = edge.node; if (this.kindOf(module,edge.node) == NodeKind.NamedArgumentExpression) value = this.childOf(module,edge.node,EdgeRole.Value);
        else if (this.kindOf(module,edge.node) == NodeKind.SpreadElement) value = this.childOf(module,edge.node,EdgeRole.Expression);
        actualNodes[position] = value;
      }
      sourcePosition = sourcePosition + 1;
    }
    if (this.effects.synchronousCallbacks(module,id).length > 0) {
      actualNodes = this.effects.callbackInputs(module,id);
      // El índice de (valor, índice) no tiene nodo de argumento.
      let count: number = 0; for (const edge of this.node(target.module,target.node).edges) if (edge.role == EdgeRole.Params) count = count + 1;
      while (actualNodes.length < count) actualNodes.push(-1);
    }
    for (const edge of this.node(target.module,target.node).edges) if (edge.role == EdgeRole.Params) {
      if (phase != "resume" && actualNodes[parameterIndex] < 0) this.expression(target.module,this.childOf(target.module,edge.node,EdgeRole.DefaultValue),state,next);
      const parameter: number = this.binding.files[target.module].declarations[edge.node]; if (parameter >= 0) this.putSlot(state,parameter,1);
      const value: number = actualNodes[parameterIndex] >= 0 ? actualNodes[parameterIndex] : this.childOf(target.module,edge.node,EdgeRole.DefaultValue);
      const valueModule: number = actualNodes[parameterIndex] >= 0 ? module : target.module;
      if (value >= 0) {
        const root: number = this.root(valueModule,value); this.arguments.push(new SafetyArgument(parameter,valueModule,value,root));
        if (root >= 0 && this.borrowedSymbol(parameter)) {
          const bodyNode: number = this.childOf(target.module,target.node,EdgeRole.Body);
          let lease: BorrowLease = new BorrowLease(target.module,parameter,root,owner,nodeBegin(this.node(target.module,bodyNode)),this.borrowMode(parameter));
          lease.end = nodeEnd(this.node(target.module,bodyNode)); this.leases.push(lease);
        }
      }
      if (parameter >= 0 && this.parameterProperty(target.module,edge.node) && this.transferType(this.result.symbolTypes[parameter])) this.putSlot(state,parameter,2);
      parameterIndex = parameterIndex + 1;
    }
    const body: number = this.childOf(target.module,target.node,EdgeRole.Body);
    const breakStart: number = this.breaks.length; const continueStart: number = this.continues.length;
    if (phase != "creation") { if (this.kindOf(target.module,body) == NodeKind.BlockStatement) this.walk(target.module,body,state,next); else this.expression(target.module,body,state,next); }
    if (state.exit == "") this.fieldsInitialized(target.module,target.node,state);
    for (let at: number = returnStart; at < this.returns.length; at = at + 1) { const incoming = this.returns[at]; state = this.join(state,incoming); }
    while (this.returns.length > returnStart) this.returns.pop(); if (phase != "resume") this.sites.pop();
    state.exit = "";
    for (let at: number = owner >= 0 && owner < this.nodes ? this.ownedStart[owner] : 0; at < ownedEnd; at = at + 1) { const sid: number = this.ownedSymbols[at]; this.putSlot(state,sid,this.slot(saved,sid)); this.restorePaths(state,saved,sid); }
    for (const sid of this.constructorFields(target.module,target.node)) this.putSlot(state,sid,this.slot(saved,sid));
    while (this.arguments.length > argumentStart) this.arguments.pop(); while (this.leases.length > leaseStart) this.leases.pop();
    while (this.breaks.length > breakStart) this.breaks.pop(); while (this.continues.length > continueStart) this.continues.pop();
    while (this.substitutions.length > substitutionStart) { this.substitutions.pop(); this.substitutionTypes.pop(); }
  }
  constant(module: number, id: number): string {
    if (id < 0) return "true"; const n: rc<AstNode> = this.node(module,id);
    return n.kind == NodeKind.LiteralExpression && n.get(AttributeKind.LiteralType) == "boolean" ? n.get(AttributeKind.Value) : "";
  }
  presence(module: number, id: number): string {
    const helper: string = this.helper(module,id);
    if (helper == "optionalSome") return "true";
    if (helper == "optionalNone") return "false";
    return "";
  }
  expression(module: number, id: number, state: ref<SafetyState>, active: number[]): void {
    if (id < 0) return; const n: rc<AstNode> = this.node(module,id);
    const metaIdx: number = getMetaNodeIndex(this.result.files[module],id);
    if (metaIdx >= 0) {
      const meta = this.result.files[module].metaNodes[metaIdx];
      if (meta.kind == "forEachField") {
        if (meta.objArg >= 0) this.expression(module,meta.objArg,state,active);
        if (meta.objSym >= 0) {
          const objRoot: number = meta.objArg >= 0 ? this.root(module,meta.objArg) : -1;
          if (objRoot >= 0) this.borrowSources[meta.objSym] = objRoot;
          this.putSlot(state,meta.objSym,1); this.initializePath(state,"s" + numberToString(meta.objSym));
        }
        for (const step of meta.stepNodes) {
          if (this.kindOf(module,step) == NodeKind.BlockStatement) this.walk(module,step,state,active);
          else this.expression(module,step,state,active);
        }
      }
      return;
    }
    if (this.substitutions.length > 0) {
      if (n.kind == NodeKind.AsExpression) {
        const source: string = this.result.files[module].types[bindingChild(n,EdgeRole.Expression)]; const target: string = this.result.files[module].types[id];
        if (this.transferType(source) != this.transferType(target)) this.report(module,id,"E4101: un cast genérico no puede borrar ni fabricar ownership");
      }
      if (n.kind == NodeKind.AssignmentExpression || n.kind == NodeKind.CompoundAssignmentExpression || n.kind == NodeKind.UpdateExpression) {
        let target: number = bindingChild(n,EdgeRole.Target);
        while (target >= 0) {
          const current: rc<AstNode> = this.node(module,target); if (![NodeKind.MemberExpression,NodeKind.IndexExpression].includes(current.kind)) break;
          const object: number = bindingChild(current,EdgeRole.Object);
          if (readonlyType(this.resolved(this.result.files[module].types[object]))) this.report(module,target,"E4300: escritura genérica a través de una vista readonly"); target = object;
        }
        if (n.kind == NodeKind.AssignmentExpression) this.transferValue(module,bindingChild(n,EdgeRole.Value));
      }
      if (n.kind == NodeKind.ArrayLiteralExpression || n.kind == NodeKind.ObjectProperty || n.kind == NodeKind.TernaryExpression) for (const edge of n.edges) if ([EdgeRole.Elements,EdgeRole.Value,EdgeRole.ThenBranch,EdgeRole.ElseBranch].includes(edge.role)) this.transferValue(module,edge.node);
    }
    if (n.kind == NodeKind.SpreadElement && genericBase(this.result.files[module].types[id]) == "pack") this.transferValue(module,bindingChild(n,EdgeRole.Expression));
    if (n.kind == NodeKind.AwaitExpression) {
      const input: number = bindingChild(n,EdgeRole.Operand); this.expression(module,input,state,active);
      this.suspension(module,id); this.consumeTask(module,input,state); this.awaitTasks(module,id,input,state,active); return;
    }
    if (n.kind == NodeKind.IdentifierExpression) {
      this.read(module,id,this.reference(module,id),state);
      if (!this.projection(module,id)) this.readPaths(module,id,state);
      if (n.get(AttributeKind.Name) == "this") {
        const parent: number = this.binding.files[module].parents[id];
        // super(…) va antes de dar valor a los campos propios.
        const before: boolean = parent >= 0 && this.kindOf(module,parent) == NodeKind.MemberCallExpression && this.attributeOf(module,parent,AttributeKind.Method) == "$super.";
        if (!before && (parent < 0 || this.kindOf(module,parent) != NodeKind.MemberExpression)) this.fieldsInitialized(module,id,state);
      } return;
    }
    if ((n.kind == NodeKind.MemberExpression || n.kind == NodeKind.IndexExpression) && !this.projection(module,id)) this.readPaths(module,id,state);
    if (n.kind == NodeKind.MemberExpression) {
      const field: number = this.constructorField(module,id);
      if (field >= 0 && this.slot(state,field) != 1) this.report(module,id,"Lectura de campo antes de inicializar '" + this.binding.symbols[field].name + "'");
    }
    if (n.kind == NodeKind.ArrowFunctionExpression) { for (const c of this.result.captures) if (c.module == module && c.closure == id && c.mode != "self" && !(this.sharedSymbols.has(c.symbol) && this.slot(state,c.symbol) == 0 && (this.graph.modules[module].refObjects || this.usedAhead(c)))) {
      this.read(module,id,c.symbol,state);
      if (this.substitutions.length > 0 && (this.transferType(this.result.symbolTypes[c.symbol]) || borrowedType(this.resolved(this.result.symbolTypes[c.symbol])))) this.report(module,id,"E4209: una instancia genérica no puede ocultar captura de ownership");
    } return; }
    if (n.kind == NodeKind.AssignmentExpression || n.kind == NodeKind.CompoundAssignmentExpression || n.kind == NodeKind.UpdateExpression) {
      const target: number = bindingChild(n,EdgeRole.Target); const value: number = bindingChild(n,EdgeRole.Value);
      if (value >= 0) this.expression(module,value,state,active);
      const field: number = this.constructorField(module,target);
      if (n.kind == NodeKind.AssignmentExpression && [NodeKind.MemberExpression,NodeKind.IndexExpression].includes(this.kindOf(module,target))) {
        const object: number = this.childOf(module,target,EdgeRole.Object);
        // Read storage/projection roots without reading the moved field being replaced.
        const root: number = this.directRoot(module,object); this.read(module,object,root,state);
        const index: number = this.childOf(module,target,EdgeRole.Index); if (index >= 0) this.expression(module,index,state,active);
      } else if (this.kindOf(module,target) != NodeKind.IdentifierExpression || n.kind != NodeKind.AssignmentExpression) this.expression(module,target,state,active);
      if (field >= 0) {
        const f = this.binding.symbols[field];
        if (this.attributeOf(f.module,f.node,AttributeKind.Readonly) == "true" && this.attributeOf(f.module,f.node,AttributeKind.Optional) != "true" && this.slot(state,field) != 0) this.report(module,target,"Campo readonly ya inicializado en alguna ruta: '" + f.name + "'");
        this.putSlot(state,field,1);
      }
      const sid: number = this.root(module,target);
      if (sid >= 0 && this.kindOf(module,target) == NodeKind.IdentifierExpression && this.slot(state,sid) == 0 && !this.outlivedBy(module,id,sid)) this.report(module,target,"E4001: escritura antes de inicializar");
      this.access(module,target,sid,"write");
      this.writePaths(module,target,state); this.initializePath(state,this.projectionKey(module,target));
      if (this.kindOf(module,target) == NodeKind.IdentifierExpression && sid >= 0) this.putSlot(state,sid,1);
      return;
    }
    if (n.kind == NodeKind.BinaryExpression && (n.get(AttributeKind.Operator) == "&&" || n.get(AttributeKind.Operator) == "||")) {
      const left: number = bindingChild(n,EdgeRole.Left); this.expression(module,left,state,active);
      const known: string = this.constant(module,left); const skip: string = n.get(AttributeKind.Operator) == "&&" ? "false" : "true";
      if (known == skip) return;
      let right: SafetyState = state; this.expression(module,bindingChild(n,EdgeRole.Right),right,active);
      if (known == "") state = this.join(state,right); else state = right;
      return;
    }
    if (n.kind == NodeKind.BinaryExpression && n.get(AttributeKind.Operator) == "??") {
      const left: number = bindingChild(n,EdgeRole.Left); this.expression(module,left,state,active);
      const present: string = this.presence(module,left); if (present == "true") return;
      let fallback: SafetyState = state; this.expression(module,bindingChild(n,EdgeRole.Right),fallback,active);
      if (present == "false") state = fallback; else state = this.join(state,fallback); return;
    }
    if (n.kind == NodeKind.TernaryExpression) {
      const condition: number = bindingChild(n,EdgeRole.Condition); this.expression(module,condition,state,active);
      let yes: SafetyState = state; let no: SafetyState = state; const known: string = this.constant(module,condition);
      if (known != "false") this.expression(module,bindingChild(n,EdgeRole.ThenBranch),yes,active);
      if (known != "true") this.expression(module,bindingChild(n,EdgeRole.ElseBranch),no,active);
      if (known == "true") state = yes; else if (known == "false") state = no; else state = this.join(yes,no); return;
    }
    if (n.kind == NodeKind.CallExpression || n.kind == NodeKind.MemberCallExpression || n.kind == NodeKind.NewExpression) {
      if (n.kind == NodeKind.CallExpression) this.read(module,id,this.reference(module,id),state);
      const object: number = bindingChild(n,EdgeRole.Object); if (object >= 0) this.expression(module,object,state,active);
      const conditional: boolean = n.kind == NodeKind.MemberCallExpression && n.get(AttributeKind.Optional) == "true";
      const present: string = conditional ? this.presence(module,object) : "true";
      if (conditional && present == "false") return;
      const skipped: SafetyState = state;
      // El tipo de un new es "#sid" o "#sid<...>": la clase se lee del propio tipo.
      if (n.kind == NodeKind.NewExpression) { const sid: number = canonicalSymbol(this.result.files[module].types[id]); if (sid >= 0 && sid < this.binding.symbols.length) {
        const s: rc<BindingSymbol> = this.binding.symbols[sid];
        if (s.kind == "ClassDeclaration") for (const edge of this.node(s.module,s.node).edges) if (edge.role == EdgeRole.Fields && this.attributeOf(s.module,edge.node,AttributeKind.IsStatic) != "true") this.expression(s.module,this.childOf(s.module,edge.node,EdgeRole.DefaultValue),state,active);
      } }
      for (const edge of n.edges) if (edge.role == EdgeRole.Args) this.expression(module,edge.node,state,active);
      // p.then(f) se queda con la promesa, como await p.
      if (this.effects.promiseChain(module,id)) { this.consumeTask(module,object,state); return; }
      if (this.helper(module,id) == "move") {
        const arg: number = bindingChild(n,EdgeRole.Args); const sid: number = this.root(module,arg); this.access(module,id,sid,"move");
        if (this.kindOf(module,arg) == NodeKind.IdentifierExpression) { if (sid >= 0) { this.putSlot(state,sid,2); this.moveLines[sid] = this.node(module,id).start.line; this.moveModules[sid] = module; this.moveNodes[sid] = id; } }
        else { const projectionKey: string = this.projectionKey(module,arg); if (projectionKey == "") this.report(module,arg,"E4104: move requiere una procedencia de campo demostrada"); else setSafetyPath(state,projectionKey,2); }
      } else if (this.helper(module,id) != "ref" && this.helper(module,id) != "constRef") {
        this.callBorrows(module,id);
        if (this.mutating(module,id) && object >= 0) { if (readonlyType(this.resolved(this.effects.receiver(module,id)))) this.report(module,id,"E4300: método mutante sobre una vista readonly"); this.access(module,object,this.root(module,object),"write"); }
        if (this.effects.taskCollection(module,id)) {
          this.suspension(module,id); let head: SafetyState = state;
          while (true) {
            let iteration: SafetyState = head; this.awaitTasks(module,id,bindingChild(n,EdgeRole.Args),iteration,active);
            const merged: SafetyState = this.join(head,iteration); let same: boolean = this.samePaths(head,merged);
            if (!this.sameSlots(head,merged)) same = false;
            head = merged; if (same) break;
          } state = head;
        }
        if (this.helper(module,id) == "spawn") this.awaitTasks(module,id,bindingChild(n,EdgeRole.Args),state,active,true);
        if (this.helper(module,id) == "" || this.helper(module,id) == "match") this.invoke(module,id,state,active);
      }
      if (conditional && present == "") state = this.join(skipped,state);
      return;
    }
    for (const edge of n.edges) this.expression(module,edge.node,state,active);
  }
  loop(module: number, id: number, state: ref<SafetyState>, active: number[]): void {
    const n: rc<AstNode> = this.node(module,id); const init: number = bindingChild(n,EdgeRole.Initializer); if (init >= 0) this.walk(module,init,state,active);
    const iteration: boolean = n.kind == NodeKind.ForOfStatement || n.kind == NodeKind.ForInStatement;
    if (iteration) this.expression(module,bindingChild(n,n.kind == NodeKind.ForOfStatement ? EdgeRole.Iterable : EdgeRole.Target),state,active);
    if (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true") { this.suspension(module,id); this.consumeTask(module,bindingChild(n,EdgeRole.Iterable),state); }
    const condition: number = bindingChild(n,EdgeRole.Condition); const known: string = iteration ? "" : this.constant(module,condition);
    const entry: SafetyState = state; let head: SafetyState = state; let exits: SafetyState = state; exits.exit = "unreachable";
    const breakStart: number = this.breaks.length; const continueStart: number = this.continues.length;
    // Monotone join over the finite slot domain; stop at the fixed point,
    // rather than assuming four traversals suffice for every dependency chain.
    while (true) {
      let body: SafetyState = head; this.expression(module,condition,body,active);
      if (known != "true") exits = this.join(exits,body);
      if (known == "false") break;
      if (iteration) { const sid: number = this.binding.files[module].declarations[bindingChild(n,EdgeRole.Binding)]; if (sid >= 0) { this.putSlot(body,sid,1); this.initializePath(body,"s"+numberToString(sid)); } }
      if (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true") this.awaitTasks(module,id,bindingChild(n,EdgeRole.Iterable),body,active);
      this.walk(module,bindingChild(n,EdgeRole.Body),body,active);
      for (let at: number = breakStart; at < this.breaks.length; at = at + 1) { const incoming = this.breaks[at]; exits = this.join(exits,incoming); }
      for (let at: number = continueStart; at < this.continues.length; at = at + 1) { const incoming = this.continues[at]; body = this.join(body,incoming); }
      while (this.breaks.length > breakStart) this.breaks.pop(); while (this.continues.length > continueStart) this.continues.pop();
      if (body.exit != "") break;
      this.expression(module,bindingChild(n,EdgeRole.Increment),body,active);
      const next: SafetyState = this.join(entry,body); let same: boolean = true;
      if (!this.sameSlots(head,next)) same = false;
      if (!this.samePaths(head,next)) same = false; head = next; if (same) break;
    }
    state = exits; if (state.exit == "unreachable") state.exit = "return";
  }
  // Dentro de un try cualquier sentencia puede lanzar: al catch se llega con el estado de antes o
  // el de después de cada una, y lo que se mueve en una de ellas puede estar movido.
  walk(module: number, id: number, state: ref<SafetyState>, active: number[]): void {
    if (this.tries.length == 0) { this.walkStatement(module,id,state,active); return; }
    if (id < 0 || state.exit != "") return; this.mayThrow(state); this.walkStatement(module,id,state,active); this.mayThrow(state);
  }
  mayThrow(state: constRef<SafetyState>): void {
    let reached: SafetyState = state; reached.exit = "";
    for (let at: number = 0; at < this.tries.length; at = at+1) { const collected: SafetyState = this.tries[at]; this.tries[at] = this.join(collected,reached); }
  }
  tryStatement(module: number, id: number, state: ref<SafetyState>, active: number[]): void {
    const n: rc<AstNode> = this.node(module,id); const handler: number = bindingChild(n,EdgeRole.Handler); const last: number = bindingChild(n,EdgeRole.Finalizer);
    // Dos recolectores: lo que puede llegar al catch y lo que puede llegar al finally.
    this.tries.push(state); if (handler >= 0) this.tries.push(state);
    this.walk(module,bindingChild(n,EdgeRole.Body),state,active);
    if (handler >= 0) {
      let caught: SafetyState = this.tries[this.tries.length-1]; caught.exit = ""; this.tries.pop(); this.walk(module,handler,caught,active);
      if (state.exit != "" && caught.exit != "") state.exit = "return"; else state = this.join(state,caught);
    }
    let any: SafetyState = this.tries[this.tries.length-1]; any.exit = ""; this.tries.pop();
    if (last >= 0) { this.walk(module,last,any,active); if (any.exit != "") { state = any; state.exit = "return"; } else if (state.exit == "") this.walk(module,last,state,active); }
  }
  walkStatement(module: number, id: number, state: ref<SafetyState>, active: number[]): void {
    if (id < 0 || state.exit != "") return; const n: rc<AstNode> = this.node(module,id);
    if (this.substitutions.length > 0) {
      if ((n.kind == NodeKind.VariableDeclaration || n.kind == NodeKind.UsingDeclaration) && !borrowedType(this.result.files[module].types[id])) this.transferValue(module,bindingChild(n,EdgeRole.Initializer));
      if (n.kind == NodeKind.ReturnStatement) this.transferValue(module,bindingChild(n,EdgeRole.Value));
    }
    if (n.kind == NodeKind.Program || n.kind == NodeKind.BlockStatement) {
      for (const edge of n.edges) if (edge.role == EdgeRole.Statements) this.walk(module,edge.node,state,active); return;
    }
    if (n.kind == NodeKind.VariableDeclaration || n.kind == NodeKind.UsingDeclaration) {
      this.expression(module,bindingChild(n,EdgeRole.Initializer),state,active);
      for (const edge of n.edges) if (edge.role == EdgeRole.ArrayBindings || edge.role == EdgeRole.ObjectBindings) {
        const fallback: number = this.childOf(module,edge.node,EdgeRole.DefaultValue);
        if (fallback >= 0) { let choice: SafetyState = state; this.expression(module,fallback,choice,active); state = this.join(state,choice); }
        const target: number = this.binding.files[module].declarations[edge.node]; if (target >= 0) this.putSlot(state,target,1);
      }
      const sid: number = this.binding.files[module].declarations[id]; if (sid >= 0) this.putSlot(state,sid,1); return;
    }
    if (n.kind == NodeKind.DeleteStatement) {
      const target: rc<AstNode> = this.node(module,bindingChild(n,EdgeRole.Target)); const object: number = bindingChild(target,EdgeRole.Object);
      this.expression(module,object,state,active); this.readPaths(module,object,state); this.expression(module,bindingChild(target,EdgeRole.Index),state,active); this.access(module,id,this.root(module,object),"write"); return;
    }
    if (n.kind == NodeKind.ExpressionStatement) {
      this.expression(module,bindingChild(n,EdgeRole.Expression),state,active);
      // #236: tras una llamada que devuelve never el flujo no sigue.
      if (bindingChild(n,EdgeRole.Expression) >= 0 && this.result.files[module].types[bindingChild(n,EdgeRole.Expression)] == "never") state.exit = "return";
      return;
    }
    if (n.kind == NodeKind.ReturnStatement) { this.expression(module,bindingChild(n,EdgeRole.Value),state,active); this.fieldsInitialized(module,id,state); this.returns.push(state); state.exit = "return"; return; }
    if (n.kind == NodeKind.ThrowStatement) { this.expression(module,bindingChild(n,EdgeRole.Value),state,active); this.mayThrow(state); state.exit = "return"; return; }
    if (n.kind == NodeKind.TryStatement) { this.tryStatement(module,id,state,active); return; }
    if (n.kind == NodeKind.IfStatement) {
      const comptimeBranch: string = this.result.files[module].types[id];
      if (comptimeBranch == "!comptime-then") { this.walk(module,bindingChild(n,EdgeRole.ThenBranch),state,active); return; }
      if (comptimeBranch == "!comptime-else") { this.walk(module,bindingChild(n,EdgeRole.ElseBranch),state,active); return; }
      const condition: number = bindingChild(n,EdgeRole.Condition); this.expression(module,condition,state,active); const known: string = this.constant(module,condition);
      let yes: SafetyState = state; let no: SafetyState = state;
      if (known != "false") this.walk(module,bindingChild(n,EdgeRole.ThenBranch),yes,active);
      if (known != "true") this.walk(module,bindingChild(n,EdgeRole.ElseBranch),no,active);
      if (known == "true") state = yes; else if (known == "false") state = no;
      else if (yes.exit != "" && no.exit != "") { state = yes; state.exit = "return"; }
      else state = this.join(yes,no); return;
    }
    if (n.kind == NodeKind.SwitchStatement) {
      this.expression(module,bindingChild(n,EdgeRole.Discriminant),state,active);
      const entry: SafetyState = state; let falling: SafetyState = state; falling.exit = "unreachable";
      let exits: SafetyState = falling; let hasDefault: boolean = false; const breakStart: number = this.breaks.length;
      for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) {
        const clause: rc<AstNode> = this.node(module,edge.node); if (clause.kind == NodeKind.DefaultClause) hasDefault = true;
        let body: SafetyState = this.join(entry,falling);
        for (const item of clause.edges) if (item.role == EdgeRole.Body) this.walk(module,item.node,body,active);
        for (let at: number = breakStart; at < this.breaks.length; at = at + 1) { const incoming = this.breaks[at]; exits = this.join(exits,incoming); }
        while (this.breaks.length > breakStart) this.breaks.pop();
        falling = body;
      }
      exits = this.join(exits,falling); if (!hasDefault && this.result.files[module].matchCoverage[id] != "total") exits = this.join(exits,entry);
      state = exits; return;
    }
    if ([NodeKind.WhileStatement,NodeKind.ForStatement,NodeKind.ForOfStatement,NodeKind.ForInStatement].includes(n.kind)) { this.loop(module,id,state,active); return; }
    if (n.kind == NodeKind.BreakStatement || n.kind == NodeKind.ContinueStatement) {
      if (n.kind == NodeKind.BreakStatement) this.breaks.push(state); else this.continues.push(state);
      state.exit = (n.kind == NodeKind.BreakStatement ? "break" : "continue"); return;
    }
    if (n.kind == NodeKind.ExportDefaultDeclaration) {
      const declaration: number = bindingChild(n,EdgeRole.Declaration);
      if (isExpressionNodeKind(this.kindOf(module,declaration))) this.expression(module,declaration,state,active); else this.walk(module,declaration,state,active);
    }
  }
  flow(): void {
    this.readonlyReceivers = new Map<string,boolean>(); this.memoReceivers = true; // capturas y efectos ya son definitivos
    this.indexFlow();
    const globalProfile=profileBegin();
    let globals: SafetyState = new SafetyState(this.binding.symbols.length);
    globals.localsZero = true; // todas las variables locales empiezan sin inicializar
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) { this.rootModule = m; if (this.trace) progressDetail("frontend: global flow "+numberToString(m)); this.walk(m,this.graph.modules[m].cached.result.ast.root,globals,[]); }
    profileEnd("flow-globals",globalProfile);
    let modules:number[]=[];let nodes:number[]=[];
    const cacheProfile=profileBegin(); const cache: FlowCacheState = this.flowCache(); profileEnd("flow-cache",cacheProfile,"hits="+numberToString(cache.hits));
    const definitionsProfile=profileBegin();const jobs:number=analysisJobs();
    this.collectFlow = true; this.deferFlow = true; this.findings = []; this.bodyDeps = new Map<number,boolean>();
    for(let m:number=0;m<this.graph.modules.length;m=m+1)if(!cache.hit[m])for(let id:number=0;id<this.result.files[m].types.length;id=id+1)if(isCallableNodeKind(this.kindOf(m,id))&&this.binding.files[m].nodeScopes[id]>=0&&this.result.files[m].types[id]!="!meta-unrolled"){modules.push(m);nodes.push(id);}
    if(jobs>1&&nodes.length>1)this.parallelDefinitions(modules,nodes,jobs);else this.definitions(modules,nodes,0,nodes.length);
    this.collectFlow = false; this.deferFlow = false; this.rootModule = -1;
    this.publishFlows(cache);
    profileEnd("flow-definitions",definitionsProfile,"functions="+numberToString(nodes.length)+" jobs="+numberToString(jobs)+" precise_calls="+numberToString(this.visits)+" cached_modules="+numberToString(cache.hits));
    if (this.trace) progressDetail("frontend: flow complete, "+numberToString(this.visits)+" precise calls");
  }
  flowPath(id: string): string { return this.graph.analysisCache+"/flows/"+contentHash(id)+".json"; }
  flowCache(): FlowCacheState {
    let cache: FlowCacheState = new FlowCacheState(); const count: number = this.graph.modules.length;
    for (let m: number = 0; m < count; m = m+1) { cache.hit.push(false); cache.keys.push(""); cache.ids.push(""); cache.tokens.push(""); }
    if (this.graph.analysisCache == "" || syntaxIdentity() == "" || this.result.diagnostics.length > 0) return cache;
    // Las claves de módulo se calculan como si el proyecto fuera válido: los flujos
    // solo añaden diagnósticos, que forman parte de lo que se guarda.
    let probe: CheckResult = this.result; probe.success = true; attachModuleRecords(this.graph,this.binding,probe); const records = probe.moduleRecords;
    if (records.length != count) return cache;
    let byId: Map<string,number> = new Map<string,number>();
    for (let m: number = 0; m < count; m = m+1) {
      const record = records[m]; if (record.semanticKey == "" || record.id == "") return cache;
      cache.ids[m] = record.id; byId.set(record.id,m);
      cache.tokens[m] = contentHash("ets-flow-body-1|"+record.sourceHash+"|"+record.interfaceHash);
      cache.keys[m] = contentHash("ets-flow-2|"+record.semanticKey+"|"+this.graph.analysisKey+"|"+numberToString(this.crossContracts));
    }
    cache.enabled = true;
    for (let m: number = 0; m < count; m = m+1) {
      const snapshot: string[] = readSnapshot(this.flowPath(cache.ids[m])); if (snapshot.length < 2 || snapshot[1] != "" || snapshot[0] == "") continue;
      const value = JSON.parseValue(snapshot[0]);
      const key = jsonObjectGet(value,"key"); const deps = jsonObjectGet(value,"deps"); const findings = jsonObjectGet(value,"findings");
      if (!jsonIsString(key) || jsonAsString(key) != cache.keys[m] || !jsonIsArray(deps) || !jsonIsArray(findings)) { if (environment("ESTATIC_FLOW_CACHE_TRACE") == "1") printError("flow-cache miss "+this.graph.modules[m].file+" key"); continue; }
      let valid: boolean = true;
      for (let at: number = 0; at < jsonArrayLength(deps) && valid; at = at+1) {
        const dep = jsonArrayGet(deps,at); if (!jsonIsArray(dep) || jsonArrayLength(dep) != 2 || !jsonIsString(jsonArrayGet(dep,0)) || !jsonIsString(jsonArrayGet(dep,1))) { valid = false; break; }
        const found: Optional<number> = byId.get(jsonAsString(jsonArrayGet(dep,0))); const target: number = found.isPresent() ? found.value() : -1;
        if (target < 0 || cache.tokens[target] != jsonAsString(jsonArrayGet(dep,1))) { valid = false; if (environment("ESTATIC_FLOW_CACHE_TRACE") == "1") printError("flow-cache miss "+this.graph.modules[m].file+" dep "+(target >= 0 ? this.graph.modules[target].file : "?")); }
      }
      const start: number = cache.findings.length;
      for (let at: number = 0; at < jsonArrayLength(findings) && valid; at = at+1) {
        const item = jsonArrayGet(findings,at); if (!jsonIsArray(item) || jsonArrayLength(item) != 4 || !jsonIsString(jsonArrayGet(item,0)) || !jsonIsNumber(jsonArrayGet(item,1)) || !jsonIsString(jsonArrayGet(item,2)) || !jsonIsString(jsonArrayGet(item,3))) { valid = false; break; }
        const found: Optional<number> = byId.get(jsonAsString(jsonArrayGet(item,0))); const module: number = found.isPresent() ? found.value() : -1; const node: number = jsonAsNumber(jsonArrayGet(item,1));
        if (module < 0 || cache.tokens[module] != jsonAsString(jsonArrayGet(item,3)) || node < 0 || Math.floor(node) != node || node >= this.result.files[module].types.length) { valid = false; break; }
        cache.findings.push(new FlowFinding(module,node,jsonAsString(jsonArrayGet(item,2)),m));
      }
      if (!valid) { while (cache.findings.length > start) cache.findings.pop(); continue; }
      cache.hit[m] = true; cache.hits = cache.hits+1;
    }
    return cache;
  }
  publishFlows(cache: FlowCacheState): void {
    // Mismo orden que el análisis completo: por módulo raíz y, dentro, por función.
    for (let m: number = 0; m < this.graph.modules.length; m = m+1) {
      if (cache.hit[m]) { for (const finding of cache.findings) if (finding.root == m) this.report(finding.module,finding.node,finding.message); }
      else for (const finding of this.findings) if (finding.root == m) this.report(finding.module,finding.node,finding.message);
    }
    for (const finding of this.findings) if (finding.root < 0) this.report(finding.module,finding.node,finding.message);
    if (!cache.enabled || this.flowFailed) return;
    for (let m: number = 0; m < this.graph.modules.length; m = m+1) if (!cache.hit[m]) {
      let output: string[] = ["{\"key\":"+quoteSource(cache.keys[m])+",\"deps\":["]; let separator: string = "";
      for (const key of this.bodyDeps.keys()) if (Math.floor(key/65536) == m) { const target: number = key-m*65536; output.push(separator+"["+quoteSource(cache.ids[target])+","+quoteSource(cache.tokens[target])+"]"); separator = ","; }
      output.push("],\"findings\":["); separator = "";
      for (const finding of this.findings) if (finding.root == m) { output.push(separator+"["+quoteSource(cache.ids[finding.module])+","+numberToString(finding.node)+","+quoteSource(finding.message)+","+quoteSource(cache.tokens[finding.module])+"]"); separator = ","; }
      output.push("]}"); publishRecord(this.flowPath(cache.ids[m]),output.join(""));
    }
  }
  definition(m:number,id:number):void{
    this.rootModule = m;
    const n=this.node(m,id);
      const owner: number = this.vertex(m,id); let state: SafetyState = new SafetyState(this.binding.symbols.length);
      this.initializeFields(m,id,state);
      this.index(); const ownedEnd: number = owner >= 0 && owner < this.nodes ? this.ownedStart[owner + 1] : 0;
      for (let at: number = owner >= 0 && owner < this.nodes ? this.ownedStart[owner] : 0; at < ownedEnd; at = at + 1) { const sid: number = this.ownedSymbols[at]; if (localBinding(this.binding.symbols[sid].kind) || this.binding.symbols[sid].kind == "Parameter") this.putSlot(state,sid,0); }
      for (const edge of n.edges) if (edge.role == EdgeRole.Params) {
        this.expression(m,this.childOf(m,edge.node,EdgeRole.DefaultValue),state,[owner]);
        const sid: number = this.binding.files[m].declarations[edge.node]; if (sid >= 0) { this.putSlot(state,sid,1); if (this.parameterProperty(m,edge.node) && this.transferType(this.result.symbolTypes[sid])) this.putSlot(state,sid,2); }
      }
      const body: number = bindingChild(n,EdgeRole.Body); if (body < 0) return;
      this.tries = []; this.breaks = []; this.continues = []; this.returns = []; this.sites = []; this.arguments = [];
      if (this.kindOf(m,body) == NodeKind.BlockStatement) {
        this.walk(m,body,state,[owner]);
        if (state.exit == "") this.fieldsInitialized(m,id,state);
        // Al llegar al final, una función que devuelve T | undefined devuelve undefined, como en TypeScript.
        const promised: boolean = (n.get(AttributeKind.Async) == "true" || n.get(AttributeKind.IsAsync) == "true") && genericBase(functionReturn(this.result.files[m].types[id])) == "Promise"; const ending: string = promised ? genericArguments(functionReturn(this.result.files[m].types[id]))[0] : functionReturn(this.result.files[m].types[id]);
        if (genericBase(ending) != "Optional" && !looseType(ending) && this.node(m,body).start.kind != ";" && (functionReturn(this.result.files[m].types[id]) != "void" && functionReturn(this.result.files[m].types[id]) != "never" && n.get(AttributeKind.Generator) != "true" && !((n.get(AttributeKind.Async) == "true" || n.get(AttributeKind.IsAsync) == "true") && functionReturn(this.result.files[m].types[id]) == "Promise<void>")) && state.exit != "return") this.report(m,id,"E3004: No todas las rutas de la función devuelven un valor\nayuda: añade un 'return' de tipo '" + functionReturn(this.result.files[m].types[id]) + "' al final, o cambia el tipo de retorno a 'void' si no debe devolver nada" + catalogArg("tipo", functionReturn(this.result.files[m].types[id])));
      } else this.expression(m,body,state,[owner]);
  }
  definitions(modules: number[], nodes: number[], begin: number, end: number): void {
    for (let at: number = begin; at < end; at = at+1) this.definition(modules[at],nodes[at]);
  }
  flowWire(task: number, count: number): string {
    let output: string[] = ["{\"task\":"+numberToString(task)+",\"count\":"+numberToString(count)+",\"visits\":"+numberToString(this.visits)+",\"findings\":["];
    let separator: string = "";
    for (const finding of this.findings) {
      output.push(separator+"["+numberToString(finding.module)+","+numberToString(finding.node)+","+quoteSource(finding.message)+","+numberToString(finding.root)+"]"); separator = ",";
    }
    output.push("],\"deps\":["); separator = "";
    for (const key of this.bodyDeps.keys()) { output.push(separator+numberToString(key)); separator = ","; }
    output.push("]}"); return output.join("");
  }
  mergeFlow(text: string, task: number, count: number): boolean {
    if (text == "") return false;
    const value = JSON.parseValue(text);
    const taskValue = jsonObjectGet(value,"task"); const countValue = jsonObjectGet(value,"count");
    const visits = jsonObjectGet(value,"visits"); const findings = jsonObjectGet(value,"findings");
    if (!jsonIsNumber(taskValue) || !jsonIsNumber(countValue) || jsonAsNumber(taskValue) != task || jsonAsNumber(countValue) != count || !jsonIsNumber(visits) || jsonAsNumber(visits) < 0 || !jsonIsArray(findings)) return false;
    for (let at: number = 0; at < jsonArrayLength(findings); at = at+1) {
      const item = jsonArrayGet(findings,at);
      if (!jsonIsArray(item) || jsonArrayLength(item) != 4) return false;
      const m = jsonArrayGet(item,0); const n = jsonArrayGet(item,1); const message = jsonArrayGet(item,2); const r = jsonArrayGet(item,3);
      if (!jsonIsNumber(m) || !jsonIsNumber(n) || !jsonIsString(message) || !jsonIsNumber(r)) return false;
      const module: number = jsonAsNumber(m); const node: number = jsonAsNumber(n);
      if (module < 0 || module >= this.graph.modules.length || Math.floor(module) != module || node < 0 || node >= this.result.files[module].types.length || Math.floor(node) != node) return false;
    }
    const deps = jsonObjectGet(value,"deps"); if (!jsonIsArray(deps)) return false;
    for (let at: number = 0; at < jsonArrayLength(deps); at = at+1) { const key = jsonArrayGet(deps,at); if (!jsonIsNumber(key)) return false; }
    this.visits = this.visits+jsonAsNumber(visits);
    for (let at: number = 0; at < jsonArrayLength(findings); at = at+1) {
      const item = jsonArrayGet(findings,at);
      this.findings.push(new FlowFinding(jsonAsNumber(jsonArrayGet(item,0)),jsonAsNumber(jsonArrayGet(item,1)),jsonAsString(jsonArrayGet(item,2)),jsonAsNumber(jsonArrayGet(item,3))));
    }
    for (let at: number = 0; at < jsonArrayLength(deps); at = at+1) this.bodyDeps.set(jsonAsNumber(jsonArrayGet(deps,at)),true);
    return true;
  }
  parallelDefinitions(modules: number[], nodes: number[], requested: number): void {
    // Fork only after global flow and effect summaries are complete. Workers
    // retain the entire recursive/context-sensitive analysis, but mutate only
    // their private snapshot. Only ordered diagnostic records cross the boundary.
    const jobs: number = Math.min(requested,nodes.length);
    const size: number = Math.max(1,Math.ceil(nodes.length/(jobs*8)));
    const count: number = Math.ceil(nodes.length/size);
    const directory = temporaryDirectory();
    if (directory == "") { this.report(0,this.graph.modules[0].cached.result.ast.root,"ANALYSIS_WORKER_FAILED: "+hostError()); return; }
    let pids: number[] = []; let next: number = 0; let complete: number = 0; let failed: boolean = false;
    if (this.trace) progressDetail("frontend: flow workers jobs="+numberToString(jobs)+" batches="+numberToString(count));
    const workersProfile = profileBegin();
    while (complete < count && !failed) {
      while (next < count && pids.length < jobs) {
        const task: number = next; const pid: number = forkWorker();
        if (pid < 0) { failed = true; break; }
        if (pid == 0) {
          this.trace = false; this.collectFlow = true; this.findings = []; this.bodyDeps = new Map<number,boolean>(); this.visits = 0;
          this.definitions(modules,nodes,task*size,Math.min(nodes.length,(task+1)*size));
          const ok: boolean = writeText(directory+"/"+numberToString(task)+".json",this.flowWire(task,Math.min(size,nodes.length-task*size)));
          finishWorker(ok ? 0 : 125); return;
        }
        pids.push(pid); next = next+1;
      }
      let advanced: boolean = false;
      for (let at: number = pids.length-1; at >= 0; at = at-1) {
        const status: number = poll(pids[at]); if (status < 0) continue;
        advanced = true; if (status != 0) failed = true;
        pids[at] = pids[pids.length-1]; pids.pop(); complete = complete+1;
      }
      if (!advanced && !failed) pause(2);
    }
    if (failed) { for (const pid of pids) terminate(pid); for (const pid of pids) waitWorker(pid); }
    profileEnd("flow-workers",workersProfile,"batches="+numberToString(count)+" jobs="+numberToString(jobs));
    const mergeProfile = profileBegin(); let bytes: number = 0;
    // Merge only after every fork: all workers must inherit the same snapshot.
    // Source order, rather than completion order, preserves diagnostic ordering.
    if (!failed) for (let task: number = 0; task < count; task = task+1) {
      const text = readText(directory+"/"+numberToString(task)+".json"); bytes = bytes+text.length;
      if (hostError() != "" || !this.mergeFlow(text,task,Math.min(size,nodes.length-task*size))) { failed = true; break; }
    }
    profileEnd("flow-merge",mergeProfile,"payload_chars="+numberToString(bytes));
    for (let task: number = 0; task < count; task = task+1) remove(directory+"/"+numberToString(task)+".json");
    remove(directory);
    if (failed) this.flowFailed = true;
    if (failed) this.report(0,this.graph.modules[0].cached.result.ast.root,"ANALYSIS_WORKER_FAILED: el análisis paralelo no se completó; no se puede aceptar el proyecto");
  }
  run(): CheckResult {
    if(analysisJobs()<1){this.report(0,this.graph.modules[0].cached.result.ast.root,"ANALYSIS_JOBS: ESTATIC_ANALYSIS_JOBS debe ser un entero entre 1 y 32");return this.result;}
    const memoryProfile=profileBegin();
    if (this.trace) progressDetail("frontend: memory and captures");
    this.memoryContracts(); this.captures(); this.result.borrows = this.leases;
    profileEnd("memory-captures",memoryProfile);
    const effectsProfile=profileBegin();
    if (this.trace) progressDetail("frontend: effects");
    this.effects = new EffectAnalyzer(this.graph,this.binding,this.result); this.effects.trace = this.trace; this.effects.analyze(); this.result.files = this.effects.checked.files; this.result.effects = this.effects.summaries;
    profileEnd("effects",effectsProfile);
    const provenanceProfile=profileBegin();
    if (this.trace) progressDetail("frontend: provenance and visibility");
    this.provenance(); this.shareObjects();
    // Lo compartido lo ven otras closures aunque solo lo lean: los efectos se rehacen contando con ello.
    if (this.sharedSymbols.size > 0) { this.effects = new EffectAnalyzer(this.graph,this.binding,this.result); this.effects.trace = this.trace; this.effects.analyze(); this.result.files = this.effects.checked.files; this.result.effects = this.effects.summaries; }
    this.visibility(); profileEnd("provenance-visibility",provenanceProfile); if (this.trace) progressDetail("frontend: flow"); this.flow(); this.result.borrows = this.leases; return this.result;
  }
}
export function validateSafety(graph: ModuleGraph, binding: BindingResult, result: ref<CheckResult>, trace: boolean = false): void {
  let analyzer: SafetyAnalyzer = new SafetyAnalyzer(graph,binding,result); analyzer.trace = trace; result = analyzer.run();
}
