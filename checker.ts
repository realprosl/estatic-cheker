import { catalogArg, catalogVariant, closestName, diagnosticAt, primaryLabelArg, relatedArg, suggestionArg, SourceDiagnostic } from "../diag/index";
import { canonicalFile, environment, environmentDefined, exists, fileMetadata, progressDetail, readText } from "../platform/index";
import {profileBegin,profileEnd} from "../analysis/index";
import { AttributeKind, EdgeRole, NodeKind, isCallableNodeKind, isExpressionNodeKind, nodeKindName, operatorMethodNames, AstNode, AstAttribute, AstEdge } from "../parser/index";
import { nativeBuiltinSignatures, BindingScope, BoundReference, BindingResult, BindingSymbol, bindingChild, callableBinding } from "../binder/index";
import { ModuleGraph, claimGraph, ownModule, ownNode } from "../modules/index";
import { dynamicType, looseType, localBinding, tupleRest, sharedType, typedArrayElement, bytesType, bytesMutates, dataViewAccessor, joinTypes, ungroupElement, splitTypes, functionClose, functionParams, functionReturn, restPosition, argumentType, numericType, primitiveType, typeCompatible, replaceType, replaceTypesSimultaneous, memoryMode, memoryInner, memoryValue, ownedType, borrowedType, readonlyType, semanticArray, semanticTuple, semanticElement, containsMemory, fixedArraySize, fixedArrayElement, semanticFixedArray, genericBase, genericArguments, canonicalSymbol, literalType, literalKind, literalValue, literalTypeText, literalTypePrefix } from "./types";

import { TypedFile, CheckResult, NativeDecorator, NativeTypeQuery, MetaNode, MetaParamEntry, MetaFieldEntry, MetaMethodEntry, getMetaNodeIndex, setMetaNode } from "./model";
export { TypedFile, CheckResult } from "./model";
import { metaIntrinsicName, metaClassSymbol, formatMetaType, formatMetaModuleName, enclosingCallableInfo, collectVisibleFields, collectVisibleMethods, collectEnumOrUnionValues, evalMetaStaticString, evalMetaStaticBool, containsGenericMeta } from "./meta";
import { attachModuleRecords } from "./module-records";
import { evaluateNativeComptime } from "./comptime";
import { rewriteOperatorCall, awaitReturned } from "./operators";
import { validateSafety } from "./safety";
import { Throwers, mixedModes } from "./throwers";
import { resourceType, resourceSubstitution, resourceFields, ResourceFields } from "./ownership";
import { nativeNumericLiteral, nativeUnaryPromotion, nativeBinaryPromotion, nativeIntegerText, nativeInteger64 } from "./numeric";

export class NativeChecker {
  graph: ModuleGraph; binding: BindingResult; result: CheckResult; symbolStates: number[]; depth: number; switches: number; compatibilityDepth: number;
  // Se comprueba un módulo con --ref-objects (#534): los objetos se comparten; con --node además se admite varianza estilo Node.
  sharing: boolean; nodeVariance: boolean; readonlyCovariant: boolean;
  // El checker ha añadido nodos al árbol (addNode): miembros y referencias que no están en los índices, y si
  // alguna clase tiene [Symbol.iterator].
  patched: boolean; extraMembers: Map<string,number[]>; extraReferences: Map<string,number[]>; iterates: boolean; converts: boolean; definite: Set<string>;
  // Algún módulo usa --any o --unknown.
  dynamics: boolean; sparing: boolean;
  // Nombres con get o set en alguna clase: solo en ellos se mira si c.nombre es una llamada.
  accessors: Set<string>;
  // Variables que un bucle asigna y se han dado por estrechadas al entrar, y las que no lo estaban al volver.
  assumed: number[]; broken: number[]; loopReady: boolean;
  narrowedSymbols: number[]; narrowedTypes: string[]; trace: boolean;
  // Lo que puede lanzar, si el programa mezcla módulos con excepciones y sin ellas (#533).
  throwers: Throwers;
  // #213: rutas de acceso estrechadas (x.cause, this.a.b). Cada ruta tiene un id
  // negativo en narrowedSymbols: -(posición en narrowedPaths) - 2.
  narrowedPaths: string[]; narrowableRoots: number[];
  // indexAssignments(): variables que se asignan, y las que se asignan o usan desde otra función.
  truthNodes: Set<string>;
  bodySignatures: Map<string,number>; parameterContexts: Map<string,string>; hierarchy: boolean; parentTypes: Map<number,string>;
  arrowSymbols: Map<string,number[]>; arrowTypes: Map<string,string[]>;
  assigned: Set<number>; closureAssigned: Set<number>; closureUsed: Set<number>; assignmentsReady: boolean;
  // Nombres de las funciones y métodos que reciben algún ref<T>.
  referenceNames: Set<string>;
  // Memoiza que metodo muta su receptor. Los arrays se copian al pasarlos,
  // asi que la cache vive en la clase y no en un argumento recursivo.
  // 0 = no muta, 1 = muta, 2 = en curso (ciclo).
  mutationCache: Map<string,number>;
  shapeDepth: number;
  // #223: literales sin tipo con la misma forma comparten tipo (el primero).
  literalShapeKeys: string[]; literalShapeTypes: string[];
  // #273: comprobación en compilación de JSON.parse<T>("texto constante").
  jsonText: string; jsonAt: number;
  // #227: argumentos ("@sid" → tipo) del alias condicional que se está instanciando.
  conditionFrom: string[]; conditionTo: string[];
  // #240: tipo de lo que hace yield el function* que se está comprobando ("" fuera).
  yieldTypes: string[];
  // Variables con un it.next() en el programa.
  stepped: Set<number>; steppedReady: boolean; sentTypes: string[];
  // Índices para no recorrer todos los símbolos/referencias en cada consulta:
  // miembros por ámbito ("módulo:nodo" → símbolos en orden de sid), referencias
  // por nodo (vértice = offset del módulo + nodo) y campos aún sin tipo.
  indexed: boolean; memberGroups: Map<string,number>; memberStart: number[]; memberList: number[];
  offsets: number[]; referenceStart: number[]; referenceList: number[]; pendingFields: number[]; transferMemo: Map<string,boolean>; resourceIndex: ResourceFields;
  // #503: interfaces sintéticas de literales cuya comprobación espera al final.
  nulls: boolean; // ¿se escribe null en algún sitio?
  literalsReady: boolean; deferredModules: number[]; deferredNodes: number[];
  // estatic_ts#506: retorno esperado por el contexto de cada arrow sin anotar ("módulo:nodo").
  arrowReturns: Map<string,string>;
  // --infer-returns: retorno ya deducido de cada función sin `: Tipo` ("módulo:nodo") y, si no se
  // puede, por qué ("recursive" o "unknown").
  deduced: Map<string,string>; deduceFailed: Map<string,string>;
  // Las que se están deduciendo, una dentro de otra: su tipo provisional ("" si aún no hay) y si
  // alguien lo ha pedido sin haberlo. deducingLowest: la más externa a la que le pasó.
  deducing: string[]; deducingTypes: string[]; deducingHit: boolean[]; deducingLowest: number; deduceHits: number;
  // Valores de los return (o yield) que se van viendo y si cada uno dependía de una recursión.
  collectedTypes: string[]; collectedTaints: boolean[];
  // Los yield vistos: su valor y, si es yield*, el tipo de cada elemento.
  collectedYields: number[]; collectedElements: string[];
  // Funciones sin retorno deducido y sin ningún error que lo explique (dependen de otra que falla).
  undeducedModules: number[]; undeducedNodes: number[];
  // Lo memorizado mientras se deduce: con una recursión se tipó sin saber su retorno y se rehace.
  journalSymbols: number[]; journalKeys: string[]; journalModules: number[]; journalNodes: number[];
  constructor(graph: ModuleGraph, binding: BindingResult) {
    this.throwers = new Throwers(new ModuleGraph(""),new BindingResult()); this.nulls = false; this.literalsReady = false; this.deferredModules = []; this.deferredNodes = []; this.arrowReturns = new Map<string,string>();
    this.deduced = new Map<string,string>(); this.deduceFailed = new Map<string,string>(); this.deducing = []; this.deducingTypes = []; this.deducingHit = []; this.deducingLowest = 1000000; this.deduceHits = 0;
    this.stepped = new Set<number>(); this.steppedReady = false; this.collectedYields = []; this.collectedElements = []; this.collectedTypes = []; this.collectedTaints = []; this.journalSymbols = []; this.journalKeys = []; this.journalModules = []; this.journalNodes = []; this.undeducedModules = []; this.undeducedNodes = [];
    this.graph = graph; claimGraph(this.graph); this.binding = binding; this.result = new CheckResult(); this.symbolStates = []; this.depth = 0; this.switches = 0; this.compatibilityDepth = 0; this.readonlyCovariant = false;
    this.patched = false; this.extraMembers = new Map<string,number[]>(); this.extraReferences = new Map<string,number[]>(); this.iterates = false; for (const symbol of binding.symbols) if (symbol.name == "__iterator") this.iterates = true; this.converts = false; for (const m of graph.modules) if (m.refObjects) for (const symbol of binding.symbols) if (symbol.kind == "ClassMethod" && (symbol.name == "valueOf" || symbol.name == "toString")) this.converts = true;
    this.definite = new Set<string>(); for (const symbol of binding.symbols) if (symbol.kind == "ClassField" && symbol.module >= 0 && symbol.node >= 0 && graph.modules[symbol.module].cached.result.ast.nodes[symbol.node].get(AttributeKind.Form) == "definite") this.definite.add(symbol.name);
    this.sparing = false; this.dynamics = false; for (const item of graph.modules) if (item.anyValues || item.unknownValues) this.dynamics = true;
    this.accessors = new Set<string>(); for (const symbol of binding.symbols) if (symbol.name.startsWith("get ") || symbol.name.startsWith("set ")) this.accessors.add(symbol.name.slice(4,symbol.name.length));
    this.sharing = false; this.nodeVariance = false; this.assumed = []; this.broken = []; this.loopReady = false; this.narrowedSymbols = []; this.narrowedTypes = []; this.trace = false; this.narrowedPaths = []; this.narrowableRoots = [];
    this.assigned = new Set<number>(); this.closureAssigned = new Set<number>(); this.closureUsed = new Set<number>(); this.assignmentsReady = false; this.referenceNames = new Set<string>(); this.bodySignatures = new Map<string,number>(); this.truthNodes = new Set<string>(); this.hierarchy = false; for (const item of graph.modules) if (item.inheritance) this.hierarchy = true; this.parentTypes = new Map<number,string>(); this.parameterContexts = new Map<string,string>(); this.arrowSymbols = new Map<string,number[]>(); this.arrowTypes = new Map<string,string[]>();
    this.mutationCache = new Map<string,number>(); this.shapeDepth = 0; this.literalShapeKeys = []; this.literalShapeTypes = []; this.jsonText = ""; this.jsonAt = 0; this.conditionFrom = []; this.conditionTo = []; this.yieldTypes = []; this.sentTypes = [];
    this.indexed = false; this.memberGroups = new Map<string,number>(); this.memberStart = []; this.memberList = [];
    this.offsets = []; this.referenceStart = []; this.referenceList = []; this.pendingFields = []; this.transferMemo = new Map<string,boolean>(); this.resourceIndex = new ResourceFields();
  }
  index(): void {
    if (this.indexed) return; this.indexed = true;
    // Miembros: grupos por ámbito, en orden de sid.
    let groups: number[] = []; let counts: number[] = [];
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) {
      const scope: number = this.binding.symbols[sid].scope; let group: number = -1;
      if (scope >= 0) {
        const key: string = numberToString(this.binding.symbols[sid].module) + ":" + numberToString(this.binding.scopes[scope].node);
        const found: Optional<number> = this.memberGroups.get(key);
        if (found.isPresent()) group = found.value(); else { group = counts.length; this.memberGroups.set(key,group); counts.push(0); }
        counts[group] = counts[group] + 1;
      }
      groups.push(group);
      const kind: string = this.binding.symbols[sid].kind;
      if ((kind == "ClassField" || kind == "InterfaceField" || kind == "UnionVariant") && !(kind == "InterfaceField" && scope >= 0 && this.literalInterface(this.binding.symbols[sid].module,this.binding.scopes[scope].node))) this.pendingFields.push(sid);
    }
    this.memberStart.push(0); for (let g: number = 0; g < counts.length; g = g + 1) this.memberStart.push(this.memberStart[g] + counts[g]);
    let cursor: number[] = []; for (let g: number = 0; g < counts.length; g = g + 1) cursor.push(this.memberStart[g]);
    for (let sid: number = 0; sid < groups.length; sid = sid + 1) this.memberList.push(-1);
    for (let sid: number = 0; sid < groups.length; sid = sid + 1) if (groups[sid] >= 0) { this.memberList[cursor[groups[sid]]] = sid; cursor[groups[sid]] = cursor[groups[sid]] + 1; }
    // Referencias por nodo.
    let total: number = 0; for (const m of this.graph.modules) { this.offsets.push(total); total = total + m.cached.result.ast.nodes.length; }
    for (let v: number = 0; v <= total; v = v + 1) this.referenceStart.push(0);
    let vertices: number[] = [];
    for (const ref of this.binding.references) {
      let v: number = -1; if (ref.module >= 0 && ref.module < this.offsets.length && ref.node >= 0) { v = this.offsets[ref.module] + ref.node; if (v >= total) v = -1; }
      vertices.push(v); if (v >= 0) this.referenceStart[v + 1] = this.referenceStart[v + 1] + 1;
    }
    for (let v: number = 0; v < total; v = v + 1) this.referenceStart[v + 1] = this.referenceStart[v + 1] + this.referenceStart[v];
    let at: number[] = []; for (let v: number = 0; v < total; v = v + 1) at.push(this.referenceStart[v]);
    for (let r: number = 0; r < vertices.length; r = r + 1) this.referenceList.push(-1);
    for (let r: number = 0; r < vertices.length; r = r + 1) if (vertices[r] >= 0) { this.referenceList[at[vertices[r]]] = r; at[vertices[r]] = at[vertices[r]] + 1; }
  }
  // #503: "__LitN", la interfaz sintética de un literal de objeto. Sus campos tienen
  // el tipo de su valor ($valueof$): pedirlo tipa ese valor sin contexto y lo deja en
  // caché, así que solo se puede pedir si el literal ha adoptado la forma (annotation)
  // o cuando ya está todo comprobado.
  literalInterface(module: number, node: number): boolean {
    return module >= 0 && node >= 0 && this.kindOf(module,node) == NodeKind.InterfaceDeclaration && this.attributeOf(module,node,AttributeKind.Name).startsWith("__Lit");
  }
  adoptLiteral(sid: number): void {
    const owner: rc<BindingSymbol> = this.binding.symbols[sid]; if (!this.literalInterface(owner.module,owner.node)) return;
    for (const member of this.scopeMembers(owner.module,owner.node)) if (this.binding.symbols[member].kind == "InterfaceField" && this.result.symbolTypes[member] == "" && !this.pendingFields.includes(member)) this.pendingFields.push(member);
  }
  // Un literal pasado a un constRef<T> / readonly<T> se construye como T, y un array
  // donde se espera T[] | undefined, como T[] (#503).
  literalContext(module: number, id: number, expected: string): string {
    if (expected == "") return expected;
    const kind: NodeKind = this.kindOf(module,id); const array: boolean = kind == NodeKind.ArrayLiteralExpression;
    if (!array && kind != NodeKind.ObjectLiteralExpression && !this.numberLiteral(module,id)) return expected;
    let context: string = expected; while (memoryMode(context) == "constRef" || memoryMode(context) == "readonly") context = memoryInner(context);
    if (array && genericBase(context) == "Optional") {
      const inner: string = genericArguments(context)[0];
      if (inner.endsWith("[]") || fixedArraySize(inner) >= 0 || semanticTuple(inner)) context = inner;
    }
    return context;
  }
  // Donde se espera Ok | Err, { kind: "ok", … } es un Ok: la alternativa cuyos campos literales
  // coinciden y que tiene los campos escritos (estatic_ts#497).
  literalAlternative(module: number, id: number, expected: string): string {
    let tagged: string[] = []; let fitting: string[] = []; let interfaces: number = 0; let wrong: string = ""; let wrongNode: number = -1; let allowed: string[] = [];
    for (const alternative of splitTypes(expected,"|")) {
      const owner: number = this.nominalSymbol(alternative); if (owner < 0 || memoryMode(alternative) != "" || this.binding.symbols[owner].kind != "InterfaceDeclaration") continue;
      interfaces = interfaces + 1; let tags: boolean = true; let fits: boolean = true; let provided: string[] = []; let spread: boolean = false;
      for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Properties) {
        const property: rc<AstNode> = this.node(module,edge.node); if (property.kind == NodeKind.SpreadElement) { spread = true; continue; }
        const name: string = property.get(AttributeKind.Key); provided.push(name); const field: number = this.memberSymbol(alternative,name);
        if (field < 0) { if (this.memberSymbol(alternative,"#resto") < 0) fits = false; continue; }
        const key: string = this.caseKey(module,bindingChild(property,EdgeRole.Value),[]); if (key == "") continue;
        const own: string[] = this.discriminantKeys(alternative,name); if (own.length > 0) { if (wrong == "") { wrong = name; wrongNode = bindingChild(property,EdgeRole.Value); } if (wrong == name) for (const item of own) { const shown: string = this.shownKey(item); if (!allowed.includes(shown)) allowed.push(shown); } if (!own.includes(key)) tags = false; continue; }
        const written: string = key.slice(0,key.indexOf(":",0)); const declared: string = this.instantiateMember(alternative,this.symbolType(field,module,id)); let plain: boolean = true; let accepted: boolean = false;
        for (const part of splitTypes(genericBase(declared) == "Optional" ? genericArguments(declared)[0] : declared,"|")) { if (!primitiveType(part)) plain = false; else if (part == written || (written == "number" && numericType(part))) accepted = true; }
        if (plain && !accepted) fits = false;
      }
      if (!tags) continue; tagged.push(alternative);
      const declaration: rc<BindingSymbol> = this.binding.symbols[owner];
      if (!spread) for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) {
        const field: rc<AstNode> = this.node(declaration.module,edge.node);
        if (!provided.includes(field.get(AttributeKind.Name)) && field.get(AttributeKind.Optional) != "true" && field.get(AttributeKind.Optional) != "rest") fits = false;
      }
      if (fits) fitting.push(alternative);
    }
    if (fitting.length > 0) return fitting[0];
    // Ninguna encaja del todo: con la de la etiqueta el error dice qué campo falta o sobra.
    if (tagged.length > 0 && tagged.length < interfaces) return tagged[0];
    if (tagged.length == 0 && interfaces == splitTypes(expected,"|").length && !allowed.includes(this.shownKey(this.caseKey(module,wrongNode,[])))) this.report(module,wrongNode,"Ninguna alternativa de la unión tiene ese '" + wrong + "': puede ser " + allowed.join(" | "));
    return expected;
  }
  shownKey(key: string): string { const value: string = key.slice(key.indexOf(":",0) + 1,key.length); return key.startsWith("string:") ? '"' + value + '"' : value; }
  // Símbolos declarados en el ámbito del nodo (module, node), en orden de sid.
  scopeMembers(module: number, node: number): number[] {
    this.index(); const found: Optional<number> = this.memberGroups.get(numberToString(module) + ":" + numberToString(node)); let result: number[] = [];
    if (found.isPresent()) { const g: number = found.value(); for (let at: number = this.memberStart[g]; at < this.memberStart[g + 1]; at = at + 1) result.push(this.memberList[at]); }
    if (this.extraMembers.size > 0) { const added: Optional<number[]> = this.extraMembers.get(numberToString(module) + ":" + numberToString(node)); if (added.isPresent()) for (const sid of added.value()) result.push(sid); }
    return result;
  }
  // Índices (en binding.references) de las referencias del nodo, en orden.
  nodeReferences(module: number, node: number): number[] {
    this.index(); let result: number[] = []; if (module < 0 || module >= this.offsets.length || node < 0) return result;
    if (this.extraReferences.size > 0) { const added: Optional<number[]> = this.extraReferences.get(numberToString(module) + ":" + numberToString(node)); if (added.isPresent()) return added.value(); }
    if (this.patched && node >= (module + 1 < this.offsets.length ? this.offsets[module + 1] : this.referenceStart.length - 1) - this.offsets[module]) return result;
    const v: number = this.offsets[module] + node; if (v + 1 >= this.referenceStart.length) return result;
    for (let at: number = this.referenceStart[v]; at < this.referenceStart[v + 1]; at = at + 1) result.push(this.referenceList[at]);
    return result;
  }
  // Un nodo nuevo en el árbol, en el sitio y el ámbito de `like`. El resto del compilador ve el árbol cambiado (patched).
  addNode(module: number, kind: NodeKind, like: number, attributes: AstAttribute[], edges: AstEdge[]): number {
    this.index(); ownModule(this.graph,module); this.patched = true; const from: rc<AstNode> = this.node(module,like); let made: rc<AstNode> = new AstNode(kind,from.start,from.end);
    made.analysisStart = from.analysisStart; made.analysisEnd = from.analysisEnd; made.attributes = attributes; made.edges = edges; this.graph.modules[module].cached.result.ast.nodes.push(made);
    const id: number = this.graph.modules[module].cached.result.ast.nodes.length - 1; this.result.files[module].grow();
    this.binding.files[module].nodeScopes.push(this.binding.files[module].nodeScopes[like]); this.binding.files[module].declarations.push(-1); this.binding.files[module].parents.push(-1); this.binding.files[module].valueTargets.push(-1);
    for (const edge of edges) this.binding.files[module].parents[edge.node] = id; return id;
  }
  // El nodo `id` pasa a ser otra cosa.
  setNode(module: number, id: number, kind: NodeKind, attributes: AstAttribute[], edges: AstEdge[]): void {
    this.index(); ownNode(this.graph,module,id); this.patched = true; this.graph.modules[module].cached.result.ast.nodes[id].kind = kind; this.graph.modules[module].cached.result.ast.nodes[id].attributes = attributes; this.graph.modules[module].cached.result.ast.nodes[id].edges = edges;
    for (const edge of edges) this.binding.files[module].parents[edge.node] = id;
  }
  setAttribute(module: number, id: number, name: AttributeKind, value: string): void {
    const n: rc<AstNode> = this.node(module,id); let kept: AstAttribute[] = []; for (const a of n.attributes) kept.push(a.name == name ? new AstAttribute(name,value) : a); this.setNode(module,id,n.kind,kept,n.edges);
  }
  // Copia de una expresión sin efectos (pure), con lo que nombra cada identificador.
  copyTree(module: number, id: number): number {
    const n: rc<AstNode> = this.node(module,id); let edges: AstEdge[] = []; for (const edge of n.edges) edges.push(new AstEdge(edge.role,this.copyTree(module,edge.node)));
    let attributes: AstAttribute[] = []; for (const a of n.attributes) attributes.push(a);
    const made: number = this.addNode(module,n.kind,id,attributes,edges); this.binding.files[module].valueTargets[made] = this.binding.files[module].valueTargets[id]; let names: number[] = [];
    for (const r of this.nodeReferences(module,id)) { const old: rc<BoundReference> = this.binding.references[r]; this.binding.references.push(new BoundReference(module,made,old.scope,old.name,old.space,old.symbol,old.target,old.deferred)); names.push(this.binding.references.length - 1); }
    if (names.length > 0) this.extraReferences.set(numberToString(module) + ":" + numberToString(made),names); return made;
  }
  // ¿Se puede leer dos veces sin hacer nada más?
  pure(module: number, id: number): boolean {
    if (id < 0) return false; const n: rc<AstNode> = this.node(module,id);
    if (![NodeKind.IdentifierExpression,NodeKind.LiteralExpression,NodeKind.MemberExpression,NodeKind.IndexExpression,NodeKind.BinaryExpression,NodeKind.TemplateLiteralExpression,NodeKind.TemplatePart].includes(n.kind)) return false;
    for (const edge of n.edges) if (!this.pure(module,edge.node)) return false; return true;
  }
  // T += v o T++ cuando T no se modifica en su sitio (un get con su set, r[k] de un Record, x estrechado): T = T + v.
  // `present`: lo que se lee de T puede faltar, y entonces el programa termina, como al usar r[k] donde hace falta un valor.
  expand(module: number, id: number, present: boolean): boolean {
    const n: rc<AstNode> = this.node(module,id); const target: number = bindingChild(n,EdgeRole.Target); if (!this.pure(module,target)) return false;
    const update: boolean = n.kind == NodeKind.UpdateExpression; const written: string = n.get(AttributeKind.Operator); const op: string = written.slice(0,written.length - 1);
    const parent: number = this.binding.files[module].parents[id]; const used: boolean = update && n.get(AttributeKind.Prefix) != "true" && !(parent >= 0 && [NodeKind.ExpressionStatement,NodeKind.ForStatement].includes(this.kindOf(module,parent)));
    let value: number = bindingChild(n,EdgeRole.Value); if (update) value = this.one(module,id);
    let read: number = this.copyTree(module,target); if (present) read = this.addNode(module,NodeKind.UnaryExpression,id,[new AstAttribute(AttributeKind.Operator,"value!")],[new AstEdge(EdgeRole.Operand,read)]);
    const sum: number = this.addNode(module,NodeKind.BinaryExpression,id,[new AstAttribute(AttributeKind.Operator,op)],[new AstEdge(EdgeRole.Left,read),new AstEdge(EdgeRole.Right,value)]);
    if (!used) { this.setNode(module,id,NodeKind.AssignmentExpression,[],[new AstEdge(EdgeRole.Target,target),new AstEdge(EdgeRole.Value,sum)]); return true; }
    // n = r[k]++ vale lo que había: lo guardado menos 1.
    let stored: number = this.addNode(module,NodeKind.AssignmentExpression,id,[],[new AstEdge(EdgeRole.Target,target),new AstEdge(EdgeRole.Value,sum)]);
    if (present) stored = this.addNode(module,NodeKind.UnaryExpression,id,[new AstAttribute(AttributeKind.Operator,"value!"),new AstAttribute(AttributeKind.Form,"assigned")],[new AstEdge(EdgeRole.Operand,stored)]);
    this.setNode(module,id,NodeKind.BinaryExpression,[new AstAttribute(AttributeKind.Operator,op == "+" ? "-" : "+")],[new AstEdge(EdgeRole.Left,stored),new AstEdge(EdgeRole.Right,this.one(module,id))]); return true;
  }
  one(module: number, like: number): number { return this.addNode(module,NodeKind.LiteralExpression,like,[new AstAttribute(AttributeKind.LiteralType,"number"),new AstAttribute(AttributeKind.Raw,"1")],[]); }
  // Un objeto con [Symbol.iterator] se recorre por lo que da ese método: el hijo `id` de `owner` pasa a ser la llamada.
  iterated(module: number, owner: number, role: EdgeRole, id: number): number {
    if (!this.iterates || id < 0) return id; const object: string = memoryValue(this.expression(module,id,"")); if (this.nominalSymbol(object) < 0 || this.memberSymbol(object,"__iterator") < 0) return id;
    const n: rc<AstNode> = this.node(module,owner); const call: number = this.addNode(module,NodeKind.MemberCallExpression,id,[new AstAttribute(AttributeKind.Method,"__iterator"),new AstAttribute(AttributeKind.Optional,"false")],[new AstEdge(EdgeRole.Object,id)]);
    let edges: AstEdge[] = []; for (const edge of n.edges) edges.push(edge.role == role && edge.node == id ? new AstEdge(role,call) : edge); this.setNode(module,owner,n.kind,n.attributes,edges); return call;
  }
  // Un objeto donde JavaScript pide un número o un texto: su valueOf() o su toString(), si la clase los tiene.
  converted(module: number, owner: number, role: EdgeRole, id: number, text: boolean): void {
    if (id < 0 || [NodeKind.LiteralExpression,NodeKind.ArrowFunctionExpression].includes(this.kindOf(module,id))) return; const object: string = memoryValue(this.expression(module,id,"")); const sid: number = this.nominalSymbol(object);
    if (sid < 0 || !["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[sid].kind)) return; let method: string = "";
    for (const name of text ? ["toString","valueOf"] : ["valueOf","toString"]) { const member: number = method == "" ? this.memberSymbol(object,name) : -1; if (member >= 0 && functionClose(this.symbolType(member,module,id)) >= 0 && functionParams(this.symbolType(member,module,id)).length == 0) method = name; }
    if (method == "") return; const n: rc<AstNode> = this.node(module,owner);
    const call: number = this.addNode(module,NodeKind.MemberCallExpression,id,[new AstAttribute(AttributeKind.Method,method),new AstAttribute(AttributeKind.Optional,"false")],[new AstEdge(EdgeRole.Object,id)]);
    let edges: AstEdge[] = []; for (const edge of n.edges) edges.push(edge.role == role && edge.node == id ? new AstEdge(role,call) : edge); this.setNode(module,owner,n.kind,n.attributes,edges);
  }
  // `${x}` con x: string | number: String(x).
  writtenUnions(module: number, id: number): void {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Expressions) {
      const found: string = memoryValue(this.expression(module,edge.node,"")); if (literalType(found) || splitTypes(found,"|").length < 2 || functionClose(found) >= 0 || !this.convertible(found,false)) continue;
      const callee: number = this.lookup(this.binding.files[module].nodeScopes[id],"String",false); if (callee < 0 || this.binding.symbols[callee].module >= 0) return;
      const call: number = this.addNode(module,NodeKind.CallExpression,edge.node,[new AstAttribute(AttributeKind.Callee,"String")],[new AstEdge(EdgeRole.Args,edge.node)]); this.binding.files[module].valueTargets[call] = callee;
      const n: rc<AstNode> = this.node(module,id); let edges: AstEdge[] = []; for (const other of n.edges) edges.push(other.node == edge.node ? new AstEdge(EdgeRole.Expressions,call) : other); this.setNode(module,id,n.kind,n.attributes,edges);
    }
  }
  convertedParts(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const op: string = n.get(AttributeKind.Operator);
    if (n.kind == NodeKind.TemplateLiteralExpression) { for (const edge of n.edges) if (edge.role == EdgeRole.Expressions) this.converted(module,id,edge.role,edge.node,true); }
    else if (n.kind == NodeKind.UnaryExpression && ["+","-"].includes(op)) this.converted(module,id,EdgeRole.Operand,bindingChild(n,EdgeRole.Operand),false);
    else if (n.kind == NodeKind.CallExpression && ["String","Number"].includes(n.get(AttributeKind.Callee)) && n.edges.length == 1) this.converted(module,id,EdgeRole.Args,bindingChild(n,EdgeRole.Args),n.get(AttributeKind.Callee) == "String");
    else if (n.kind == NodeKind.NewExpression && n.get(AttributeKind.ClassName) == "Date" && n.edges.length == 1) this.converted(module,id,EdgeRole.Args,bindingChild(n,EdgeRole.Args),false);
    else if (n.kind == NodeKind.BinaryExpression && ["<",">","<=",">=","-","*","/","+"].includes(op)) {
      const left: number = bindingChild(n,EdgeRole.Left); const right: number = bindingChild(n,EdgeRole.Right);
      const first: string = memoryValue(this.expression(module,left,"")); if (this.nominalSymbol(first) >= 0 && this.operatorMethod(first,op)) return;
      const date: boolean = op == "+" && this.nominalSymbol(first) >= 0 && this.binding.symbols[this.nominalSymbol(first)].name == "Date"; this.converted(module,id,EdgeRole.Left,left,date);
      if (this.nominalSymbol(first) < 0 && !primitiveType(first)) return; const second: string = memoryValue(this.expression(module,right,first == "number" ? "" : "")); this.converted(module,id,EdgeRole.Right,right,op == "+" && this.nominalSymbol(second) >= 0 && this.binding.symbols[this.nominalSymbol(second)].name == "Date");
    }
  }
  // Object.values(Estado) de un enum de textos: la lista de sus miembros.
  enumList(module: number, id: number, method: string): void {
    const n: rc<AstNode> = this.node(module,id); const argument: number = bindingChild(n,EdgeRole.Args); const object: number = bindingChild(n,EdgeRole.Object);
    if (argument < 0 || this.kindOf(module,argument) != NodeKind.IdentifierExpression || this.kindOf(module,object) != NodeKind.IdentifierExpression || this.attributeOf(module,object,AttributeKind.Name) != "Object") return;
    const sid: number = this.origin(this.reference(module,argument)); if (sid < 0 || this.binding.symbols[sid].kind != "EnumDeclaration") return; const owner: rc<BindingSymbol> = this.binding.symbols[sid]; const declaration: rc<AstNode> = this.node(owner.module,owner.node);
    if (declaration.get(AttributeKind.Underlying) != "string") { this.report(module,id,"Object." + method + " de un enum numérico no está soportado: en JavaScript también da sus claves"); return; }
    let items: AstEdge[] = [];
    for (const edge of declaration.edges) if (edge.role == EdgeRole.Members) {
      const name: string = this.attributeOf(owner.module,edge.node,AttributeKind.Name); let item: number = -1;
      if (method != "values") item = this.addNode(module,NodeKind.LiteralExpression,argument,[new AstAttribute(AttributeKind.LiteralType,"string"),new AstAttribute(AttributeKind.Value,name)],[]);
      if (method != "keys") { const value: number = this.addNode(module,NodeKind.MemberExpression,argument,[new AstAttribute(AttributeKind.Optional,"false"),new AstAttribute(AttributeKind.Member,name)],[new AstEdge(EdgeRole.Object,this.copyTree(module,argument))]); item = item < 0 ? value : this.addNode(module,NodeKind.ArrayLiteralExpression,argument,[new AstAttribute(AttributeKind.Form,"pair")],[new AstEdge(EdgeRole.Elements,item),new AstEdge(EdgeRole.Elements,value)]); }
      items.push(new AstEdge(EdgeRole.Elements,item));
    }
    this.setNode(module,id,NodeKind.ArrayLiteralExpression,[],items);
  }
  // xs.filter((x): x is T => …) es una lista de T: xs.filter(…).map((x) => x as T).
  keptFilter(module: number, id: number, element: string): boolean {
    const n: rc<AstNode> = this.node(module,id); if (n.get(AttributeKind.Form) == "kept") return false; const callback: number = bindingChild(n,EdgeRole.Args); if (callback < 0 || this.kindOf(module,callback) != NodeKind.ArrowFunctionExpression) return false;
    const written: string = this.attributeOf(module,callback,AttributeKind.ReturnType); if (genericBase(written) != "$pred") return false; const target: string = genericArguments(written)[1]; const wanted: string = this.annotation(module,callback,target); if (wanted == element || wanted.startsWith("!")) return false;
    const inner: number = this.addNode(module,NodeKind.MemberCallExpression,id,[new AstAttribute(AttributeKind.Method,"filter"),new AstAttribute(AttributeKind.Optional,"false"),new AstAttribute(AttributeKind.Form,"kept")],n.edges);
    const parameter: number = this.addNode(module,NodeKind.Parameter,id,[new AstAttribute(AttributeKind.Name,"__kept"),new AstAttribute(AttributeKind.Type,"")],[]); const read: number = this.addNode(module,NodeKind.IdentifierExpression,id,[new AstAttribute(AttributeKind.Name,"__kept")],[]);
    const present: boolean = genericBase(element) == "Optional" && genericArguments(element)[0] == wanted;
    const body: number = present ? this.addNode(module,NodeKind.UnaryExpression,id,[new AstAttribute(AttributeKind.Operator,"value!")],[new AstEdge(EdgeRole.Operand,read)]) : this.addNode(module,NodeKind.AsExpression,id,[new AstAttribute(AttributeKind.TargetType,target)],[new AstEdge(EdgeRole.Expression,read)]);
    const arrow: number = this.addNode(module,NodeKind.ArrowFunctionExpression,id,[new AstAttribute(AttributeKind.IsAsync,"false")],[new AstEdge(EdgeRole.Params,parameter),new AstEdge(EdgeRole.Body,body)]);
    this.binding.scopes.push(new BindingScope(this.binding.files[module].nodeScopes[id],module,arrow,"arrow")); const scope: number = this.binding.scopes.length - 1; for (const made of [parameter,read,body,arrow]) this.binding.files[module].nodeScopes[made] = scope;
    const sid: number = this.addSymbol("__kept","Parameter",scope,module,parameter,element); this.parameterContexts.set(numberToString(module) + ":" + numberToString(parameter),element); this.binding.files[module].valueTargets[read] = sid;
    this.binding.references.push(new BoundReference(module,read,scope,"__kept","value",sid,sid,false)); this.extraReferences.set(numberToString(module) + ":" + numberToString(read),[this.binding.references.length - 1]);
    this.setNode(module,id,NodeKind.MemberCallExpression,[new AstAttribute(AttributeKind.Method,"map"),new AstAttribute(AttributeKind.Optional,"false")],[new AstEdge(EdgeRole.Object,inner),new AstEdge(EdgeRole.Args,arrow)]); return true;
  }
  // (x) => [clave, valor], donde se espera una lista de entradas: un par, no una lista.
  markPairs(module: number, id: number): void {
    if (id < 0) return; const n: rc<AstNode> = this.node(module,id); if (n.kind != NodeKind.MemberCallExpression || !["map","flatMap"].includes(n.get(AttributeKind.Method))) return;
    const callback: number = bindingChild(n,EdgeRole.Args); if (callback < 0 || this.kindOf(module,callback) != NodeKind.ArrowFunctionExpression || this.attributeOf(module,callback,AttributeKind.ReturnType) != "") return;
    const body: number = this.childOf(module,callback,EdgeRole.Body); let values: number[] = [body];
    if (this.kindOf(module,body) == NodeKind.BlockStatement) { values = []; for (const edge of this.node(module,body).edges) if (this.kindOf(module,edge.node) == NodeKind.ReturnStatement) values.push(this.childOf(module,edge.node,EdgeRole.Value)); }
    for (const value of values) if (value >= 0 && this.kindOf(module,value) == NodeKind.ArrayLiteralExpression && this.node(module,value).edges.length == 2 && this.attributeOf(module,value,AttributeKind.Form) == "") { const list: rc<AstNode> = this.node(module,value); this.setNode(module,value,list.kind,[new AstAttribute(AttributeKind.Form,"pair")],list.edges); }
  }
  // Object.fromEntries(x) es new Map(x) que se ve como un objeto; Object.assign({}, a, b), { ...a, ...b }; Object.freeze(x), x.
  objectHelper(module: number, id: number): void {
    // v?.m() con v que siempre está es v.m(), como en TypeScript.
    if (this.graph.modules[module].refObjects && this.attributeOf(module,id,AttributeKind.Optional) == "true" && this.attributeOf(module,id,AttributeKind.Form) != "index") { const base: string = memoryValue(this.expression(module,this.childOf(module,id,EdgeRole.Object),"")); if (base != "" && !base.startsWith("!") && !base.startsWith("@") && base != "undefined" && !base.includes("Optional<") && !(this.dynamics && dynamicType(base))) this.setAttribute(module,id,AttributeKind.Optional,"false"); }
    if (this.kindOf(module,id) == NodeKind.MemberExpression) return;
    const n: rc<AstNode> = this.node(module,id); const method: string = n.get(AttributeKind.Method);
    // const [a, ...resto] = x: x.slice(1) si x es una lista; si no, de la lista de sus valores.
    if (method == "slice" && n.get(AttributeKind.Form) == "rest") {
      const source: number = bindingChild(n,EdgeRole.Object); const from: string = memoryValue(this.expression(module,source,"")); if (from.startsWith("!") || from.endsWith("[]")) return;
      if (genericBase(from) == "Generator") { this.report(module,id,"El resto de un patrón sobre un generador no está soportado\nayuda: guarda antes la lista: const lista = [...generador]"); return; }
      if (this.iterableArray(from) != "" || (this.nominalSymbol(from) >= 0 && this.memberSymbol(from,"__iterator") >= 0)) this.wrapList(module,id,EdgeRole.Object,source); return;
    }
    if (["values","keys","entries"].includes(method)) { this.enumList(module,id,method); return; } if (!["fromEntries","assign","freeze"].includes(method)) return;
    const object: number = bindingChild(n,EdgeRole.Object); if (this.kindOf(module,object) != NodeKind.IdentifierExpression || this.attributeOf(module,object,AttributeKind.Name) != "Object") return; const sid: number = this.reference(module,object); if (sid >= 0 && this.binding.symbols[sid].module >= 0) return;
    let args: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node); if (args.length == 0) return;
    if (method == "fromEntries") {
      if (args.length != 1) return; this.markPairs(module,args[0]);
      if (this.kindOf(module,args[0]) != NodeKind.ArrayLiteralExpression) { const list: string = memoryValue(this.expression(module,args[0],"")); let key: string = genericBase(list) == "Map" ? genericArguments(list)[0] : ""; const pair: string = list.endsWith("[]") ? semanticElement(list) : ""; if (semanticTuple(pair)) key = splitTypes(pair.slice(1,pair.length - 1),",")[0]; if (key != "" && key != "string" && this.literalKeys(key).length == 0) { this.report(module,args[0],"Object.fromEntries necesita claves string, no '" + this.displayType(key) + "'\nayuda: convierte la clave con String(clave)"); return; } }
      this.setNode(module,id,NodeKind.NewExpression,[new AstAttribute(AttributeKind.ClassName,"Map"),new AstAttribute(AttributeKind.Form,"record")],[new AstEdge(EdgeRole.Args,args[0])]);
      if (this.kindOf(module,args[0]) != NodeKind.ArrayLiteralExpression && genericBase(memoryValue(this.expression(module,args[0],""))) == "Map") this.wrapList(module,id,EdgeRole.Args,args[0]); return;
    }
    if (method == "freeze") { if (args.length == 1) this.setNode(module,id,NodeKind.SatisfiesExpression,[new AstAttribute(AttributeKind.Form,"same")],[new AstEdge(EdgeRole.Operand,args[0])]); return; }
    if (this.kindOf(module,args[0]) != NodeKind.ObjectLiteralExpression) { this.report(module,id,"Object.assign solo está soportado sobre un objeto nuevo: Object.assign({}, a, b)\nayuda: asigna los campos uno a uno, o crea otro objeto con { ...a, ...b }"); return; }
    let parts: AstEdge[] = []; for (const edge of this.node(module,args[0]).edges) parts.push(edge);
    for (let at: number = 1; at < args.length; at = at + 1) { if (this.kindOf(module,args[at]) == NodeKind.ObjectLiteralExpression) { for (const edge of this.node(module,args[at]).edges) parts.push(edge); } else parts.push(new AstEdge(EdgeRole.Properties,this.addNode(module,NodeKind.SpreadElement,args[at],[],[new AstEdge(EdgeRole.Expression,args[at])]))); }
    this.setNode(module,id,NodeKind.ObjectLiteralExpression,[],parts);
  }
  // El hijo `id` de `owner`, que se recorre, pasa a ser la lista de sus valores: [...x].
  listed(module: number, owner: number, role: EdgeRole, id: number): void {
    const object: string = memoryValue(this.expression(module,id,"")); if (this.nominalSymbol(object) < 0 || this.memberSymbol(object,"__iterator") < 0) return; this.wrapList(module,owner,role,id);
  }
  wrapList(module: number, owner: number, role: EdgeRole, id: number): number {
    const spread: number = this.addNode(module,NodeKind.SpreadElement,id,[],[new AstEdge(EdgeRole.Expression,id)]); const list: number = this.addNode(module,NodeKind.ArrayLiteralExpression,id,[],[new AstEdge(EdgeRole.Elements,spread)]);
    const n: rc<AstNode> = this.node(module,owner); let edges: AstEdge[] = []; for (const edge of n.edges) edges.push(edge.role == role && edge.node == id ? new AstEdge(role,list) : edge); this.setNode(module,owner,n.kind,n.attributes,edges); return list;
  }
  // lista.length = n: acortar. Alargar dejaría huecos, que aquí no existen: el programa termina con un mensaje.
  shortened(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id); const target: number = bindingChild(n,EdgeRole.Target); if (this.kindOf(module,target) != NodeKind.MemberExpression || this.attributeOf(module,target,AttributeKind.Member) != "length") return false;
    const object: number = this.childOf(module,target,EdgeRole.Object); const list: string = this.expression(module,object,""); if (!memoryValue(list).endsWith("[]") || memoryMode(list) == "readonly") return false;
    this.setNode(module,id,NodeKind.MemberCallExpression,[new AstAttribute(AttributeKind.Method,"setLength"),new AstAttribute(AttributeKind.Optional,"false")],[new AstEdge(EdgeRole.Object,object),new AstEdge(EdgeRole.Args,bindingChild(n,EdgeRole.Value))]); return true;
  }
  // for await (const x of req): lo que da su [Symbol.asyncIterator].
  awaitedIterator(module: number, owner: number, id: number): number {
    const object: string = memoryValue(this.expression(module,id,"")); if (this.nominalSymbol(object) < 0 || this.memberSymbol(object,"__asyncIterator") < 0) return id; const n: rc<AstNode> = this.node(module,owner);
    const call: number = this.addNode(module,NodeKind.MemberCallExpression,id,[new AstAttribute(AttributeKind.Method,"__asyncIterator"),new AstAttribute(AttributeKind.Optional,"false")],[new AstEdge(EdgeRole.Object,id)]);
    let edges: AstEdge[] = []; for (const edge of n.edges) edges.push(edge.role == EdgeRole.Iterable ? new AstEdge(EdgeRole.Iterable,call) : edge); this.setNode(module,owner,n.kind,n.attributes,edges); return call;
  }
  absentItem(module: number, id: number, expected: string, element: string): boolean {
    const parent: number = this.binding.files[module].parents[id]; if (parent < 0) return false; const user: rc<AstNode> = this.node(module,parent);
    if ([NodeKind.AssignmentExpression,NodeKind.CompoundAssignmentExpression,NodeKind.UpdateExpression].includes(user.kind) && bindingChild(user,EdgeRole.Target) == id) return false;
    if (user.kind == NodeKind.BinaryExpression && user.get(AttributeKind.Operator) == "??" && user.get(AttributeKind.Form) != "assigned") return bindingChild(user,EdgeRole.Left) == id;
    if (genericBase(memoryValue(expected)) != "Optional" || !this.compatible(element,genericArguments(memoryValue(expected))[0])) return false;
    return user.kind == NodeKind.ReturnStatement || user.kind == NodeKind.ArrowFunctionExpression || (user.kind == NodeKind.VariableDeclaration && user.get(AttributeKind.DeclaredType) != "");
  }
  // Un campo `x!: T` se guarda como T | undefined, y leerlo antes de darle valor termina el programa: o.x es o.x!.
  definiteField(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const calls: boolean = n.kind == NodeKind.MemberCallExpression; if ((!calls && n.kind != NodeKind.MemberExpression) || n.get(AttributeKind.Optional) == "true") return; const name: string = n.get(calls ? AttributeKind.Method : AttributeKind.Member); if (!this.definite.has(name)) return;
    const parent: number = this.binding.files[module].parents[id];
    if (parent >= 0 && !calls) { const user: rc<AstNode> = this.node(module,parent); if (([NodeKind.AssignmentExpression,NodeKind.CompoundAssignmentExpression,NodeKind.UpdateExpression].includes(user.kind) && bindingChild(user,EdgeRole.Target) == id) || (user.kind == NodeKind.UnaryExpression && user.get(AttributeKind.Operator) == "value!")) return; }
    const object: number = bindingChild(n,EdgeRole.Object); const sid: number = this.memberSymbol(this.expression(module,object,""),name); if (sid < 0 || this.binding.symbols[sid].node < 0 || this.attributeOf(this.binding.symbols[sid].module,this.binding.symbols[sid].node,AttributeKind.Form) != "definite") return;
    const read: number = this.addNode(module,NodeKind.MemberExpression,id,[new AstAttribute(AttributeKind.Optional,"false"),new AstAttribute(AttributeKind.Member,name)],[new AstEdge(EdgeRole.Object,object)]);
    if (!calls) { this.setNode(module,id,NodeKind.UnaryExpression,[new AstAttribute(AttributeKind.Operator,"value!")],[new AstEdge(EdgeRole.Operand,read)]); return; }
    const present: number = this.addNode(module,NodeKind.UnaryExpression,id,[new AstAttribute(AttributeKind.Operator,"value!")],[new AstEdge(EdgeRole.Operand,read)]); let edges: AstEdge[] = [new AstEdge(EdgeRole.Expression,present)]; for (const edge of n.edges) if (edge.role == EdgeRole.Args) edges.push(edge);
    this.setNode(module,id,NodeKind.CallExpression,[],edges);
  }
  // Los sitios que recorren un valor: ...x, yield* x, new Set(x), new Map(x) y Array.from(x).
  iteratedParts(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id);
    if ([NodeKind.ArrayLiteralExpression,NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression].includes(n.kind)) for (const edge of n.edges) if (this.kindOf(module,edge.node) == NodeKind.SpreadElement) this.iterated(module,edge.node,EdgeRole.Expression,this.childOf(module,edge.node,EdgeRole.Expression));
    if (n.kind == NodeKind.UnaryExpression && n.get(AttributeKind.Operator) == "yield*") this.iterated(module,id,EdgeRole.Operand,bindingChild(n,EdgeRole.Operand));
    if (n.kind == NodeKind.NewExpression && ["Set","Map"].includes(genericBase(n.get(AttributeKind.ClassName)) == "" ? n.get(AttributeKind.ClassName) : genericBase(n.get(AttributeKind.ClassName)))) { const source: number = bindingChild(n,EdgeRole.Args); if (source >= 0 && ![NodeKind.ArrayLiteralExpression,NodeKind.SpreadElement].includes(this.kindOf(module,source))) this.listed(module,id,EdgeRole.Args,source); }
    if (n.kind == NodeKind.MemberCallExpression && n.get(AttributeKind.Method) == "from" && this.attributeOf(module,bindingChild(n,EdgeRole.Object),AttributeKind.Name) == "Array") { const source: number = bindingChild(n,EdgeRole.Args); if (source >= 0 && ![NodeKind.ArrayLiteralExpression,NodeKind.ObjectLiteralExpression].includes(this.kindOf(module,source))) this.iterated(module,id,EdgeRole.Args,source); }
  }
  // Una interfaz con esos campos, como la que el parser hace para un literal ({ a, ...resto }, { ...a, b: 1 }).
  openShape(module: number, like: number, names: string[], types: string[], optionals: boolean[]): string {
    const root: number = this.graph.modules[module].cached.result.ast.root; const label: string = "__Lit" + numberToString(this.graph.modules[module].cached.result.ast.nodes.length + names.length); let edges: AstEdge[] = []; let fields: number[] = [];
    for (let at: number = 0; at < names.length; at = at + 1) { const field: number = this.addNode(module,NodeKind.InterfaceField,like,[new AstAttribute(AttributeKind.Name,names[at]),new AstAttribute(AttributeKind.Type,""),new AstAttribute(AttributeKind.Optional,optionals[at] ? "true" : "false")],[]); fields.push(field); edges.push(new AstEdge(EdgeRole.Fields,field)); }
    const shape: number = this.addNode(module,NodeKind.InterfaceDeclaration,like,[new AstAttribute(AttributeKind.Name,label)],edges); const top: number = this.binding.files[module].scope;
    this.binding.scopes.push(new BindingScope(top,module,shape,"InterfaceDeclaration")); const scope: number = this.binding.scopes.length - 1; this.binding.files[module].nodeScopes[shape] = scope;
    const owner: number = this.addSymbol(label,"InterfaceDeclaration",top,module,shape,""); let members: number[] = [];
    for (let at: number = 0; at < names.length; at = at + 1) { this.binding.files[module].nodeScopes[fields[at]] = scope; members.push(this.addSymbol(names[at],"InterfaceField",scope,module,fields[at],types[at])); }
    this.extraMembers.set(numberToString(module) + ":" + numberToString(shape),members); const program: rc<AstNode> = this.node(module,root); let statements: AstEdge[] = []; for (const edge of program.edges) statements.push(edge);
    statements.push(new AstEdge(EdgeRole.Statements,shape)); this.setNode(module,root,program.kind,program.attributes,statements); return this.literalShape(this.nominal(owner));
  }
  addSymbol(name: string, kind: string, scope: number, module: number, node: number, valueType: string): number {
    this.binding.symbols.push(new BindingSymbol(name,kind,scope,module,node,kind != "InterfaceDeclaration",kind == "InterfaceDeclaration")); const sid: number = this.binding.symbols.length - 1; this.binding.scopes[scope].symbols.push(sid);
    this.binding.files[module].declarations[node] = sid; this.result.symbolTypes.push(valueType); this.symbolStates.push(valueType == "" ? 0 : 2); return sid;
  }
  // const { a, ...resto } = f(): resto es { b: f().b, … } con los campos que no nombra el patrón.
  restLiteral(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id); const operand: number = bindingChild(n,EdgeRole.Operand); const source: string = memoryValue(this.expression(module,operand,"")); const taken: string[] = n.get(AttributeKind.Raw).split(",");
    if (source.startsWith("!")) return "!error"; const owner: number = this.nominalSymbol(source);
    if (owner < 0 || !["InterfaceDeclaration","ClassDeclaration"].includes(this.binding.symbols[owner].kind) || source.indexOf("@",0) >= 0) { this.report(module,id,"El resto de un patrón de objeto necesita un objeto con campos conocidos, no '" + this.displayType(source) + "'\nayuda: anota el patrón: const { a, ...resto }: T = …"); return "!error"; }
    let names: string[] = []; let types: string[] = []; let optionals: boolean[] = []; let edges: AstEdge[] = []; this.shapeFields(module,id,source,names,types,optionals);
    let keptNames: string[] = []; let keptTypes: string[] = []; let keptOptionals: boolean[] = [];
    for (let at: number = 0; at < names.length; at = at + 1) if (!taken.includes(names[at])) {
      const read: number = this.addNode(module,NodeKind.MemberExpression,id,[new AstAttribute(AttributeKind.Optional,"false"),new AstAttribute(AttributeKind.Member,names[at])],[new AstEdge(EdgeRole.Object,this.copyTree(module,operand))]);
      edges.push(new AstEdge(EdgeRole.Properties,this.addNode(module,NodeKind.ObjectProperty,id,[new AstAttribute(AttributeKind.Key,names[at])],[new AstEdge(EdgeRole.Value,read)]))); keptNames.push(names[at]); keptTypes.push(types[at]); keptOptionals.push(optionals[at]);
    }
    const shape: string = this.openShape(module,id,keptNames,keptTypes,keptOptionals); this.setNode(module,id,NodeKind.ObjectLiteralExpression,[],edges); return this.expressionInner(module,id,shape);
  }
  // Los campos de un objeto, con su tipo, en orden. Los privados con # no cuentan.
  shapeFields(module: number, id: number, source: string, names: ref<string[]>, types: ref<string[]>, optionals: ref<boolean[]>): void {
    const s: rc<BindingSymbol> = this.binding.symbols[this.nominalSymbol(source)];
    for (const member of this.scopeMembers(s.module,s.node)) {
      const field: rc<BindingSymbol> = this.binding.symbols[member]; if (!["InterfaceField","ClassField"].includes(field.kind) || field.name.startsWith("__priv_") || field.name == "#resto" || names.includes(field.name) || (field.node >= 0 && this.attributeOf(field.module,field.node,AttributeKind.IsStatic) == "true")) continue;
      names.push(field.name); types.push(this.instantiateMember(source,this.symbolType(member,module,id))); optionals.push(this.spreadOptional(member));
    }
  }
  // { ...a, b: 1 } sin contexto y con campos que no están en ningún origen: su forma, con todos.
  spreadShape(module: number, id: number): string {
    let names: string[] = []; let types: string[] = []; let optionals: boolean[] = [];
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Properties) {
      let own: string[] = []; let ownTypes: string[] = []; let ownOptionals: boolean[] = [];
      if (this.kindOf(module,edge.node) == NodeKind.SpreadElement) {
        const source: string = memoryValue(this.expression(module,this.childOf(module,edge.node,EdgeRole.Expression),"")); if (this.nominalSymbol(source) < 0) return "";
        this.shapeFields(module,id,source,own,ownTypes,ownOptionals);
      } else {
        const value: number = this.childOf(module,edge.node,EdgeRole.Value); let found: string = this.expression(module,value,""); if (borrowedType(found)) found = memoryInner(found); if (literalType(found)) found = literalKind(found);
        own.push(this.attributeOf(module,edge.node,AttributeKind.Key)); ownTypes.push(found); ownOptionals.push(false);
      }
      for (let at: number = 0; at < own.length; at = at + 1) {
        if (ownTypes[at] == "" || ownTypes[at].startsWith("!") || ownTypes[at] == "void" || ownTypes[at] == "undefined" || ownTypes[at].indexOf("@",0) >= 0) return "";
        const known: number = names.indexOf(own[at]); if (known < 0) { names.push(own[at]); types.push(ownTypes[at]); optionals.push(ownOptionals[at]); continue; }
        // Un campo opcional que falta deja el que ya había.
        if (!ownOptionals[at]) { types[known] = ownTypes[at]; optionals[known] = false; continue; }
        const inner: string = genericBase(ownTypes[at]) == "Optional" ? genericArguments(ownTypes[at])[0] : ownTypes[at]; const before: string = genericBase(types[known]) == "Optional" ? genericArguments(types[known])[0] : types[known]; if (inner != before) return "";
      }
    }
    return names.length == 0 ? "" : this.openShape(module,id,names,types,optionals);
  }
  // { [Estado.Listo]: 1 }: una clave constante es un campo normal. false si alguna solo se sabe al ejecutar.
  resolveKeys(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id); let fixed: boolean = true;
    for (const edge of n.edges) if (edge.role == EdgeRole.Properties) {
      const index: number = this.childOf(module,edge.node,EdgeRole.Index); if (index < 0) continue; this.expression(module,index,""); const key: string = this.caseKey(module,index,[]);
      if (!key.startsWith("string:") && !key.startsWith("number:")) { fixed = false; continue; }
      const name: string = key.slice(7,key.length); const mark: string = this.attributeOf(module,edge.node,AttributeKind.Key);
      const property: rc<AstNode> = this.node(module,edge.node); this.setNode(module,edge.node,property.kind,[new AstAttribute(AttributeKind.Key,name)],[new AstEdge(EdgeRole.Value,bindingChild(property,EdgeRole.Value))]);
      const shape: number = n.get(AttributeKind.DeclaredType) == "" ? -1 : this.lookup(this.binding.files[module].scope,genericBase(n.get(AttributeKind.DeclaredType)) == "" ? n.get(AttributeKind.DeclaredType) : genericBase(n.get(AttributeKind.DeclaredType)),true);
      if (shape >= 0) for (const member of this.scopeMembers(module,this.binding.symbols[shape].node)) if (this.binding.symbols[member].name == mark) { this.binding.symbols[member].name = name; this.setAttribute(module,this.binding.symbols[member].node,AttributeKind.Name,name); }
    }
    return fixed;
  }
  // Los textos que puede valer una expresión constante: "a", c ? "a" : "b" y una const con uno de ellos. [] si no se sabe.
  constantKeys(module: number, id: number, depth: number): string[] {
    if (id < 0 || depth > 8) return []; const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.LiteralExpression) return n.get(AttributeKind.LiteralType) == "string" ? [literalTypeText("string",n.get(AttributeKind.Value))] : [];
    if (n.kind == NodeKind.TernaryExpression) { const yes: string[] = this.constantKeys(module,bindingChild(n,EdgeRole.ThenBranch),depth + 1); const no: string[] = this.constantKeys(module,bindingChild(n,EdgeRole.ElseBranch),depth + 1); return yes.length == 0 || no.length == 0 ? [] : yes.concat(no); }
    if (n.kind != NodeKind.IdentifierExpression) return []; const sid: number = this.origin(this.reference(module,id)); if (sid < 0) return []; const s: rc<BindingSymbol> = this.binding.symbols[sid];
    if (s.module < 0 || s.node < 0 || s.kind != "VariableDeclaration" || this.attributeOf(s.module,s.node,AttributeKind.Mutable) == "true" || this.attributeOf(s.module,s.node,AttributeKind.DeclaredType) != "") return [];
    return this.constantKeys(s.module,this.childOf(s.module,s.node,EdgeRole.Initializer),depth + 1);
  }
  childKey(module: number, id: number): boolean { for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Properties && this.childOf(module,edge.node,EdgeRole.Index) >= 0) return true; return false; }
  // El campo que elige una clave de tipo "a" | "b", keyof T o un enum: o[k]. "" si esa clave no nombra campos de o.
  keyedField(module: number, id: number, object: string, key: string): string {
    if (key == "string") { const words: string[] = this.constantKeys(module,bindingChild(this.node(module,id),EdgeRole.Index),0); if (words.length > 0) key = joinTypes(words,"|"); }
    if (key.startsWith("@") || genericBase(key) == "keyof") {
      // this.handlers[k] con handlers: { [K in keyof E]?: F<E[K]> } y k: K genérico: F<E[K]>, el valor del mapped type con esa clave.
      const mapped: rc<BindingSymbol> = this.binding.symbols[this.nominalSymbol(object)]; const spec: string = this.attributeOf(mapped.module,mapped.node,AttributeKind.Underlying); const token: number = parameterToken(key,this.binding.symbols.length);
      if (spec.startsWith("Mapped#") && token >= 0 && mapped.module == module) { const parts: string[] = spec.slice(7,spec.length - 1).split("~"); let value: string = parts.slice(2).join("~"); value = value.replaceAll("$key$",this.binding.symbols[token].name); const made: string = this.annotation(module,id,value); return parts[1].charAt(1) == "1" && !made.startsWith("!") ? this.optionalOf(made) : made; }
      return this.indexedType(module,id,object,key);
    }
    const owner: number = this.nominalSymbol(object); if (owner < 0 || !["InterfaceDeclaration","ClassDeclaration"].includes(this.binding.symbols[owner].kind)) return ""; const keys: string[] = this.literalKeys(key); if (keys.length == 0) return ""; let result: string = "";
    for (const word of keys) {
      const name: string = word.slice(word.indexOf(":",0) + 1,word.length); const member: number = word.startsWith("string:") || word.startsWith("number:") ? this.memberSymbol(object,name) : -1;
      if (member < 0 || !["InterfaceField","ClassField"].includes(this.binding.symbols[member].kind)) { this.report(module,id,"'" + this.displayType(object) + "' no tiene el campo '" + name + "', que es una de las claves posibles"); return "!error"; }
      const found: string = this.instantiateMember(object,this.symbolType(member,module,id));
      if (result != "" && result != found) { this.report(module,id,"o[clave] necesita que todos los campos que puede elegir tengan el mismo tipo: hay '" + this.displayType(result) + "' y '" + this.displayType(found) + "'\nayuda: usa un switch sobre la clave"); return "!error"; }
      result = found;
    }
    return result;
  }
  // JSON.parse<T>("...") de estatic:json con texto constante: el texto se
  // comprueba contra T al compilar y no encajar es un error de compilación.
  jsonConstant(module: number, id: number, owner: number): void {
    const n: rc<AstNode> = this.node(module,id);
    const name: string = n.kind == NodeKind.MemberCallExpression ? n.get(AttributeKind.Method) : n.get(AttributeKind.Callee);
    if (name != "parse" || owner < 0 || owner >= this.graph.modules.length) return;
    if (!this.graph.modules[owner].file.endsWith("runtime/lib/json.ts")) return;
    let typeText: string = ""; for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument && typeText == "") typeText = attr.value;
    let args: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (typeText == "" || args.length != 1) return;
    const argument: rc<AstNode> = this.node(module,args[0]);
    if (argument.kind != NodeKind.LiteralExpression || argument.get(AttributeKind.LiteralType) != "string") return;
    const wanted: string = this.annotation(module,id,typeText);
    this.jsonText = argument.get(AttributeKind.Value); this.jsonAt = 0;
    let error: string = this.jsonMatch(wanted,"$");
    this.jsonSpace(); if (error == "" && this.jsonAt != this.jsonText.length) error = "texto de más en la posición " + numberToString(this.jsonAt);
    if (error != "") this.report(module,args[0],"E3010: El texto JSON no encaja con '" + this.displayType(wanted) + "': " + error);
    // Encaja: el valor se construye al compilar (lower).
    else this.result.files[module].constantStates[id] = "json";
  }
  jsonSpace(): void { while (this.jsonAt < this.jsonText.length && " \t\n\r".includes(this.jsonText.charAt(this.jsonAt), 0)) this.jsonAt = this.jsonAt + 1; }
  jsonKind(): string {
    this.jsonSpace(); if (this.jsonAt >= this.jsonText.length) return "";
    const c: string = this.jsonText.charAt(this.jsonAt);
    if (c == "{") return "object"; if (c == "[") return "array"; if (c == "\"") return "string";
    if (c == "t" || c == "f") return "boolean"; if (c == "n") return "null";
    if (c == "-" || "0123456789".includes(c, 0)) return "number";
    return "";
  }
  // Lee un string JSON (sin las comillas, con los escapes simples resueltos).
  jsonString(): string {
    let value: string = ""; this.jsonAt = this.jsonAt + 1;
    while (this.jsonAt < this.jsonText.length && this.jsonText.charAt(this.jsonAt) != "\"") {
      if (this.jsonText.charAt(this.jsonAt) == "\\") { this.jsonAt = this.jsonAt + 1; const e: string = this.jsonText.charAt(this.jsonAt); value = value + (e == "n" ? "\n" : e == "t" ? "\t" : e); }
      else value = value + this.jsonText.charAt(this.jsonAt);
      this.jsonAt = this.jsonAt + 1;
    }
    this.jsonAt = this.jsonAt + 1; return value;
  }
  // Salta un valor JSON; "" si es válido.
  jsonSkip(where: string): string {
    const kind: string = this.jsonKind();
    if (kind == "") return "JSON no válido en " + where;
    if (kind == "string") { this.jsonString(); return ""; }
    if (kind == "number") { this.jsonAt = this.jsonAt + 1; while (this.jsonAt < this.jsonText.length && "0123456789.eE+-".includes(this.jsonText.charAt(this.jsonAt), 0)) this.jsonAt = this.jsonAt + 1; return ""; }
    if (kind == "boolean" || kind == "null") {
      const word: string = this.jsonText.charAt(this.jsonAt) == "t" ? "true" : this.jsonText.charAt(this.jsonAt) == "f" ? "false" : "null";
      if (this.jsonText.slice(this.jsonAt, this.jsonAt + word.length) != word) return "JSON no válido en " + where;
      this.jsonAt = this.jsonAt + word.length; return "";
    }
    const close: string = kind == "object" ? "}" : "]"; this.jsonAt = this.jsonAt + 1; let first: boolean = true;
    while (true) {
      this.jsonSpace();
      if (first && this.jsonText.charAt(this.jsonAt) == close) { this.jsonAt = this.jsonAt + 1; return ""; }
      first = false;
      if (kind == "object") { if (this.jsonKind() != "string") return "JSON no válido en " + where; this.jsonString(); this.jsonSpace(); if (this.jsonText.charAt(this.jsonAt) != ":") return "JSON no válido en " + where; this.jsonAt = this.jsonAt + 1; }
      const inner: string = this.jsonSkip(where); if (inner != "") return inner;
      this.jsonSpace();
      if (this.jsonText.charAt(this.jsonAt) == ",") { this.jsonAt = this.jsonAt + 1; continue; }
      if (this.jsonText.charAt(this.jsonAt) == close) { this.jsonAt = this.jsonAt + 1; return ""; }
      return "JSON no válido en " + where;
    }
    return "";
  }
  // Comprueba el valor JSON que empieza en jsonAt contra el tipo; "" si encaja.
  jsonMatch(wanted: string, where: string): string {
    const jtype: string = memoryValue(wanted); const kind: string = this.jsonKind();
    if (kind == "") return "JSON no válido en " + where;
    if (jtype == "JsonValue") return this.jsonSkip(where);
    if (genericBase(jtype) == "Optional") { if (kind == "null") return this.jsonSkip(where); return this.jsonMatch(genericArguments(jtype)[0],where); }
    const alternatives: string[] = splitTypes(jtype,"|");
    if (alternatives.length > 1) {
      const start: number = this.jsonAt; let first: string = "";
      for (const alternative of alternatives) { this.jsonAt = start; const error: string = this.jsonMatch(ungroupElement(alternative),where); if (error == "") return ""; if (first == "") first = error; }
      return first;
    }
    if (numericType(jtype) || jtype == "string" || jtype == "boolean") {
      const expectedKind: string = numericType(jtype) ? "number" : jtype;
      if (kind != expectedKind) return "se esperaba " + expectedKind + " en " + where + " y hay " + kind;
      return this.jsonSkip(where);
    }
    if ((jtype.endsWith("[]") && functionClose(jtype) < 0) || semanticTuple(jtype)) {
      if (kind != "array") return "se esperaba array en " + where + " y hay " + kind;
      const tuple: boolean = semanticTuple(jtype); const items: string[] = tuple ? splitTypes(jtype.slice(1,jtype.length-1),",") : [];
      this.jsonAt = this.jsonAt + 1; let index: number = 0;
      this.jsonSpace();
      if (this.jsonText.charAt(this.jsonAt) == "]") { this.jsonAt = this.jsonAt + 1; return tuple && items.length != 0 ? "se esperaban " + numberToString(items.length) + " elementos en " + where + " y hay 0" : ""; }
      while (true) {
        if (tuple && index >= items.length) return "se esperaban " + numberToString(items.length) + " elementos en " + where;
        const error: string = this.jsonMatch(tuple ? items[index] : semanticElement(jtype), where + "[" + numberToString(index) + "]"); if (error != "") return error;
        index = index + 1; this.jsonSpace();
        if (this.jsonText.charAt(this.jsonAt) == ",") { this.jsonAt = this.jsonAt + 1; continue; }
        if (this.jsonText.charAt(this.jsonAt) == "]") { this.jsonAt = this.jsonAt + 1; break; }
        return "JSON no válido en " + where;
      }
      if (tuple && index != items.length) return "se esperaban " + numberToString(items.length) + " elementos en " + where + " y hay " + numberToString(index);
      return "";
    }
    let fieldNames: string[] = []; let fieldTypes: string[] = []; let valueType: string = "";
    if (genericBase(jtype) == "Map" && genericArguments(jtype)[0] == "string") valueType = genericArguments(jtype)[1];
    else {
      const sid: number = this.nominalSymbol(jtype);
      if (sid < 0 || !["InterfaceDeclaration","ClassDeclaration"].includes(this.binding.symbols[sid].kind)) return "el tipo '" + this.displayType(jtype) + "' no se puede leer de JSON (" + where + ")";
      const owner = this.binding.symbols[sid];
      for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Fields && this.attributeOf(owner.module,edge.node,AttributeKind.IsStatic) != "true") {
        const field: number = this.binding.files[owner.module].declarations[edge.node];
        fieldNames.push(this.attributeOf(owner.module,edge.node,AttributeKind.Name)); fieldTypes.push(this.instantiateMember(jtype,this.symbolType(field,owner.module,edge.node)));
      }
    }
    if (kind != "object") return "se esperaba object en " + where + " y hay " + kind;
    let seen: string[] = []; this.jsonAt = this.jsonAt + 1; this.jsonSpace();
    if (this.jsonText.charAt(this.jsonAt) == "}") this.jsonAt = this.jsonAt + 1;
    else while (true) {
      this.jsonSpace(); if (this.jsonKind() != "string") return "JSON no válido en " + where;
      const key: string = this.jsonString(); this.jsonSpace();
      if (this.jsonText.charAt(this.jsonAt) != ":") return "JSON no válido en " + where; this.jsonAt = this.jsonAt + 1;
      let at: number = -1; for (let k: number = 0; k < fieldNames.length; k = k + 1) if (fieldNames[k] == key) at = k;
      const error: string = valueType != "" ? this.jsonMatch(valueType, where + "." + key) : at >= 0 ? this.jsonMatch(fieldTypes[at], where + "." + key) : this.jsonSkip(where + "." + key);
      if (error != "") return error; seen.push(key); this.jsonSpace();
      if (this.jsonText.charAt(this.jsonAt) == ",") { this.jsonAt = this.jsonAt + 1; continue; }
      if (this.jsonText.charAt(this.jsonAt) == "}") { this.jsonAt = this.jsonAt + 1; break; }
      return "JSON no válido en " + where;
    }
    for (let k: number = 0; k < fieldNames.length; k = k + 1) if (!seen.includes(fieldNames[k]) && genericBase(fieldTypes[k]) != "Optional") return "falta el campo '" + fieldNames[k] + "' en " + where;
    return "";
  }
  literalShape(typeText: string): string {
    const sid: number = this.nominalSymbol(typeText); if (sid < 0) return typeText;
    const owner = this.binding.symbols[sid]; let entries: string[] = [];
    for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Fields) {
      const field: number = this.binding.files[owner.module].declarations[edge.node];
      entries.push(this.attributeOf(owner.module,edge.node,AttributeKind.Name) + ":" + this.instantiateMember(typeText,this.symbolType(field,owner.module,edge.node)));
    }
    // La forma no depende del orden de los campos.
    for (let at: number = 1; at < entries.length; at = at + 1) for (let back: number = at; back > 0 && entries[back - 1].localeCompare(entries[back]) > 0; back = back - 1) { const swap: string = entries[back]; entries[back] = entries[back - 1]; entries[back - 1] = swap; }
    const key: string = entries.join(";");
    for (let at: number = 0; at < this.literalShapeKeys.length; at = at + 1) if (this.literalShapeKeys[at] == key) return this.literalShapeTypes[at];
    this.literalShapeKeys.push(key); this.literalShapeTypes.push(typeText); return typeText;
  }
  node(module: number, id: number): rc<AstNode> { return this.graph.modules[module].cached.result.ast.nodes[id]; }
  // Lecturas de un nodo sin copiarlo: node() devuelve una copia del AstNode
  // (atributos, aristas y tokens) en cada llamada.
  kindOf(module: number, id: number): NodeKind { return this.graph.modules[module].cached.result.ast.nodes[id].kind; }
  attributeOf(module: number, id: number, name: AttributeKind): string { return this.graph.modules[module].cached.result.ast.nodes[id].get(name); }
  childOf(module: number, id: number, role: EdgeRole): number { for (const edge of this.graph.modules[module].cached.result.ast.nodes[id].edges) if (edge.role == role) return edge.node; return -1; }
  report(module: number, id: number, message: string): void {
    // Suppress cascades with the exact same owner/message, not independent errors.
    const token = this.node(module, id).start;
    const candidate = diagnosticAt("checker",message,this.graph.modules[module].file,this.node(module,id));
    for (const d of this.result.diagnostics) if (d.file == this.graph.modules[module].file && d.token.offset == token.offset && d.code == candidate.code && d.message == candidate.message && d.generatedId == this.node(module,id).generatedId && d.generatedToken.offset == this.node(module,id).generatedStart.offset) return;
    this.result.diagnostics.push(candidate);
  }
  unsupported(module: number, id: number, feature: string): string { this.report(module, id, "Comprobación nativa pendiente: " + feature); return "!error"; }
  // Entre sobrecargas, on("message", …) no encaja en la que pide "exit" (#445).
  otherLiteral(module: number, id: number, target: string): boolean {
    let inner: string = memoryValue(target); if (genericBase(inner) == "Optional") inner = genericArguments(inner)[0];
    if (!inner.startsWith(literalTypePrefix())) return false;
    const kind: string = this.nodeLiteralKind(module,id); if (kind == "") return false;
    const value: string = this.nodeLiteralValue(module,id);
    for (const member of splitTypes(inner,"|")) if (!literalType(member) || (literalKind(member) == kind && literalValue(member) == value)) return false;
    return true;
  }
  presentComparison(module: number, optional: string, otherId: number, value: string): boolean { return genericBase(optional) == "Optional" && genericBase(value) != "Optional" && value != "undefined" && (primitiveType(genericArguments(optional)[0]) || literalType(genericArguments(optional)[0])) && (this.compatible(value,optional) || this.literalKindMatchesNode(module,otherId,value,optional)); }
  // El tipo que da una sobrecarga a un { … } como argumento, si solo encaja en el de una: en él
  // un Record o un campo opcional se construyen como si la función no tuviera sobrecargas.
  overloadLiteral(sid: number, receiver: string, module: number, id: number, position: number, call: constRef<AstNode>): string {
    let count: number = 0; for (const edge of call.edges) if (edge.role == EdgeRole.Args) count = count + 1;
    const owner: number = this.binding.symbols[sid].module; const declarations: number[] = this.binding.symbols[sid].declarations; let found: string = "";
    for (const declaration of declarations) {
      const parameters: string[] = functionParams(this.instantiateMember(receiver,this.signature(owner,declaration))); if (position < 0 || position >= parameters.length || count > parameters.length || parameters[position].indexOf("@",0) >= 0) continue;
      let target: string = parameters[position]; if (genericBase(target) == "Optional") target = genericArguments(target)[0]; if (memoryMode(target) != "" || !this.literalFits(module,id,target) || found == target) continue;
      if (found != "") return ""; found = target;
    }
    return found;
  }
  literalFits(module: number, id: number, target: string): boolean {
    const n: rc<AstNode> = this.node(module,id); const record: boolean = genericBase(target) == "Map"; const owner: number = record ? -1 : this.nominalSymbol(target); let keys: string[] = [];
    if (!record && (owner < 0 || this.binding.symbols[owner].kind != "InterfaceDeclaration")) return false;
    for (const edge of n.edges) if (edge.role == EdgeRole.Properties) { const key: string = this.attributeOf(module,edge.node,AttributeKind.Key); if (this.kindOf(module,edge.node) != NodeKind.ObjectProperty || key == "") return false; keys.push(key); }
    if (record) return true; if (this.unknownField(module,id,target)) return false; const declared: rc<BindingSymbol> = this.binding.symbols[owner];
    for (const edge of this.node(declared.module,declared.node).edges) if (edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) { const field: rc<AstNode> = this.node(declared.module,edge.node); if (!keys.includes(field.get(AttributeKind.Name)) && field.get(AttributeKind.Optional) != "true" && field.get(AttributeKind.Optional) != "rest") return false; }
    return true;
  }
  // Entre sobrecargas, { withFileTypes: true } no encaja en una interfaz sin ese campo.
  unknownField(module: number, id: number, target: string): boolean {
    const n: rc<AstNode> = this.node(module,id); if (n.kind != NodeKind.ObjectLiteralExpression || this.nominalSymbol(target) < 0 || this.memberSymbol(target,"#resto") >= 0) return false;
    for (const edge of n.edges) if (edge.role == EdgeRole.Properties && this.kindOf(module,edge.node) == NodeKind.ObjectProperty && this.attributeOf(module,edge.node,AttributeKind.Key) != "" && this.memberSymbol(target,this.attributeOf(module,edge.node,AttributeKind.Key)) < 0) return true;
    return false;
  }
  compatible(actual: string, expected: string): boolean {
    if (this.compatibilityDepth > 128) return false;
    this.compatibilityDepth = this.compatibilityDepth + 1; const result: boolean = this.compatibleInner(actual,expected); this.compatibilityDepth = this.compatibilityDepth - 1; return result;
  }
  parameterBound(text: string): string {
    const sid: number = parameterToken(text,this.binding.symbols.length); if (sid < 0) return "";
    const s = this.binding.symbols[sid]; const n: rc<AstNode> = this.node(s.module,s.node);
    if (n.get(AttributeKind.Constraint) != "") return this.annotation(s.module,s.node,n.get(AttributeKind.Constraint));
    return "";
  }
  compatibleInner(actual: string, expected: string): boolean {
    // #236: never encaja en cualquier tipo y en never solo encaja never.
    if (actual == "!never" || actual == "never") return true;
    if (expected == "never") return false;
    if (this.dynamics && actual != expected) { const known: number = this.dynamicFit(actual,expected); if (known >= 0) return known == 1; }
    // #235/#238: una tupla encaja en un readonly T[] si todos sus elementos son T.
    if (semanticTuple(memoryValue(actual)) && memoryMode(expected) == "readonly" && memoryValue(expected).endsWith("[]")) {
      const element: string = semanticElement(memoryValue(expected)); const value: string = memoryValue(actual);
      for (const part of splitTypes(value.slice(1,value.length-1),",")) if (!this.compatible(part.trim(),element)) return false;
      return true;
    }
    // T | undefined (Optional<T>) admite undefined y cualquier T, como en TypeScript.
    if (genericBase(expected) == "Optional" && actual == "undefined") return true;
    // #244: un weak<T> se crea desde un rc<T> (no mantiene vivo el objeto).
    if (genericBase(expected) == "weak" && memoryMode(actual) == "rc") return memoryInner(actual) == genericArguments(expected)[0];
    if (genericBase(expected) == "Optional" && genericBase(actual) != "Optional" && this.compatible(actual,genericArguments(expected)[0])) return true;
    // Iterable<T> admite una lista, un Set, un Map o un string.
    if (this.sharing && genericBase(expected) == "Generator" && genericArguments(expected).length == 1) { const listed: string = actual.endsWith("[]") ? actual : this.iterableArray(memoryValue(actual)); if (genericBase(actual) != "Generator" && listed != "") return semanticElement(listed) == genericArguments(expected)[0]; }
    if (typeCompatible(actual,expected)) return true;
    if (this.sharing && memoryMode(actual) == "rc" && memoryInner(actual) == expected) return true;
    if (this.sharing && ((genericBase(expected) == "weak" && genericArguments(expected)[0] == actual) || this.sameObject(actual,expected))) return true;
    // Un rc<Dog> se comparte como rc<Animal> si Dog tiene lo que pide Animal: es el mismo objeto.
    if (sharedType(expected) && sharedType(actual)) {
      if (!((memoryMode(actual) == "rc" || memoryMode(expected) == "constRc") && this.nominalSymbol(memoryInner(actual)) >= 0 && (this.interfaceType(memoryInner(expected)) || this.parentClass(memoryInner(actual)) != ""))) return false;
      const prevRo: boolean = this.readonlyCovariant;
      if (memoryMode(expected) == "constRc") this.readonlyCovariant = true;
      const ok: boolean = this.compatible(memoryInner(actual),memoryInner(expected));
      this.readonlyCovariant = prevRo;
      return ok;
    }
    // Un literal de tipo se ensancha a su primitivo: `"Hola"` es un string.
    if (literalType(actual) && primitiveType(expected)) return literalKind(actual) == expected;
    if (borrowedType(actual) && !borrowedType(expected)) return this.compatible(memoryInner(actual),expected);
    if (genericBase(actual) == "keyof" && expected == "string") return true;
    if (genericBase(actual) == "variant" && this.compatible(genericArguments(actual)[0],expected)) return true;
    const bound: string = this.parameterBound(actual); if (bound != "") return this.compatible(bound,expected);
    const alternatives: string[] = splitTypes(expected,"|");
    if (alternatives.length > 1) {
      for (const source of splitTypes(actual,"|")) { let found: boolean = false; for (const target of alternatives) if (this.compatible(source,target)) found = true; if (!found) return false; } return true;
    }
    const sourceUnion: string[] = splitTypes(actual,"|");
    if (sourceUnion.length > 1) { for (const source of sourceUnion) if (!this.compatible(source,expected)) return false; return true; }
    const requirements: string[] = splitTypes(expected,"&");
    if (requirements.length > 1) { for (const target of requirements) if (!this.compatible(actual,target)) return false; return true; }
    if (functionClose(actual) >= 0 && functionClose(expected) >= 0 && !containsMemory(actual) && !containsMemory(expected)) {
      const a: string[] = functionParams(actual); const e: string[] = functionParams(expected);
      // Como en TypeScript, puede declarar menos parámetros, o más si los de más pueden faltar.
      if (a.length != e.length && (restPosition(actual) >= 0 || restPosition(expected) >= 0)) return false;
      for (let p: number = 0; p < a.length; p = p + 1) if (p >= e.length ? genericBase(a[p]) != "Optional" : !this.compatible(e[p],a[p])) return false;
      // Donde se espera () => void vale una función que devuelve algo: se descarta.
      if (functionReturn(expected) == "void" && this.sharing) return true;
      return this.compatible(functionReturn(actual),functionReturn(expected));
    }
    const target: number = this.nominalSymbol(expected);
    if (this.hierarchy && target >= 0 && this.binding.symbols[target].kind == "ClassDeclaration") { const base: string = this.parentClass(actual); return base != "" && this.compatible(base,expected); }
    if (target >= 0 && this.binding.symbols[target].kind == "InterfaceDeclaration") {
      if (this.nominalSymbol(actual) < 0 && (splitTypes(actual,"&").length) < 2) return false;
      const owner = this.binding.symbols[target];
      for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) {
        const field: rc<AstNode> = this.node(owner.module,edge.node); const member: number = this.memberSymbol(actual,field.get(AttributeKind.Name));
        if (member < 0) { if (field.get(AttributeKind.Optional) != "true") return false; }
        else {
          const source = this.binding.symbols[member]; const declaration: rc<AstNode> = this.node(source.module,source.node);
          if (declaration.get(AttributeKind.Access) == "private" || declaration.get(AttributeKind.Access) == "protected" || declaration.get(AttributeKind.IsStatic) == "true") return false;
          const required: number = this.binding.files[owner.module].declarations[edge.node];
          let supplied: string = this.instantiateMember(actual,this.symbolType(member,source.module,source.node));
          const wanted: string = this.instantiateMember(expected,this.symbolType(required,owner.module,edge.node));
          let sourceParameters: number[] = []; let targetParameters: number[] = [];
          for (const parameter of declaration.edges) if (parameter.role == EdgeRole.TypeParameters) sourceParameters.push(parameter.node);
          for (const parameter of field.edges) if (parameter.role == EdgeRole.TypeParameters) targetParameters.push(parameter.node);
          if (sourceParameters.length != targetParameters.length) return false;
          // Generic method parameters are alpha-equivalent, not symbol-identical.
          let fromTokens: string[] = []; let toTokens: string[] = [];
          for (let at: number = 0; at < sourceParameters.length; at = at+1) {
            const from: string = "@"+numberToString(this.binding.files[source.module].declarations[sourceParameters[at]]);
            const to: string = "@"+numberToString(this.binding.files[owner.module].declarations[targetParameters[at]]);
            const sourceBound: string = this.attributeOf(source.module,sourceParameters[at],AttributeKind.Constraint);
            const targetBound: string = this.attributeOf(owner.module,targetParameters[at],AttributeKind.Constraint);
            if (sourceBound != targetBound) return false;
            fromTokens.push(from); toTokens.push(to);
          }
          if (fromTokens.length > 0) supplied = replaceTypesSimultaneous(supplied,fromTokens,toTokens);
          if (!this.compatible(supplied,wanted)) return false;
          // Por defecto (y con --ref-objects sin --node) un campo mutable en una interfaz exige invarianza (si no es vista readonly).
          if (this.sharing && !this.nodeVariance && !this.readonlyCovariant && edge.role == EdgeRole.Fields && field.get(AttributeKind.Readonly) != "true") {
            const expectedField: string = (field.get(AttributeKind.Optional) == "true" && genericBase(wanted) == "Optional" && genericBase(supplied) != "Optional") ? genericArguments(wanted)[0] : wanted;
            if (!this.compatible(expectedField,supplied)) return false;
          }
        }
      } return true;
    }
    const sid: number = this.nominalSymbol(actual);
    if (sid >= 0 && this.binding.symbols[sid].kind == "EnumDeclaration") {
      const s = this.binding.symbols[sid]; return this.attributeOf(s.module,s.node,AttributeKind.Underlying) == expected;
    } return false;
  }
  // Por defecto (y con --ref-objects sin --node) un Dog[] solo vale como Animal[] si la vista destino es readonly;
  // con --node se admite la covarianza estilo Node/TypeScript vigilada en tiempo de ejecución por ets::ir::Ref.
  sameObject(actual: string, expected: string): boolean {
    if (actual == expected) return true;
    const expectedRo: boolean = memoryMode(expected) == "readonly";
    const a: string = memoryMode(actual) == "readonly" ? memoryInner(actual) : actual;
    const e: string = expectedRo ? memoryInner(expected) : expected;
    if (a == e) return true;
    if (memoryMode(actual) == "readonly" && !expectedRo) return false;
    if (functionClose(a) >= 0 || functionClose(e) >= 0) {
      if (functionClose(a) < 0 || functionClose(e) < 0) return false; const from: string[] = functionParams(a); const to: string[] = functionParams(e); if (from.length != to.length) return false;
      for (let at: number = 0; at < from.length; at = at + 1) if (!this.sameObject(to[at],from[at])) return false; return this.sameObject(functionReturn(a),functionReturn(e));
    }
    if (a.endsWith("[]") && e.endsWith("[]")) {
      if (!expectedRo && !this.nodeVariance) return semanticElement(a) == semanticElement(e);
      return this.sameObject(semanticElement(a),semanticElement(e));
    }
    let from: string[] = []; let to: string[] = [];
    if (semanticTuple(a) && semanticTuple(e)) { from = splitTypes(a.slice(1,a.length-1),","); to = splitTypes(e.slice(1,e.length-1),","); }
    else if (["Map","Set","Optional","Promise"].includes(genericBase(a)) && genericBase(a) == genericBase(e)) {
      const baseName: string = genericBase(a);
      from = genericArguments(a); to = genericArguments(e);
      if (from.length != to.length) return false;
      if ((baseName == "Map" || baseName == "Set") && !expectedRo && !this.nodeVariance) {
        for (let at: number = 0; at < from.length; at = at + 1) {
          if (from[at] != to[at]) return false;
        }
        return true;
      }
    }
    else {
      if (!(this.objectType(a) && this.objectType(e))) return false;
      const prevRo: boolean = this.readonlyCovariant;
      if (expectedRo) this.readonlyCovariant = true;
      const ok: boolean = this.compatible(a,e);
      this.readonlyCovariant = prevRo;
      return ok;
    }
    if (from.length != to.length) return false; for (let at: number = 0; at < from.length; at = at + 1) if (!this.sameObject(from[at],to[at])) return false; return true;
  }
  // Una clase, una interfaz o una unión de ellas.
  objectType(text: string): boolean {
    const parts: string[] = splitTypes(text,"|"); if (parts.length > 1) { for (const part of parts) if (!this.objectType(part)) return false; return true; }
    const all: string[] = splitTypes(text,"&"); if (all.length > 1) return this.objectType(all[0]);
    const sid: number = this.nominalSymbol(text); return sid >= 0 && ["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[sid].kind);
  }
  // Lo que en ese modo se comparte: además, arrays, tuplas, Map y Set.
  sharedObject(text: string): boolean { return text.endsWith("[]") || semanticTuple(text) || ["Map","Set"].includes(genericBase(text)) || functionClose(text) >= 0 || this.objectType(text); }
  // Un valor recién hecho (new, un literal, lo que devuelve una llamada) puede pasar a ser compartido:
  // nadie más lo tiene. Una variable no: sería una copia que parece el mismo objeto.
  freshShared(module: number, id: number, actual: string, expected: string): boolean {
    if (id < 0 || !sharedType(expected) || memoryMode(actual) != "" || actual == "!error") return false;
    if (![NodeKind.NewExpression,NodeKind.ArrayLiteralExpression,NodeKind.ObjectLiteralExpression,NodeKind.CallExpression,NodeKind.MemberCallExpression].includes(this.kindOf(module,id))) return false;
    return this.compatible(actual,memoryInner(expected));
  }
  // Una flecha que no devuelve nada donde se espera (…) => void | Promise<void>: se le pone async.
  asyncArrow(module: number, id: number, actual: string, expected: string): string {
    if (this.kindOf(module,id) != NodeKind.ArrowFunctionExpression || functionClose(actual) < 0 || !this.graph.modules[module].refObjects || functionReturn(expected) != "Promise<void>" || functionReturn(actual) != "void" || this.attributeOf(module,id,AttributeKind.IsAsync) == "true") return "";
    const waits: string = "(" + functionParams(actual).join(",") + ")=>Promise<void>"; if (!this.compatible(waits,expected)) return ""; this.setAttribute(module,id,AttributeKind.IsAsync,"true"); this.result.files[module].types[id] = waits; return waits;
  }
  requireType(module: number, id: number, actual: string, expected: string): void {
    if (this.dynamics && id >= 0 && looseType(expected) && functionClose(memoryValue(actual)) >= 0 && this.kindOf(module,id) == NodeKind.MemberExpression && this.result.files[module].receivers[id].startsWith("!")) { this.report(module,id,"Un método de " + this.result.files[module].receivers[id].slice(1,this.result.files[module].receivers[id].length) + " no se puede usar como valor\nayuda: escribe una flecha, por ejemplo (a: number, b: number) => Math.max(a, b)"); return; }
    if (borrowedType(actual) && this.transferType(expected)) this.report(module,id,"E4101: una vista prestada no puede copiarse como owner");
    this.literalRange(module,id,expected);
    if (this.literalMismatch(module,id,actual,expected)) return;
    if (this.literalMatchesNode(module,id,actual,expected)) {
      if (id >= 0 && actual != expected && actual != "!error" && expected != "!error" && expected != "") this.result.files[module].conversions[id] = expected;
      return;
    }
    if ((ownedType(expected) || sharedType(expected)) && actual == memoryInner(expected) && id >= 0 && this.kindOf(module,id) == NodeKind.NewExpression) return;
    // #246: new T() también llena un T*? / T^? (Optional<ptr<T>> / Optional<rc<T>>).
    if (genericBase(expected) == "Optional" && (ownedType(genericArguments(expected)[0]) || sharedType(genericArguments(expected)[0])) && actual == memoryInner(genericArguments(expected)[0]) && id >= 0 && this.kindOf(module,id) == NodeKind.NewExpression) { this.result.files[module].conversions[id] = expected; return; }
    if (this.freshShared(module,id,actual,genericBase(expected) == "Optional" ? genericArguments(expected)[0] : expected)) { this.result.files[module].conversions[id] = expected; return; }
    if (id >= 0 && actual != expected && actual != "!error" && expected != "!error" && expected != "" && this.compatible(actual,expected)) this.result.files[module].conversions[id] = expected;
    if (id >= 0 && functionClose(expected) >= 0 && !this.compatible(actual,expected)) { const padded: string = this.asyncArrow(module,id,actual,expected); if (padded != "") { this.requireType(module,id,padded,expected); return; } }
    if (!this.compatible(actual, expected)) {
      const shownExpected: string = this.displayType(expected);
      const shownActual: string = this.displayType(actual);
      let extra: string = "";
      if (id >= 0) {
        const parent: number = this.binding.files[module].parents[id];
        if (parent >= 0 && this.kindOf(module, parent) == NodeKind.VariableDeclaration && this.attributeOf(module, parent, AttributeKind.DeclaredType) != "") {
          const declNode: rc<AstNode> = this.node(module, parent);
          extra = extra + relatedArg(this.graph.modules[module].file, declNode.start.offset, declNode.end.endOffset, "se espera '" + shownExpected + "' por esta declaración");
        }
      }
      if (id >= 0 && genericBase(actual) == "Promise" && genericArguments(actual).length == 1 && this.compatible(genericArguments(actual)[0], expected)) {
        const exprNode: rc<AstNode> = this.node(module, id);
        const file: string = this.graph.modules[module].file;
        this.report(
          module,
          id,
          "E3001: Tipos incompatibles: se esperaba '" + shownExpected + "' y se encontró '" + shownActual + "'"
            + catalogVariant("promesa")
            + catalogArg("esperado", shownExpected)
            + catalogArg("encontrado", shownActual)
            + extra
            + suggestionArg(file, exprNode.start.offset, exprNode.start.offset, "await ", "espera el resultado con 'await':")
        );
      } else {
        this.report(module, id, "E3001: Tipos incompatibles: se esperaba '" + shownExpected + "' y se encontró '" + shownActual + "'" + catalogArg("esperado", shownExpected) + catalogArg("encontrado", shownActual) + extra);
      }
    }
  }
  literalMatchesNode(module: number, id: number, actual: string, expected: string): boolean {
    const plainActual: string = memoryValue(actual);
    if (id < 0 || !primitiveType(plainActual)) return false;
    const kind: string = this.nodeLiteralKind(module,id);
    if (kind == "" || kind != plainActual) return false;
    const value: string = this.nodeLiteralValue(module,id);
    let inner: string = memoryValue(expected);
    if (genericBase(inner) == "Optional") inner = genericArguments(inner)[0];
    inner = memoryValue(inner);
    for (const target of splitTypes(inner,"|")) {
      const piece: string = memoryValue(target);
      if (literalType(piece) && literalKind(piece) == kind && literalValue(piece) == value) return true;
    }
    return false;
  }
  literalKindMatchesNode(module: number, id: number, actual: string, expected: string): boolean {
    const plainActual: string = memoryValue(actual);
    if (id < 0 || !primitiveType(plainActual)) return false;
    const kind: string = this.nodeLiteralKind(module,id);
    if (kind == "" || kind != plainActual) return false;
    let inner: string = memoryValue(expected);
    if (genericBase(inner) == "Optional") inner = genericArguments(inner)[0];
    inner = memoryValue(inner);
    for (const target of splitTypes(inner,"|")) {
      const piece: string = memoryValue(target);
      if (literalType(piece) && literalKind(piece) == kind) return true;
    }
    return false;
  }
  // Comprueba si el valor de la posicion coincide con un tipo literal. Un
  // literal de tipo solo acepta el valor exacto: `"Hola"` no satisface
  // `"Adios"`. Devuelve true cuando ya se emitio un diagnostico.
  literalMismatch(module: number, id: number, actual: string, expected: string): boolean {
    let inner: string = memoryValue(expected);
    if (genericBase(inner) == "Optional") inner = genericArguments(inner)[0];
    inner = memoryValue(inner);
    const targets: string[] = splitTypes(inner,"|");
    let hasLiteral: boolean = false;
    for (const target of targets) if (literalType(memoryValue(target))) hasLiteral = true;
    if (!hasLiteral) return false;
    if (id < 0) return false;
    const kind: string = this.nodeLiteralKind(module,id);
    if (kind == "") return false;
    const value: string = this.nodeLiteralValue(module,id);
    for (const target of targets) {
      const piece: string = memoryValue(target);
      if (piece == kind || (kind == "number" && numericType(piece))) return false;
      if (!literalType(piece)) continue;
      if (literalKind(piece) != kind) continue;
      if (literalValue(piece) == value) return false;
    }
    this.report(module,id,"El valor '" + value + "' no pertenece a '" + this.displayType(expected) + "'");
    return true;
  }
  // Tipo primitivo del literal de la posicion: string, number o boolean.
  nodeLiteralKind(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.UnaryExpression && (n.get(AttributeKind.Operator) == "-" || n.get(AttributeKind.Operator) == "+")) return this.nodeLiteralKind(module,bindingChild(n,EdgeRole.Operand));
    if (n.kind != NodeKind.LiteralExpression) return "";
    return n.get(AttributeKind.LiteralType);
  }
  // Valor canonico de un literal de expresion: el texto ya viene decodificado
  // por el lexer, y los numeros se canonicalizan con la misma regla que el
  // parser. Devuelve "" si la posicion no es un literal simple.
  nodeLiteralValue(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.UnaryExpression && (n.get(AttributeKind.Operator) == "-" || n.get(AttributeKind.Operator) == "+")) {
      const operand: number = bindingChild(n,EdgeRole.Operand); const inner: string = this.nodeLiteralValue(module,operand);
      if (inner == "") return "";
      if (n.get(AttributeKind.Operator) == "-") return "-" + inner;
      return inner;
    }
    if (n.kind != NodeKind.LiteralExpression) return "";
    const kind: string = n.get(AttributeKind.LiteralType);
    if (kind == "string" || kind == "boolean") return n.get(AttributeKind.Value);
    if (kind == "number") {
      const raw: string = n.get(AttributeKind.Raw) == "" ? n.get(AttributeKind.Value) : n.get(AttributeKind.Raw);
      const exact: string = nativeIntegerText(raw);
      if (exact != "") return exact;
      let clean: string = "";
      for (let i: number = 0; i < raw.length; i = i + 1) if (raw.charAt(i) != "_") clean = clean + raw.charAt(i);
      const dot: number = clean.indexOf(".", 0);
      if (dot >= 0) {
        let end: number = clean.length;
        while (end > dot + 1 && clean.charAt(end - 1) == "0") end = end - 1;
        if (end == dot + 1) end = dot;
        clean = clean.slice(0, end);
      }
      return clean;
    }
    return "";
  }
  literalRange(module: number, id: number, expected: string): void {
    if (!numericType(expected) || id < 0) return;
    let n: rc<AstNode> = this.node(module,id); let sign: number = 1;
    if (n.kind == NodeKind.UnaryExpression && (n.get(AttributeKind.Operator) == "-" || n.get(AttributeKind.Operator) == "+")) { if (n.get(AttributeKind.Operator) == "-") sign = -1; n = this.node(module,bindingChild(n,EdgeRole.Operand)); }
    if (n.kind != NodeKind.LiteralExpression || n.get(AttributeKind.LiteralType) != "number") return;
    if (expected == "i64" || expected == "u64") {
      const exact: string = nativeInteger64(n.get(AttributeKind.Raw),sign < 0,expected);
      if (exact == "") this.report(module,id,"Literal fuera de rango para " + expected);
      else this.result.files[module].exactIntegers[id] = exact;
      return;
    }
    const parsed = nativeNumericLiteral(n.get(AttributeKind.Raw) == "" ? n.get(AttributeKind.Value) : n.get(AttributeKind.Raw));
    if (!parsed.valid) { this.report(module,id,"Literal numérico no válido o no finito"); return; }
    if (expected == "number" || expected == "f64") return;
    let value: number = parsed.value * sign;
    if (expected != "f32" && value % 1 != 0) { this.report(module,id,"Literal fuera de rango para " + expected + ": se esperaba un entero"); return; }
    let minimum: number = -340282346638528860000000000000000000000; let maximum: number = 340282346638528860000000000000000000000;
    if (expected == "i8") { minimum = -128; maximum = 127; }
    if (expected == "u8") { minimum = 0; maximum = 255; }
    if (expected == "i16") { minimum = -32768; maximum = 32767; }
    if (expected == "u16") { minimum = 0; maximum = 65535; }
    if (expected == "i32") { minimum = -2147483648; maximum = 2147483647; }
    if (expected == "u32") { minimum = 0; maximum = 4294967295; }
    if (value < minimum || value > maximum) this.report(module,id,"Literal fuera de rango para " + expected);
  }
  origin(sid: number): number {
    let current: number = sid; let remaining: number = this.binding.symbols.length;
    while (current >= 0 && this.binding.symbols[current].target >= 0 && remaining > 0) { current = this.binding.symbols[current].target; remaining = remaining - 1; } return current;
  }
  lookup(scope: number, name: string, types: boolean): number {
    let current: number = scope;
    while (current >= 0) {
      for (const sid of this.binding.scopes[current].symbols) {
        const s: rc<BindingSymbol> = this.binding.symbols[sid];
        if (s.name == name && (types ? s.types : s.values)) return this.origin(sid);
      } current = this.binding.scopes[current].parent;
    } return -1;
  }
  // `new Error(…)`: Error es la interfaz del prelude; se construye su BaseError.
  constructorName(module: number, id: number, name: string): string {
    if (name != "Error") return name;
    const scope: number = this.binding.files[module].nodeScopes[id];
    const target: number = this.origin(this.lookup(scope,"Error",true)); const base: number = this.origin(this.lookup(scope,"BaseError",false));
    if (target >= 0 && this.binding.symbols[target].kind == "InterfaceDeclaration" && base >= 0 && this.binding.symbols[base].kind == "ClassDeclaration") return "BaseError";
    return name;
  }
  qualifiedType(module: number, id: number, text: string): number {
    const names: string[] = splitTypes(text,"."); if (names.length == 0) return -1;
    let sid: number = this.lookup(this.binding.files[module].nodeScopes[id],names[0],true);
    for (let part: number = 1; part < names.length; part = part + 1) {
      if (sid < 0) return -1; const dependency: number = this.binding.symbols[sid].namespaceModule; let next: number = -1;
      if (dependency < 0) return -1;
      for (const entry of this.binding.exports) if (entry.module == dependency && entry.name == names[part]) next = this.origin(entry.symbol);
      sid = next;
    } return sid;
  }
  queryType(module: number, id: number, text: string): string {
    const names: string[] = splitTypes(text,"."); if (names.length == 0) return "!error";
    let sid: number = -1;
    // Query space permits a type-only import of an original runtime declaration.
    // Resolve from the root, not a terminal name shared by unrelated query paths.
    for (const r of this.nodeReferences(module,id)) { const ref = this.binding.references[r]; if (ref.name == names[0] && ref.space == "query" && !ref.deferred) { sid = ref.target; break; } }
    if (sid < 0) { this.report(module,id,"No se pudo resolver typeof '" + text + "'"); return "!error"; }
    let symbols: number[] = [sid]; let value: string = "";
    for (let part: number = 1; part < names.length; part = part+1) {
      if (sid >= 0 && this.binding.symbols[sid].namespaceModule >= 0) {
        const dependency: number = this.binding.symbols[sid].namespaceModule; let next: number = -1;
        for (const entry of this.binding.exports) if (entry.module == dependency && entry.name == names[part]) next = this.origin(entry.symbol);
        sid = next; symbols.push(sid);
        if (sid < 0 || (!this.binding.symbols[sid].values && (this.binding.symbols[sid].namespaceModule) < 0)) { this.report(module,id,"typeof requiere un miembro con declaración de valor: '" + names[part] + "'"); return "!error"; }
      } else {
        if (sid >= 0) value = this.symbolType(sid,module,id);
        symbols.push(this.memberSymbol(memoryValue(value),names[part]));
        value = this.member(module,id,value,names[part],true); sid = -1;
      }
    }
    if (sid >= 0) {
      if (this.binding.symbols[sid].namespaceModule >= 0) { this.report(module,id,"typeof requiere un valor; un namespace necesita un miembro"); return "!error"; }
      value = this.symbolType(sid,module,id);
    }
    if (value != "!error") {
      let present: boolean = false;
      for (const query of this.result.queries) if (query.module == module && query.node == id && query.text == text) present = true;
      if (!present) this.result.queries.push(new NativeTypeQuery(module,id,text,value,symbols));
    }
    return value;
  }
  reference(module: number, id: number): number {
    return id < 0 ? -1 : this.binding.files[module].valueTargets[id];
  }
  nominal(sid: number): string { return "#" + numberToString(sid); }
  displayType(text: string): string {
    // Los tipos nominales ("#<symbolId>") y los parametros de tipo ("@<symbolId>")
    // se codifican con ids internos. En los mensajes del usuario se sustituyen
    // por el nombre del simbolo: "#218" -> "Point", "@219" -> "T".
    // Un literal de tipo ("$lit:string=Hola") se muestra como el literal fuente.
    let result: string = undefinedDisplay(text); if (this.dynamics && dynamicMention(result)) result = dynamicDisplay(result);
    if (result.indexOf(literalTypePrefix(),0) >= 0) {
      for (const part of splitTypes(result,"|")) {
        if (!literalType(part)) continue;
        const kind: string = literalKind(part); const value: string = literalValue(part);
        const shown: string = kind == "string" ? "\"" + value + "\"" : kind == "boolean" ? value : value;
        result = replaceType(result, part, shown);
      }
    }
    if (result.indexOf("#",0) < 0 && result.indexOf("@",0) < 0) return result;
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) {
      const symbol: rc<BindingSymbol> = this.binding.symbols[sid];
      // Solo los que salen en el texto: expandir la forma de todos los literales del
      // programa en cada mensaje era cúbico y tipaba sus valores sin contexto (#503).
      if (symbol.name == "" || (result.indexOf(this.nominal(sid),0) < 0 && result.indexOf("@" + numberToString(sid),0) < 0)) continue;
      // La de un literal genérico ya enseña sus tipos en los campos: sobran los argumentos.
      if (symbol.name.startsWith("__Lit") && this.genericParameters(sid).length > 0) for (let from: number = result.indexOf(this.nominal(sid) + "<",0); from >= 0; from = result.indexOf(this.nominal(sid) + "<",0)) {
        let end: number = from + this.nominal(sid).length; let open: number = 0;
        for (let at: number = end; at < result.length; at = at + 1) { const c: string = result.charAt(at); if (c == "<") open = open + 1; if (c == ">" && result.charAt(at - 1) != "=") { open = open - 1; if (open == 0) { end = at + 1; break; } } }
        if (open != 0) break; result = result.slice(0,from) + this.literalShape(sid) + result.slice(end,result.length);
      }
      if (["ClassDeclaration","InterfaceDeclaration","EnumDeclaration","UnionDeclaration"].includes(symbol.kind)) result = replaceType(result, this.nominal(sid), symbol.name.startsWith("__Lit") ? this.literalShape(sid) : symbol.name);
      if (symbol.kind == "TypeParameter") result = replaceType(result, "@" + numberToString(sid), symbol.name);
    }
    return result;
  }
  // Un literal de objeto ({ x: 1 }) es una interfaz sintética "__LitN": en los mensajes se muestra como `{ x: number }`.
  literalShape(sid: number): string {
    const symbol: rc<BindingSymbol> = this.binding.symbols[sid]; let fields: string[] = [];
    if (symbol.module < 0 || this.shapeDepth > 2) return "{ ... }";
    this.shapeDepth = this.shapeDepth + 1;
    for (const member of this.scopeMembers(symbol.module,symbol.node)) { const item: rc<BindingSymbol> = this.binding.symbols[member]; if (item.name == "") continue; fields.push(item.name + ": " + this.displayType(this.symbolType(member,symbol.module,symbol.node))); }
    this.shapeDepth = this.shapeDepth - 1;
    return fields.length == 0 ? "{}" : "{ " + fields.join("; ") + " }";
  }
  // Ruta estrechable de un acceso: s<símbolo>.campo.campo o this.campo; "" si no lo es.
  accessPath(module: number, id: number): string {
    if (id < 0) return ""; const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.IdentifierExpression) {
      const sid: number = this.reference(module,id);
      if (sid >= 0) return "s" + numberToString(sid);
      if (n.get(AttributeKind.Name) == "this") return "this";
      return "";
    }
    if (this.dynamics && n.kind == NodeKind.IndexExpression) { const key: rc<AstNode> = this.node(module,bindingChild(n,EdgeRole.Index)); const holder: string = this.accessPath(module,bindingChild(n,EdgeRole.Object)); return holder != "" && key.kind == NodeKind.LiteralExpression && key.get(AttributeKind.LiteralType) == "string" ? holder + "." + key.get(AttributeKind.Value) : ""; }
    if (n.kind != NodeKind.MemberExpression || n.get(AttributeKind.Optional) == "true") return "";
    const base: string = this.accessPath(module,bindingChild(n,EdgeRole.Object));
    return base == "" ? "" : base + "." + n.get(AttributeKind.Member);
  }
  pathSymbol(route: string, root: number): number {
    for (let at: number = 0; at < this.narrowedPaths.length; at = at + 1) if (this.narrowedPaths[at] == route) return -at - 2;
    this.narrowedPaths.push(route); this.narrowableRoots.push(root); return -this.narrowedPaths.length - 1;
  }
  narrowedPath(module: number, id: number): string {
    const route: string = this.accessPath(module,id); if (route.indexOf(".",0) < 0) return "";
    const sid: number = this.pathSymbol(route,this.ownedRoot(module,id));
    for (let at: number = this.narrowedSymbols.length - 1; at >= 0; at = at - 1) if (this.narrowedSymbols[at] == sid) return this.narrowedTypes[at];
    return "";
  }
  // Una asignación puede cambiar cualquier ruta: se olvidan todas.
  forgetPaths(): void {
    let symbols: number[] = []; let types: string[] = [];
    for (let at: number = 0; at < this.narrowedSymbols.length; at = at + 1) if (this.narrowedSymbols[at] >= -1) { symbols.push(this.narrowedSymbols[at]); types.push(this.narrowedTypes[at]); }
    this.narrowedSymbols = symbols; this.narrowedTypes = types;
  }
  // Asignar a un campo solo puede cambiar rutas que pasen por un campo con ese nombre, aunque haya
  // más referencias al objeto. Asignar a un elemento numérico de array/tupla no cambia campos nombrados.
  forgetAssigned(module: number, target: number): void {
    if (target < 0) { this.forgetPaths(); return; }
    const kind: NodeKind = this.kindOf(module,target);
    let memberName: string = "";
    if (kind == NodeKind.MemberExpression) {
      memberName = this.attributeOf(module,target,AttributeKind.Member);
    } else if (kind == NodeKind.IndexExpression) {
      const tNode: rc<AstNode> = this.node(module,target);
      const objId: number = bindingChild(tNode,EdgeRole.Object);
      const idxId: number = bindingChild(tNode,EdgeRole.Index);
      if (this.numberLiteral(module,idxId)) return;
      if (this.nodeLiteralKind(module,idxId) == "string") {
        memberName = this.nodeLiteralValue(module,idxId);
      } else {
        const objType: string = objId >= 0 ? memoryValue(this.result.files[module].types[objId]) : "";
        const idxType: string = idxId >= 0 ? memoryValue(this.result.files[module].types[idxId]) : "";
        if (objType != "" && (objType.endsWith("[]") || semanticTuple(objType) || fixedArraySize(objType) >= 0 || bytesType(objType)) && (idxType == "" || numericType(idxType))) return;
        this.forgetPaths(); return;
      }
    } else {
      this.forgetPaths(); return;
    }
    const member: string = "." + memberName + "."; let symbols: number[] = []; let types: string[] = [];
    for (let at: number = 0; at < this.narrowedSymbols.length; at = at + 1) {
      const sid: number = this.narrowedSymbols[at]; if (sid < -1 && (this.narrowedPaths[-sid - 2] + ".").indexOf(member,0) >= 0) continue;
      symbols.push(sid); types.push(this.narrowedTypes[at]);
    }
    this.narrowedSymbols = symbols; this.narrowedTypes = types;
  }
  // class A implements I e interface A extends B: que lo declarado se cumpla de verdad. No hace falta
  // escribirlo para que A valga como I; solo adelanta el error a la declaración (estatic_ts#535).
  contracts(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const isClass: boolean = n.kind == NodeKind.ClassDeclaration; let own: string = "";
    for (const attribute of n.attributes) if (attribute.name == AttributeKind.Implements || (attribute.name == AttributeKind.Extends && !isClass)) {
      if (own == "") {
        const sid: number = this.binding.files[module].declarations[id]; own = this.nominal(sid); const params: number[] = this.genericParameters(sid);
        if (params.length > 0) { let names: string[] = []; for (const p of params) names.push("@" + numberToString(this.binding.files[module].declarations[p])); own = own + "<" + names.join(",") + ">"; }
      }
      const wanted: string = this.annotation(module,id,attribute.value); if (wanted.startsWith("!")) continue;
      // implements Iterable<T>: basta con tener [Symbol.iterator].
      if (genericBase(wanted) == "Generator" && this.memberSymbol(own,"__iterator") >= 0) continue; const target: number = this.nominalSymbol(wanted);
      if (target < 0 || !["InterfaceDeclaration","ClassDeclaration"].includes(this.binding.symbols[target].kind)) { this.report(module,id,"'" + this.displayType(wanted) + "' no es una interfaz"); continue; }
      const problem: string = this.contractProblem(own,wanted);
      if (problem != "") this.report(module,id,"E3011: '" + n.get(AttributeKind.Name) + "' no cumple '" + this.displayType(wanted) + "': " + problem);
    }
  }
  contractProblem(actual: string, wanted: string): string {
    const owner = this.binding.symbols[this.nominalSymbol(wanted)];
    for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) {
      const field: rc<AstNode> = this.node(owner.module,edge.node); const name: string = field.get(AttributeKind.Name); const access: string = field.get(AttributeKind.Access);
      if (name == "constructor" || access == "private" || access == "protected" || field.get(AttributeKind.IsStatic) == "true") continue;
      const required: string = this.instantiateMember(wanted,this.symbolType(this.binding.files[owner.module].declarations[edge.node],owner.module,edge.node));
      const member: number = this.memberSymbol(actual,name); if (member < 0) { if (field.get(AttributeKind.Optional) == "true" || field.get(AttributeKind.Optional) == "rest") continue; return "le falta '" + name + "' (" + this.displayType(required) + ")"; }
      const source = this.binding.symbols[member]; const declaration: rc<AstNode> = this.node(source.module,source.node);
      if (declaration.get(AttributeKind.Access) == "private" || declaration.get(AttributeKind.Access) == "protected") return "'" + name + "' es privado";
      if (declaration.get(AttributeKind.IsStatic) == "true") return "'" + name + "' es static";
      let generic: boolean = false; for (const part of field.edges) if (part.role == EdgeRole.TypeParameters) generic = true; if (generic) continue;
      const supplied: string = this.instantiateMember(actual,this.symbolType(member,source.module,source.node));
      if (!this.compatible(supplied,required)) return "'" + name + "' es '" + this.displayType(supplied) + "' y se esperaba '" + this.displayType(required) + "'";
    }
    return this.compatible(actual,wanted) || this.binding.symbols[this.nominalSymbol(wanted)].kind == "ClassDeclaration" ? "" : "sus miembros no encajan";
  }
  interfaceType(text: string): boolean { const sid: number = this.nominalSymbol(text); return sid >= 0 && this.binding.symbols[sid].kind == "InterfaceDeclaration"; }
  // Una interfaz con métodos guarda el valor entero, con su clase.
  presentType(text: string): string { return genericBase(text) == "Optional" ? genericArguments(text)[0] : text; }
  // Dos compartidos son iguales si son el mismo objeto, también vistos con tipos distintos.
  sharedComparison(module: number, id: number, leftId: number, rightId: number): string {
    const left: string = this.presentType(this.result.files[module].types[leftId]); const right: string = this.presentType(this.expression(module,rightId,"")); if (right == "!error") return "boolean";
    if (!sharedType(right)) { this.report(module,id,"E3012: No se compara un objeto compartido con una copia: '" + this.displayType(left) + "' y '" + this.displayType(right) + "'\nayuda: compara sus campos, o declara los dos como rc<T>"); return "boolean"; }
    if (memoryInner(left) != memoryInner(right) && !this.compatible(left,right) && !this.compatible(right,left)) this.report(module,id,"Tipos incompatibles en la comparación");
    return "boolean";
  }
  // Con --ref-objects el objeto lleva su clase, también visto como una interfaz solo con campos.
  remembersClass(text: string): boolean { return this.dynamicInterface(text) || (this.sharing && this.interfaceType(text)); }
  dynamicInterface(text: string): boolean {
    if (!this.interfaceType(text)) return false; const symbol = this.binding.symbols[this.nominalSymbol(text)];
    for (const edge of this.node(symbol.module,symbol.node).edges) if (edge.role == EdgeRole.Methods) return true; return false;
  }
  flowType(sid: number, module: number, id: number): string {
    for (let at: number = this.narrowedSymbols.length - 1; at >= 0; at = at - 1) if (this.narrowedSymbols[at] == sid) return this.narrowedTypes[at];
    const declared: string = this.symbolType(sid,module,id);
    if (sid >= 0) { const s = this.binding.symbols[sid]; if (s.kind == "VariableDeclaration" && this.attributeOf(s.module,s.node,AttributeKind.Mutable) != "true") { const init: number = this.childOf(s.module,s.node,EdgeRole.Initializer); if (init >= 0 && genericBase(this.result.files[s.module].types[init]) == "variant") return this.result.files[s.module].types[init]; } }
    return declared;
  }
  alwaysReturns(module: number, id: number): boolean {
    if (id < 0) return false; const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.ReturnStatement) return true;
    // #236: una llamada que devuelve never o un while (true) sin break no terminan.
    if (n.kind == NodeKind.ExpressionStatement) { const expression: number = bindingChild(n,EdgeRole.Expression); return expression >= 0 && this.result.files[module].types[expression] == "never"; }
    if (n.kind == NodeKind.WhileStatement) { const condition: number = bindingChild(n,EdgeRole.Condition); return condition >= 0 && this.kindOf(module,condition) == NodeKind.LiteralExpression && this.node(module,condition).get(AttributeKind.Value) == "true" && !this.containsBreak(module,bindingChild(n,EdgeRole.Body)); }
    // for (;;) sin break solo termina con un return.
    if (n.kind == NodeKind.ForStatement) return bindingChild(n,EdgeRole.Condition) < 0 && !this.containsBreak(module,bindingChild(n,EdgeRole.Body));
    if (n.kind == NodeKind.BlockStatement) { for (const edge of n.edges) if (edge.role == EdgeRole.Statements && this.alwaysReturns(module,edge.node)) return true; }
    if (n.kind == NodeKind.IfStatement) {
      const ct: string = this.result.files[module].types[id];
      if (ct == "!comptime-then") return this.alwaysReturns(module,bindingChild(n,EdgeRole.ThenBranch));
      if (ct == "!comptime-else") return this.alwaysReturns(module,bindingChild(n,EdgeRole.ElseBranch));
      return this.alwaysReturns(module,bindingChild(n,EdgeRole.ThenBranch)) && this.alwaysReturns(module,bindingChild(n,EdgeRole.ElseBranch));
    }
    if (n.kind == NodeKind.ThrowStatement) return true;
    if (n.kind == NodeKind.TryStatement) {
      if (this.alwaysReturns(module,bindingChild(n,EdgeRole.Finalizer))) return true; const handler: number = bindingChild(n,EdgeRole.Handler);
      return this.alwaysReturns(module,bindingChild(n,EdgeRole.Body)) && (handler < 0 || this.alwaysReturns(module,handler));
    }
    if (n.kind == NodeKind.SwitchStatement) {
      if (!this.hasDefault(module,id) && this.result.files[module].matchCoverage[id] != "total") return false;
      let clauses: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) clauses.push(edge.node);
      let returns: boolean = false;
      for (let at: number = clauses.length - 1; at >= 0; at = at - 1) {
        for (const edge of this.node(module,clauses[at]).edges) if (edge.role == EdgeRole.Body) { if (this.containsBreak(module,edge.node)) return false; if (this.alwaysReturns(module,edge.node)) returns = true; }
        if (!returns) return false;
      }
      return returns;
    }
    return false;
  }
  containsBreak(module: number, id: number): boolean {
    if (id < 0) return false; const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.BreakStatement) return true;
    if (isCallableNodeKind(n.kind) || n.kind == NodeKind.WhileStatement || n.kind == NodeKind.ForStatement || n.kind == NodeKind.ForOfStatement || n.kind == NodeKind.ForInStatement || n.kind == NodeKind.SwitchStatement) return false;
    for (const edge of n.edges) if (this.containsBreak(module,edge.node)) return true;
    return false;
  }
  // Función o flecha a la que pertenece un ámbito; -1 en el módulo.
  functionScope(scope: number): number {
    let at: number = scope; while (at >= 0 && !["function","arrow"].includes(this.binding.scopes[at].kind)) at = this.binding.scopes[at].parent; return at;
  }
  // Qué variables se asignan (o se pasan enteras a una llamada, que podría recibirlas por
  // ref) y cuáles se usan o se asignan desde otra función.
  indexAssignments(): void {
    this.assigned = new Set<number>(); this.closureAssigned = new Set<number>(); this.closureUsed = new Set<number>(); this.referenceNames = new Set<string>(); this.assignmentsReady = true;
    for (const symbol of this.binding.symbols) if (symbol.module >= 0 && symbol.node >= 0 && [NodeKind.FunctionDeclaration,NodeKind.ClassMethod,NodeKind.InterfaceMethod].includes(this.kindOf(symbol.module,symbol.node)) && this.takesReference(symbol.module,symbol.node)) this.referenceNames.add(symbol.name);
    for (const reference of this.binding.references) {
      const sid: number = reference.target; if (reference.space != "value" || sid < 0 || reference.node < 0) continue;
      const outside: boolean = this.functionScope(reference.scope) != this.functionScope(this.binding.symbols[sid].scope);
      if (outside) this.closureUsed.add(sid);
      const parent: number = this.binding.files[reference.module].parents[reference.node]; if (parent < 0) continue;
      const n: rc<AstNode> = this.node(reference.module,parent); let writes: boolean = false;
      if ([NodeKind.AssignmentExpression,NodeKind.CompoundAssignmentExpression,NodeKind.UpdateExpression].includes(n.kind)) writes = bindingChild(n,EdgeRole.Target) == reference.node;
      else if ([NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression,NodeKind.NamedArgumentExpression].includes(n.kind)) writes = bindingChild(n,EdgeRole.Object) != reference.node && (n.kind != NodeKind.CallExpression || this.reference(reference.module,parent) != sid);
      if (!writes) continue; this.assigned.add(sid); if (outside) this.closureAssigned.add(sid);
    }
  }
  isConstant(sid: number): boolean { const s: rc<BindingSymbol> = this.binding.symbols[sid]; return s.kind == "VariableDeclaration" && s.node >= 0 && this.attributeOf(s.module,s.node,AttributeKind.Mutable) != "true"; }
  // ¿Una llamada cualquiera deja la variable como estaba? Las de otra función y las globales
  // que se reasignan, no.
  survivesCalls(sid: number): boolean {
    if (sid < 0 || this.binding.symbols[sid].module < 0) return false; if (!this.assignmentsReady) this.indexAssignments();
    // Lo que se ve a través de una referencia puede cambiarlo cualquiera que tenga otra.
    if (this.binding.symbols[sid].node < 0 || memoryMode(this.symbolType(sid,this.binding.symbols[sid].module,this.binding.symbols[sid].node)) != "") return false;
    if (this.isConstant(sid)) return true;
    return this.functionScope(this.binding.symbols[sid].scope) >= 0 && !this.closureAssigned.has(sid);
  }
  // La variable de la que cuelga una ruta ("s12.estado"); -1 si es this.
  pathRoot(sid: number): number {
    return this.narrowableRoots[-sid - 2];
  }
  // La variable de una ruta si todo lo que atraviesa le pertenece; -1 si pasa por un rc, un ref…
  ownedRoot(module: number, id: number): number {
    let at: number = id;
    while (at >= 0 && this.kindOf(module,at) == NodeKind.MemberExpression) { at = this.childOf(module,at,EdgeRole.Object); if (memoryMode(this.result.files[module].types[at]) != "") return -1; }
    return this.rootIdentifier(module,at);
  }
  rootIdentifier(module: number, id: number): number {
    let at: number = id;
    while (at >= 0) {
      const kind: NodeKind = this.kindOf(module,at); if (kind == NodeKind.IdentifierExpression) return this.reference(module,at);
      if (kind == NodeKind.MemberExpression || kind == NodeKind.IndexExpression) at = this.childOf(module,at,EdgeRole.Object);
      else if (kind == NodeKind.NamedArgumentExpression) at = this.childOf(module,at,EdgeRole.Value);
      else if (kind == NodeKind.CallExpression && ["ref","constRef"].includes(this.node(module,at).get(AttributeKind.Callee))) at = this.childOf(module,at,EdgeRole.Args);
      else return -1;
    }
    return -1;
  }
  // Tipos estrechados que siguen valiendo tras una llamada (o un await, con id = -1): los de
  // variables que no puede cambiar. Antes se olvidaban todos, hasta con un print.
  forgetCalled(module: number, id: number): void {
    // Con --ref-objects, como TypeScript: una llamada no deshace lo comprobado. Si lo cambió, leerlo
    // termina con un mensaje: en C++ también se comprueba.
    if (this.narrowedSymbols.length == 0 || this.sharing) return;
    let lent: number[] = []; let touched: number[] = [];
    if (id >= 0) {
      const n: rc<AstNode> = this.node(module,id); const byReference: boolean = this.callTakesReference(module,id);
      const object: number = n.kind == NodeKind.MemberCallExpression ? bindingChild(n,EdgeRole.Object) : -1; if (object >= 0) touched.push(this.rootIdentifier(module,object));
      if (byReference) for (const edge of n.edges) if (edge.role == EdgeRole.Args) { const root: number = this.rootIdentifier(module,edge.node); touched.push(root); if (this.accessPath(module,edge.node).indexOf(".",0) < 0) lent.push(root); }
    }
    let symbols: number[] = []; let types: string[] = [];
    for (let at: number = 0; at < this.narrowedSymbols.length; at = at + 1) {
      const sid: number = this.narrowedSymbols[at]; let kept: boolean = false;
      if (sid >= 0) kept = this.survivesCalls(sid) && !lent.includes(sid);
      else if (sid < -1) { const root: number = this.pathRoot(sid); kept = root >= 0 && this.survivesCalls(root) && !this.closureUsed.has(root) && !touched.includes(root) && this.functionScope(this.binding.symbols[root].scope) >= 0; }
      if (kept) { symbols.push(sid); types.push(this.narrowedTypes[at]); }
    }
    this.narrowedSymbols = symbols; this.narrowedTypes = types;
  }
  forgetSymbol(sid: number): void {
    let symbols: number[] = []; let types: string[] = [];
    for (let at: number = 0; at < this.narrowedSymbols.length; at = at + 1) if (this.narrowedSymbols[at] != sid) { symbols.push(this.narrowedSymbols[at]); types.push(this.narrowedTypes[at]); }
    this.narrowedSymbols = symbols; this.narrowedTypes = types;
  }
  // Olvida lo que un trozo de código ya comprobado (o por comprobar) puede haber cambiado.
  invalidate(module: number, id: number): void {
    if (id < 0 || this.narrowedSymbols.length == 0) return; const n: rc<AstNode> = this.node(module,id);
    if (isCallableNodeKind(n.kind) || n.kind == NodeKind.ClassDeclaration) return;
    if ([NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression].includes(n.kind)) this.forgetCalled(module,id);
    if (n.kind == NodeKind.AwaitExpression) this.forgetCalled(module,-1);
    if ([NodeKind.AssignmentExpression,NodeKind.CompoundAssignmentExpression,NodeKind.UpdateExpression].includes(n.kind)) {
      const target: number = bindingChild(n,EdgeRole.Target); this.forgetAssigned(module,target); if (target >= 0 && this.kindOf(module,target) == NodeKind.IdentifierExpression) this.forgetSymbol(this.reference(module,target));
    }
    for (const edge of n.edges) this.invalidate(module,edge.node);
  }
  // Una flecha puede ejecutarse más tarde: solo conserva lo de variables que nunca se reasignan.
  enterClosure(kind: NodeKind): void {
    let symbols: number[] = []; let types: string[] = []; if (!this.assignmentsReady) this.indexAssignments();
    if (kind == NodeKind.ArrowFunctionExpression) for (let at: number = 0; at < this.narrowedSymbols.length; at = at + 1) {
      const sid: number = this.narrowedSymbols[at];
      if (sid >= 0 && this.binding.symbols[sid].module >= 0 && (this.isConstant(sid) || (this.functionScope(this.binding.symbols[sid].scope) >= 0 && !this.assigned.has(sid)))) { symbols.push(sid); types.push(this.narrowedTypes[at]); }
    }
    this.narrowedSymbols = symbols; this.narrowedTypes = types;
  }
  // Con --ref-objects, como TypeScript: tras x = valor, x tiene el tipo de lo asignado.
  assignedType(declared: string, value: string): string {
    if (!this.sharing || value == "undefined" || value.startsWith("!") || genericBase(value) == "Optional" || genericBase(declared) != "Optional") return declared;
    const inner: string = genericArguments(declared)[0]; return splitTypes(inner,"|").includes(value) ? value : inner;
  }
  latestType(symbols: constRef<number[]>, types: constRef<string[]>, sid: number): string { for (let at: number = symbols.length - 1; at >= 0; at = at - 1) if (symbols[at] == sid) return types[at]; return ""; }
  // Lo que las dos ramas de un if dejan igual de estrechado vale después: if (!x) { x = nuevo; }.
  joinBranches(a: constRef<number[]>, aTypes: constRef<string[]>, b: constRef<number[]>, bTypes: constRef<string[]>): void {
    let done: number[] = [];
    for (const sid of a) if (!done.includes(sid)) { done.push(sid); const left: string = this.latestType(a,aTypes,sid); if (left != "" && left != "!never" && left == this.latestType(b,bTypes,sid)) { this.narrowedSymbols.push(sid); this.narrowedTypes.push(left); } }
  }
  afterIf(module: number, condition: number, yes: number, no: number): void {
    if (this.leaves(module,yes) && !this.leaves(module,no)) { this.narrowCondition(module,condition,false); this.invalidate(module,no); return; }
    if (this.leaves(module,no) && !this.leaves(module,yes)) { this.narrowCondition(module,condition,true); this.invalidate(module,yes); return; }
    this.invalidate(module,yes); this.invalidate(module,no);
  }
  // x ?? y, x?.z o x === undefined con x ya comprobado: sobra, pero no es un error. Vale el tipo
  // con el que se declaró x, si es opcional.
  optionalOperand(module: number, id: number, found: string): string {
    if (genericBase(memoryValue(found)) == "Optional" || found == "!error" || this.narrowedSymbols.length == 0) return found;
    let sid: number = -1; if (this.kindOf(module,id) == NodeKind.IdentifierExpression) sid = this.reference(module,id);
    else { const route: string = this.accessPath(module,id); if (route.indexOf(".",0) >= 0) sid = this.pathSymbol(route,this.ownedRoot(module,id)); }
    if (sid == -1 || !this.narrowedSymbols.includes(sid)) return found;
    const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
    this.forgetSymbol(sid); this.result.files[module].states[id] = 0; let declared: string = this.expression(module,id,""); this.narrowedSymbols = symbols; this.narrowedTypes = types;
    if (genericBase(memoryValue(declared)) != "Optional") { this.result.files[module].states[id] = 0; declared = this.expression(module,id,""); } return declared;
  }
  // a || b cierta (o a && b falsa): se cumple a, o no se cumple a y sí b. Queda lo que vale en los dos casos.
  // Animal | Dog es Animal: el objeto es el mismo y su clase va con él.
  widestObjects(parts: string[]): string[] {
    let result: string[] = [];
    for (let at: number = 0; at < parts.length; at = at + 1) {
      let covered: boolean = false; if (this.objectType(parts[at])) for (let k: number = 0; k < parts.length; k = k + 1) if (k != at && !covered && this.objectType(parts[k]) && this.compatible(parts[at],parts[k]) && (k < at || !this.compatible(parts[k],parts[at]))) covered = true;
      if (!covered) result.push(parts[at]);
    }
    return result;
  }
  narrowEither(module: number, left: number, right: number, truth: boolean): void {
    const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
    this.narrowCondition(module,left,truth); const firstSymbols: number[] = this.narrowedSymbols; const firstTypes: string[] = this.narrowedTypes;
    this.narrowedSymbols = symbols; this.narrowedTypes = types; this.narrowCondition(module,left,!truth); this.narrowCondition(module,right,truth);
    const secondSymbols: number[] = this.narrowedSymbols; const secondTypes: string[] = this.narrowedTypes;
    let mergedSymbols: number[] = symbols; let mergedTypes: string[] = types; let done: number[] = [];
    for (let at: number = firstSymbols.length - 1; at >= symbols.length; at = at - 1) {
      const sid: number = firstSymbols[at]; if (done.includes(sid)) continue; done.push(sid);
      let other: string = ""; for (let k: number = secondSymbols.length - 1; k >= symbols.length && other == ""; k = k - 1) if (secondSymbols[k] == sid) other = secondTypes[k];
      if (other == "") continue; const first: string = firstTypes[at]; let joined: string = first;
      if (first == "!never") joined = other;
      else if (other != "!never" && other != first) {
        if (memoryMode(first) != memoryMode(other) || genericBase(first) == "Optional" || genericBase(other) == "Optional") continue;
        const mode: string = memoryMode(first); let parts: string[] = splitTypes(mode == "" ? first : memoryInner(first),"|"); for (const part of splitTypes(mode == "" ? other : memoryInner(other),"|")) if (!parts.includes(part)) parts.push(part);
        if (this.sharing) parts = this.widestObjects(parts);
        joined = joinTypes(parts,"|"); if (mode != "") joined = mode + "<" + joined + ">";
      }
      mergedSymbols.push(sid); mergedTypes.push(joined);
    }
    this.narrowedSymbols = mergedSymbols; this.narrowedTypes = mergedTypes;
  }
  // ¿La rama no sigue con lo que viene detrás? Como alwaysReturns, contando break y continue.
  leaves(module: number, id: number): boolean {
    if (id < 0) return false; const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.BreakStatement || n.kind == NodeKind.ContinueStatement) return true;
    if (n.kind == NodeKind.BlockStatement) { for (const edge of n.edges) if (edge.role == EdgeRole.Statements && this.leaves(module,edge.node)) return true; }
    if (n.kind == NodeKind.IfStatement) {
      const ct: string = this.result.files[module].types[id];
      if (ct == "!comptime-then") return this.leaves(module,bindingChild(n,EdgeRole.ThenBranch));
      if (ct == "!comptime-else") return this.leaves(module,bindingChild(n,EdgeRole.ElseBranch));
      return this.leaves(module,bindingChild(n,EdgeRole.ThenBranch)) && this.leaves(module,bindingChild(n,EdgeRole.ElseBranch));
    }
    return this.alwaysReturns(module,id);
  }
  // Un parámetro escrito como ref<T>.
  takesReference(module: number, id: number): boolean {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Params && this.attributeOf(module,edge.node,AttributeKind.Type).trim().startsWith("ref<")) return true;
    return false;
  }
  // ¿Puede esa llamada asignar una variable que recibe entera? En el cuerpo de un bucle aún no se sabe
  // a qué función llama: entonces se mira el nombre.
  callTakesReference(module: number, id: number): boolean {
    const known: string = this.result.files[module].signatures[id];
    if (known != "") { for (const param of functionParams(known)) if (memoryMode(param.startsWith("...") ? param.slice(3,param.length) : param) == "ref") return true; return false; }
    const n: rc<AstNode> = this.node(module,id); if (!this.assignmentsReady) this.indexAssignments();
    if (n.kind == NodeKind.MemberCallExpression) return this.referenceNames.has(n.get(AttributeKind.Method));
    if (n.kind == NodeKind.NewExpression) return this.referenceNames.has("constructor");
    const sid: number = this.reference(module,id); if (sid < 0) return true; const symbol: rc<BindingSymbol> = this.binding.symbols[sid];
    if (symbol.module < 0) return false; return symbol.kind != "FunctionDeclaration" || this.referenceNames.has(symbol.name);
  }
  // --- Uniones discriminadas (estatic_ts#497) ---
  // "string:ok" para el tipo literal "ok", igual que caseKey.
  literalKey(text: string): string {
    if (literalKind(text) != "number") return literalKind(text) + ":" + literalValue(text);
    const raw: string = literalValue(text); const negative: boolean = raw.startsWith("-"); const value = nativeNumericLiteral(negative ? raw.slice(1,raw.length) : raw);
    return "number:" + (negative && value.value != 0 ? "-" : "") + numberToString(value.value);
  }
  // Claves de un tipo formado solo por literales, un boolean o un enum; [] si no lo es.
  literalKeys(text: string): string[] {
    let keys: string[] = [];
    for (const written of splitTypes(genericBase(text) == "Optional" ? "" : text,"|")) {
      const part: string = memoryValue(written); if (part == "boolean") { keys.push("boolean:true"); keys.push("boolean:false"); continue; }
      if (literalType(part)) { keys.push(this.literalKey(part)); continue; }
      const owner: number = this.nominalSymbol(part); if (owner < 0 || this.binding.symbols[owner].kind != "EnumDeclaration") return [];
      const declaration: rc<BindingSymbol> = this.binding.symbols[owner];
      for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Members) { const key: string = this.caseKey(declaration.module,this.childOf(declaration.module,edge.node,EdgeRole.Value),[]); if (key == "") return []; keys.push(key); }
    }
    return keys;
  }
  // Lo que puede valer ese campo en una alternativa; [] si no sirve para distinguirla.
  discriminantKeys(part: string, name: string): string[] {
    const member: number = this.memberSymbol(part,name); if (member < 0) return [];
    const s: rc<BindingSymbol> = this.binding.symbols[member]; if (!["ClassField","InterfaceField","Parameter"].includes(s.kind)) return [];
    return this.literalKeys(this.instantiateMember(part,this.symbolType(member,s.module,s.node)));
  }
  // Alternativas de `valueType` cuyo campo `name` vale (o no) una de esas claves.
  discriminated(valueType: string, name: string, keys: string[], truth: boolean): string {
    const mode: string = memoryMode(valueType);
    if (mode == "ref" || mode == "constRef") { const inner: string = this.discriminated(memoryInner(valueType),name,keys,truth); return inner == "!never" ? inner : mode + "<" + inner + ">"; }
    let parts: string[] = [];
    for (const alternative of splitTypes(valueType,"|")) {
      const owner: number = this.nominalSymbol(memoryValue(alternative));
      if (owner < 0) { parts.push(alternative); continue; }
      if (this.binding.symbols[owner].kind != "UnionDeclaration") {
        const own: string[] = this.discriminantKeys(alternative,name); let some: boolean = own.length == 0; let all: boolean = own.length > 0;
        for (const key of own) if (keys.includes(key)) some = true; else all = false;
        if (truth ? some : !all) parts.push(alternative); continue;
      }
      const declaration = this.binding.symbols[owner]; const base: string = genericBase(alternative) == "variant" ? genericArguments(alternative)[0] : alternative;
      const current: string = genericBase(alternative) == "variant" ? genericArguments(alternative)[1] : "";
      for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Variants && (current == "" || current == numberToString(edge.node))) {
        const variant: rc<AstNode> = this.node(declaration.module,edge.node); const discriminator: number = bindingChild(variant,EdgeRole.Discriminator); let value: string = "";
        if (name == "kind") value = "string:" + variant.get(AttributeKind.Name);
        if (discriminator >= 0) { const d: rc<AstNode> = this.node(declaration.module,discriminator); if (d.get(AttributeKind.Field) == name) value = d.get(AttributeKind.LiteralType) + ":" + d.get(AttributeKind.Value); }
        if (value == "") { parts.push(alternative); break; }
        if (keys.includes(value) == truth) parts.push("variant<" + base + "," + numberToString(edge.node) + ">");
      }
    }
    return parts.length == 0 ? "!never" : joinTypes(parts,"|");
  }
  // x.campo (o a.b.campo) vale, o no, una de esas claves: estrecha x (o a.b).
  narrowMember(module: number, id: number, keys: string[], truth: boolean): void {
    const access: rc<AstNode> = this.node(module,id); if (access.kind != NodeKind.MemberExpression) return;
    const object: number = bindingChild(access,EdgeRole.Object); let sid: number = -1; let valueType: string = "";
    if (this.kindOf(module,object) == NodeKind.IdentifierExpression) { sid = this.reference(module,object); if (sid < 0) return; valueType = this.flowType(sid,module,id); }
    else {
      const route: string = this.accessPath(module,object); if (route.indexOf(".",0) < 0) return;
      sid = this.pathSymbol(route,this.ownedRoot(module,object)); valueType = this.narrowedPath(module,object); if (valueType == "") valueType = this.result.files[module].types[object];
    }
    if (access.get(AttributeKind.Optional) == "true") { if (!truth || genericBase(valueType) != "Optional") return; valueType = genericArguments(valueType)[0]; }
    if (genericBase(valueType) == "Optional" || (splitTypes(memoryValue(valueType),"|").length < 2 && !this.unionType(valueType))) return;
    const narrowed: string = this.discriminated(valueType,access.get(AttributeKind.Member),keys,truth);
    if (narrowed != valueType || access.get(AttributeKind.Optional) == "true") { this.narrowedSymbols.push(sid); this.narrowedTypes.push(narrowed); }
  }
  // ¿El cuerpo de un case acaba ahí, sin seguir en el siguiente?
  endsClause(module: number, clause: number): boolean {
    for (const edge of this.node(module,clause).edges) if (edge.role == EdgeRole.Body) {
      let last: number = edge.node; while (this.kindOf(module,last) == NodeKind.BlockStatement) { let inner: number = -1; for (const item of this.node(module,last).edges) if (item.role == EdgeRole.Statements) inner = item.node; if (inner < 0) break; last = inner; }
      if ([NodeKind.BreakStatement,NodeKind.ContinueStatement].includes(this.kindOf(module,last)) || this.alwaysReturns(module,edge.node)) return true;
    }
    return false;
  }
  // Estrecha para el cuerpo de una cláusula: sus etiquetas y las de las anteriores que caen en ella.
  // Se llama con las etiquetas de todo el switch ya comprobadas.
  narrowClause(module: number, id: number, clause: number): void {
    const n: rc<AstNode> = this.node(module,id); const subject: number = bindingChild(n,EdgeRole.Discriminant); if (this.kindOf(module,subject) != NodeKind.MemberExpression) return;
    let keys: string[] = []; let others: string[] = []; let fallback: boolean = false; let found: boolean = false;
    for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) {
      let labels: string[] = []; for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Labels) labels.push(this.caseKey(module,item.node,[]));
      if (labels.includes("")) return;
      if (!found) { for (const key of labels) keys.push(key); if (this.kindOf(module,edge.node) == NodeKind.DefaultClause) fallback = true; }
      if (edge.node == clause) found = true; else if (!found && this.endsClause(module,edge.node)) { for (const key of keys) others.push(key); keys = []; fallback = false; }
      if (found && edge.node != clause) for (const key of labels) others.push(key);
    }
    if (!fallback) { this.narrowMember(module,subject,keys,true); return; }
    // En default vale todo lo que no tenga su propio case.
    this.narrowMember(module,subject,others,false);
  }
  // switch sobre un T | undefined o un T | null: qué vacíos puede tener según su tipo escrito. Sin saberlo, los dos.
  possibleAbsent(module: number, subject: number): string[] {
    let words: string[] = []; const named: boolean = [NodeKind.IdentifierExpression,NodeKind.MemberExpression].includes(this.kindOf(module,subject));
    if (named) for (const word of ["null","undefined"]) if (this.declaredAbsent(module,subject,word)) words.push(word); if (words.length == 0) words = ["null","undefined"]; return words;
  }
  // En un case con valor, y en default si null y undefined tienen su case, la variable tiene valor.
  narrowAbsent(module: number, id: number, clause: number): void {
    const n: rc<AstNode> = this.node(module,id); const subject: number = bindingChild(n,EdgeRole.Discriminant); if (genericBase(memoryValue(this.result.files[module].types[subject])) != "Optional") return;
    let own: string[] = []; let all: string[] = []; let fallback: boolean = false; let found: boolean = false;
    for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) {
      if (!found && edge.node != clause && this.endsClause(module,edge.node)) { own = []; fallback = false; for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Labels) all.push(this.caseKey(module,item.node,[])); continue; }
      for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Labels) { const key: string = this.caseKey(module,item.node,[]); all.push(key); if (!found) own.push(key); }
      if (!found && this.kindOf(module,edge.node) == NodeKind.DefaultClause) fallback = true; if (edge.node == clause) found = true;
    }
    if (own.includes("absent:null") || own.includes("absent:undefined")) return;
    if (fallback) for (const word of this.possibleAbsent(module,subject)) if (!all.includes("absent:" + word)) return;
    this.narrowPresent(module,subject);
  }
  // Deja apuntado si un switch sin default cubre todos los casos.
  switchCoverage(module: number, id: number, valueType: string): void {
    const optional: boolean = genericBase(memoryValue(valueType)) == "Optional"; const domain: string[] = this.literalKeys(optional ? genericArguments(memoryValue(valueType))[0] : memoryValue(valueType)); let labels: string[] = []; let total: boolean = domain.length > 0;
    if (optional && total) for (const word of this.possibleAbsent(module,this.childOf(module,id,EdgeRole.Discriminant))) domain.push("absent:" + word);
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Clauses) for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Labels) labels.push(this.caseKey(module,item.node,[]));
    for (const key of domain) if (!labels.includes(key)) total = false;
    if (total) this.result.files[module].matchCoverage[id] = "total";
  }
  unionType(text: string): boolean { const owner: number = this.nominalSymbol(memoryValue(text)); return owner >= 0 && this.binding.symbols[owner].kind == "UnionDeclaration"; }
  hasDefault(module: number, id: number): boolean { for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Clauses && this.kindOf(module,edge.node) == NodeKind.DefaultClause) return true; return false; }
  // Lo que se sabe después del switch: si todos los case salen de la función, no era ninguno de ellos.
  afterSwitch(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); let leaves: boolean = !this.hasDefault(module,id); let keys: string[] = [];
    for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) {
      let returns: boolean = false; let body: boolean = false;
      for (const item of this.node(module,edge.node).edges) {
        if (item.role == EdgeRole.Labels) keys.push(this.caseKey(module,item.node,[]));
        if (item.role == EdgeRole.Body) { body = true; if (this.containsBreak(module,item.node)) leaves = false; if (this.alwaysReturns(module,item.node)) returns = true; }
      }
      if (body && !returns) leaves = false;
    }
    if (leaves && !keys.includes("")) this.narrowMember(module,bindingChild(n,EdgeRole.Discriminant),keys,false);
    for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) this.invalidate(module,edge.node);
  }
  undefinedLiteral(module: number, id: number): boolean {
    if (id < 0) return false; const n: rc<AstNode> = this.node(module,id);
    if (n.kind != NodeKind.IdentifierExpression || !["undefined","null"].includes(n.get(AttributeKind.Name))) return false;
    const sid: number = this.reference(module,id); return sid >= 0 && (this.binding.symbols[sid].module) < 0;
  }
  // x !== undefined no dice que un T | null | undefined tenga valor (puede ser null), ni x !== null que lo
  // tenga un T | undefined: con uno de los dos escrito en su tipo, la comparación con el otro no estrecha.
  // Descartados los dos, uno tras otro, sí: cada uno se apunta como una ruta más de la variable.
  otherAbsent(module: number, comparison: number, subject: number, empty: number, present: boolean): boolean {
    if (!this.nulls || this.attributeOf(module,comparison,AttributeKind.Form) == "loose") return false; const compared: string = this.attributeOf(module,empty,AttributeKind.Name); const other: string = compared == "null" ? "undefined" : "null";
    if (!this.declaredAbsent(module,subject,other)) return false; if (!present) return true;
    const route: string = this.accessPath(module,subject); if (route == "") return true;
    const root: number = this.kindOf(module,subject) == NodeKind.IdentifierExpression ? this.reference(module,subject) : this.ownedRoot(module,subject);
    const discarded: number = this.pathSymbol(route + ".#" + other,root); const mark: number = this.pathSymbol(route + ".#" + compared,root);
    if (this.narrowedSymbols.includes(discarded)) return false; this.narrowedSymbols.push(mark); this.narrowedTypes.push("!never"); return true;
  }
  declaredAbsent(module: number, subject: number, word: string): boolean {
    const sid: number = this.kindOf(module,subject) == NodeKind.MemberExpression ? this.result.files[module].members[subject] : this.reference(module,subject);
    return this.writtenAbsent(sid,word);
  }
  // type K = "a" | null, y k: K.
  aliasAbsent(module: number, node: number, name: string, word: string, depth: number): boolean {
    if (depth > 8 || name == "" || !(name.charCodeAt(0) >= 65 && name.charCodeAt(0) <= 90)) return false; const open: number = name.indexOf("<",0); const sid: number = this.origin(this.lookup(this.binding.files[module].nodeScopes[node],open < 0 ? name : name.slice(0,open),true));
    if (sid < 0 || this.binding.symbols[sid].kind != "TypeAliasDeclaration") return false; const alias: rc<BindingSymbol> = this.binding.symbols[sid];
    for (const part of splitTypes(this.attributeOf(alias.module,alias.node,AttributeKind.Type),"|")) if (part.trim() == word || this.aliasAbsent(alias.module,alias.node,part.trim(),word,depth + 1)) return true;
    return false;
  }
  writtenAbsent(sid: number, word: string): boolean {
    if (sid < 0 || this.binding.symbols[sid].module < 0 || this.binding.symbols[sid].node < 0) return false;
    const declaration: rc<AstNode> = this.node(this.binding.symbols[sid].module,this.binding.symbols[sid].node);
    if (word == "undefined" && declaration.get(AttributeKind.Optional) == "true") return true;
    for (const part of splitTypes(declaration.get(declaration.kind == NodeKind.VariableDeclaration ? AttributeKind.DeclaredType : AttributeKind.Type),"|")) if (part.trim() == word || this.aliasAbsent(this.binding.symbols[sid].module,this.binding.symbols[sid].node,part.trim(),word,0)) return true;
    return false;
  }
  // #235: "@sid" de un parámetro de tipo declarado <const T> (Readonly en su nodo).
  constTypeParameter(text: string): boolean {
    const sid: number = parameterToken(text,this.binding.symbols.length); if (sid < 0) return false;
    const s: rc<BindingSymbol> = this.binding.symbols[sid];
    return s.node >= 0 && s.kind == "TypeParameter" && this.node(s.module,s.node).get(AttributeKind.Readonly) == "true";
  }
  // El tipo exacto de un literal: "a", 1, true o una tupla de ellos ("" si no lo es).
  exactLiteralType(module: number, id: number): string {
    const kind: string = this.nodeLiteralKind(module,id);
    if (kind != "") {
      const val: string = this.nodeLiteralValue(module,id);
      return val == "" ? "" : literalTypeText(kind,val);
    }
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.ArrayLiteralExpression) {
      let parts: string[] = [];
      for (const edge of n.edges) if (edge.role == EdgeRole.Elements) { const part: string = this.exactLiteralType(module,edge.node); if (part == "") return ""; parts.push(part); }
      return parts.length == 0 ? "" : "[" + parts.join(",") + "]";
    }
    return "";
  }
  // #231: f(v) con `function f(x: …): x is T` estrecha v a T (o a lo que no es T en la rama falsa).
  narrowPredicate(module: number, id: number, truth: boolean, assertion: boolean = false): void {
    const n: rc<AstNode> = this.node(module,id);
    const fsid: number = this.reference(module,id); if (fsid < 0 || fsid >= this.binding.symbols.length) return;
    const fs: rc<BindingSymbol> = this.binding.symbols[fsid]; if (fs.node < 0) return; let declared: number = fs.node;
    // const esRojo = (s: string): s is Rojo => …
    if (fs.kind == "VariableDeclaration" && this.attributeOf(fs.module,fs.node,AttributeKind.Mutable) != "true") declared = this.childOf(fs.module,fs.node,EdgeRole.Initializer); if (declared < 0 || ![NodeKind.FunctionDeclaration,NodeKind.ArrowFunctionExpression].includes(this.kindOf(fs.module,declared))) return;
    const declaration: rc<AstNode> = this.node(fs.module,declared); const predicate: string = declaration.get(AttributeKind.ReturnType);
    if (genericBase(predicate) != (assertion ? "$assert" : "$pred") || genericArguments(predicate).length != 2) return;
    const param: string = genericArguments(predicate)[0]; const name: string = param.slice(7,param.length-1);
    let index: number = -1; let at: number = 0;
    for (const edge of declaration.edges) if (edge.role == EdgeRole.Params) { if (this.node(fs.module,edge.node).get(AttributeKind.Name) == name) index = at; at = at + 1; }
    if (index < 0) return;
    let args: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (index >= args.length || this.kindOf(module,args[index]) != NodeKind.IdentifierExpression) return;
    const sid: number = this.reference(module,args[index]); if (sid < 0) return;
    const target: string = this.annotation(fs.module,declared,genericArguments(predicate)[1]); if (target.startsWith("!")) return;
    let current: string = this.flowType(sid,module,id); let absent: boolean = false;
    if (genericBase(memoryValue(current)) == "Optional") { current = genericArguments(memoryValue(current))[0]; absent = true; }
    if (looseType(memoryValue(current))) { if (truth) { this.narrowedSymbols.push(sid); this.narrowedTypes.push(target); } return; }
    let parts: string[] = [];
    // De un string, si es "a" | "b" pasa a serlo; si no lo es, sigue siendo un string.
    if (this.sharing && primitiveType(memoryValue(current)) && literalType(target)) { if (truth) { this.narrowedSymbols.push(sid); this.narrowedTypes.push(target); } return; }
    for (const alternative of splitTypes(current,"|")) if (this.compatible(memoryValue(alternative),target) == truth) parts.push(alternative);
    if (truth && parts.length == 0) parts.push(target);
    let narrowed: string = parts.length == 0 ? "!never" : joinTypes(parts,"|");
    if (!truth && absent && parts.length > 0) narrowed = "Optional<" + narrowed + ">";
    this.narrowedSymbols.push(sid); this.narrowedTypes.push(narrowed);
  }
  // ¿Se usa solo para llegar a un campo o un método suyo?
  receiverPosition(module: number, id: number): boolean {
    const parent: number = this.binding.files[module].parents[id]; if (parent < 0) return false; const n: rc<AstNode> = this.node(module,parent);
    return [NodeKind.MemberExpression,NodeKind.MemberCallExpression,NodeKind.IndexExpression].includes(n.kind) && bindingChild(n,EdgeRole.Object) == id;
  }
  // Una condición: cualquier valor vale, con las reglas de JavaScript (0, "", NaN y undefined son
  // falsos). Un && o un || pregunta por cada lado; `value` pide su tipo como valor.
  truth(module: number, id: number, value: boolean = false): string {
    const n: rc<AstNode> = this.node(module,id); if (id < 0) return "boolean";
    if (!value && n.kind == NodeKind.BinaryExpression && ["&&","||"].includes(n.get(AttributeKind.Operator))) this.truthNodes.add(numberToString(module) + ":" + numberToString(id));
    const found: string = this.expression(module,id,""); const plain: string = memoryValue(found);
    if (plain == "void" || plain == "undefined" || plain == "JsonValue" || plain.startsWith("@") || plain.startsWith("class:") || plain == "namespace") this.report(module,id,"Un valor de tipo '" + this.displayType(plain) + "' no sirve como condición");
    return found;
  }
  // Lo que puede quedar de un valor cuando es falso: "" si nunca lo es (objetos, arrays, funciones).
  falsyType(text: string): string {
    const plain: string = memoryValue(text); let parts: string[] = []; if (looseType(plain)) return plain;
    if (genericBase(plain) == "Optional") { const inner: string = this.falsyType(genericArguments(plain)[0]); return inner == "" ? "undefined" : "Optional<" + inner + ">"; }
    for (const part of splitTypes(plain,"|")) {
      const owner: number = this.nominalSymbol(part);
      if (literalType(part)) { if (!this.truthyLiteral(part)) parts.push(part); }
      else if (primitiveType(part) || part == "bigint" || (owner >= 0 && this.binding.symbols[owner].kind == "EnumDeclaration")) parts.push(part);
    }
    return joinTypes(parts,"|");
  }
  truthyType(text: string): string {
    const plain: string = memoryValue(text); if (genericBase(plain) == "Optional") return this.truthyType(genericArguments(plain)[0]);
    let parts: string[] = []; for (const part of splitTypes(plain,"|")) if (!literalType(part) || this.truthyLiteral(part)) parts.push(part);
    return parts.length == 0 ? plain : joinTypes(parts,"|");
  }
  truthyLiteral(text: string): boolean { const value: string = literalValue(text); return literalKind(text) == "string" ? value != "" : literalKind(text) == "boolean" ? value == "true" : nativeNumericLiteral(value.startsWith("-") ? value.slice(1,value.length) : value).value != 0; }
  // Tipo que admite los dos: uno de ellos si basta, o su unión; Optional si alguno puede faltar.
  eitherType(first: string, second: string): string {
    let a: string = memoryValue(first); let b: string = memoryValue(second); let absent: boolean = false; if (this.dynamics) { if (a == "any" || b == "any") return "any"; if (looseType(a) || looseType(b)) return "unknown"; }
    if (genericBase(a) == "Optional") { a = genericArguments(a)[0]; absent = true; } if (genericBase(b) == "Optional") { b = genericArguments(b)[0]; absent = true; }
    if (a == "undefined") { a = ""; absent = true; } if (b == "undefined") { b = ""; absent = true; }
    let joined: string = a;
    if (a == "" || a == b) joined = b; else if (b == "") joined = a;
    else if (literalType(b) && literalKind(b) == a && splitTypes(a,"|").length == 1) joined = a; else if (literalType(a) && literalKind(a) == b) joined = b;
    else if (numericType(a) && numericType(b)) joined = nativeBinaryPromotion(a,b,"+");
    else { let parts: string[] = splitTypes(a,"|"); for (const part of splitTypes(b,"|")) if (!parts.includes(part)) parts.push(part); joined = joinTypes(parts,"|"); }
    if (absent && joined == "") return "undefined"; return absent ? this.optionalOf(joined) : joined;
  }
  // if (x) con x: T | undefined: dentro es T. También la base de una cadena: if (a?.b) → a está.
  narrowPresent(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id);
    if ((n.kind == NodeKind.MemberExpression || n.kind == NodeKind.MemberCallExpression) && n.get(AttributeKind.Optional) == "true") {
      const object: number = bindingChild(n,EdgeRole.Object); this.narrowPresent(module,object); const base: string = this.accessPath(module,object); const whole: string = this.result.files[module].types[id];
      // Y a.b, escrito ya sin ?., también está.
      if (n.kind == NodeKind.MemberExpression && base != "" && genericBase(whole) == "Optional") { this.narrowedSymbols.push(this.pathSymbol(base + "." + n.get(AttributeKind.Member),this.ownedRoot(module,id))); this.narrowedTypes.push(genericArguments(whole)[0]); }
      return;
    }
    let sid: number = -1; let current: string = "";
    if (n.kind == NodeKind.IdentifierExpression) { sid = this.reference(module,id); if (sid < 0) return; current = this.flowType(sid,module,id); }
    else if (n.kind == NodeKind.MemberExpression) {
      const route: string = this.accessPath(module,id); if (route.indexOf(".",0) < 0) return;
      sid = this.pathSymbol(route,this.ownedRoot(module,id)); current = this.narrowedPath(module,id); if (current == "") current = this.result.files[module].types[id];
    }
    if (sid == -1 || genericBase(memoryValue(current)) != "Optional") return;
    this.narrowedSymbols.push(sid); this.narrowedTypes.push(genericArguments(memoryValue(current))[0]);
  }
  narrowCondition(module: number, id: number, truth: boolean): void {
    if (id < 0) return; const n: rc<AstNode> = this.node(module,id);
    if (this.dynamics && this.narrowDynamic(module,id,truth)) return;
    if (truth && [NodeKind.IdentifierExpression,NodeKind.MemberExpression,NodeKind.MemberCallExpression].includes(n.kind)) this.narrowPresent(module,id);
    if (n.kind == NodeKind.CallExpression) { this.narrowPredicate(module,id,truth); return; }
    // Array.isArray(x): de las alternativas de x, las que son listas.
    if (n.kind == NodeKind.MemberCallExpression && n.get(AttributeKind.Method) == "isArray") {
      let operand: number = bindingChild(n,EdgeRole.Args); if (operand >= 0 && this.kindOf(module,operand) == NodeKind.UnaryExpression && this.attributeOf(module,operand,AttributeKind.Operator) == "value!") operand = this.childOf(module,operand,EdgeRole.Operand); if (operand < 0 || this.kindOf(module,operand) != NodeKind.IdentifierExpression) return; const sid: number = this.reference(module,operand); const known: string = this.flowType(sid,module,id); const empty: boolean = genericBase(known) == "Optional";
      let parts: string[] = []; for (const part of splitTypes(empty ? genericArguments(known)[0] : known,"|")) { const value: string = memoryValue(part); if ((value.endsWith("[]") || semanticTuple(value)) == truth) parts.push(part); }
      if (sid >= 0 && parts.length > 0) { this.narrowedSymbols.push(sid); this.narrowedTypes.push(empty && !truth ? this.optionalOf(joinTypes(parts,"|")) : joinTypes(parts,"|")); } return;
    }
    if (n.kind == NodeKind.UnaryExpression && n.get(AttributeKind.Operator) == "!") { this.narrowCondition(module,bindingChild(n,EdgeRole.Operand),!truth); return; }
    if (n.kind == NodeKind.BinaryExpression && ((n.get(AttributeKind.Operator) == "&&" && truth) || (n.get(AttributeKind.Operator) == "||" && !truth))) { this.narrowCondition(module,bindingChild(n,EdgeRole.Left),truth); this.narrowCondition(module,bindingChild(n,EdgeRole.Right),truth); return; }
    if (n.kind == NodeKind.BinaryExpression && ["&&","||"].includes(n.get(AttributeKind.Operator))) { this.narrowEither(module,bindingChild(n,EdgeRole.Left),bindingChild(n,EdgeRole.Right),truth); return; }
    if (n.kind == NodeKind.BinaryExpression && n.get(AttributeKind.Operator) == "instanceof") {
      const source: number = bindingChild(n,EdgeRole.Left); if (this.kindOf(module,source) != NodeKind.IdentifierExpression) return;
      const sid: number = this.reference(module,source); const receiver: string = this.result.files[module].types[bindingChild(n,EdgeRole.Right)]; const target: string = receiver.slice(6,receiver.length); const nominal: number = this.nominalSymbol(target);
      let parts: string[] = [];
      let known: string = this.flowType(sid,module,id);
      // x: Animal | undefined: si es un Dog, está; si no, sigue pudiendo faltar.
      if (this.sharing && genericBase(known) == "Optional" && nominal >= 0) { if (!truth) return; known = genericArguments(known)[0]; }
      for (const part of splitTypes(known,"|")) { const value: string = memoryValue(part); const matches: boolean = value == target || (target == "number" && numericType(value)) || (nominal >= 0 && (this.nominalSymbol(value) == nominal || (this.hierarchy && this.derives(value,nominal))));
        // De una interfaz se pasa a la clase; si no lo es, sigue siendo la interfaz. instanceof Error es siempre cierto.
        if (!matches && value != "" && this.dynamicInterface(target) && this.compatible(value,target)) { if (truth) parts.push(part); }
        else if (!matches && nominal >= 0 && (this.remembersClass(value) || (this.hierarchy && this.nominalSymbol(value) >= 0 && this.derives(target,this.nominalSymbol(value)))) && this.compatible(target,value)) parts.push(!truth ? part : sharedType(part) ? memoryMode(part) + "<" + target + ">" : target);
        else if (matches == truth) parts.push(part); }
      this.narrowedSymbols.push(sid); this.narrowedTypes.push(parts.length == 0 ? "!never" : joinTypes(parts,"|")); return;
    }
    if (n.kind == NodeKind.BinaryExpression && ["==","!=","===","!=="].includes(n.get(AttributeKind.Operator))) {
      // x != undefined: dentro de la rama, x es T (no Optional<T>).
      const left: number = bindingChild(n,EdgeRole.Left); const right: number = bindingChild(n,EdgeRole.Right);
      const leftUndefined: boolean = this.undefinedLiteral(module,left); const rightUndefined: boolean = this.undefinedLiteral(module,right);
      if (leftUndefined != rightUndefined) {
        const subject: number = leftUndefined ? right : left; if (this.otherAbsent(module,id,subject,leftUndefined ? left : right,(n.get(AttributeKind.Operator) == "!=" || n.get(AttributeKind.Operator) == "!==") == truth)) return;
        if (this.kindOf(module,subject) == NodeKind.MemberExpression) {
          // #213: x.cause !== undefined estrecha la ruta completa x.cause.
          const route: string = this.accessPath(module,subject); if (route.indexOf(".",0) < 0) return;
          let currentPath: string = this.narrowedPath(module,subject); if (currentPath == "") currentPath = this.result.files[module].types[subject];
          if (genericBase(memoryValue(currentPath)) != "Optional") return;
          const presentPath: boolean = (n.get(AttributeKind.Operator) == "!=" || n.get(AttributeKind.Operator) == "!==") == truth;
          if (presentPath) { this.narrowedSymbols.push(this.pathSymbol(route,this.ownedRoot(module,subject))); this.narrowedTypes.push(genericArguments(memoryValue(currentPath))[0]); }
          return;
        }
        if (this.kindOf(module,subject) != NodeKind.IdentifierExpression) return;
        const sid: number = this.reference(module,subject); const current: string = this.flowType(sid,module,id);
        if (genericBase(memoryValue(current)) != "Optional") return;
        const present: boolean = (n.get(AttributeKind.Operator) == "!=" || n.get(AttributeKind.Operator) == "!==") == truth;
        if (present) { this.narrowedSymbols.push(sid); this.narrowedTypes.push(genericArguments(memoryValue(current))[0]); }
        return;
      }
      let query: number = bindingChild(n,EdgeRole.Left); let literal: number = bindingChild(n,EdgeRole.Right);
      if (this.kindOf(module,query) != NodeKind.UnaryExpression) { query = bindingChild(n,EdgeRole.Right); literal = bindingChild(n,EdgeRole.Left); }
      const op: rc<AstNode> = this.node(module,query); const tag: rc<AstNode> = this.node(module,literal);
      if (op.kind == NodeKind.UnaryExpression && op.get(AttributeKind.Operator) == "typeof" && tag.kind == NodeKind.LiteralExpression && tag.get(AttributeKind.LiteralType) == "string") {
        const operand: number = bindingChild(op,EdgeRole.Operand);
        if (this.kindOf(module,operand) == NodeKind.IdentifierExpression) {
          const sid: number = this.reference(module,operand); let parts: string[] = [];
          const match: boolean = n.get(AttributeKind.Operator) == "!=" || n.get(AttributeKind.Operator) == "!==" ? !truth : truth;
          const whole: string = this.flowType(sid,module,id);
          if (genericBase(whole) == "Optional") {
            // T | undefined: undefined es una alternativa más.
            for (const alternative of splitTypes(genericArguments(whole)[0],"|")) { const value: string = memoryValue(alternative); const kind: string = functionClose(value) >= 0 ? "function" : numericType(value) ? "number" : ["string","boolean"].includes(value) ? value : "object"; if ((kind == tag.get(AttributeKind.Value)) == match) parts.push(alternative); }
            if (parts.length == 0) return; this.narrowedSymbols.push(sid); this.narrowedTypes.push((tag.get(AttributeKind.Value) == "undefined") == match ? this.optionalOf(joinTypes(parts,"|")) : joinTypes(parts,"|")); return;
          }
          for (const alternative of splitTypes(this.flowType(sid,module,id),"|")) {
            const value: string = memoryValue(alternative); const kind: string = functionClose(value) >= 0 ? "function" : numericType(value) ? "number" : ["string","boolean","void"].includes(value) ? (value == "void" ? "undefined" : value) : "object";
            if ((kind == tag.get(AttributeKind.Value)) == match) parts.push(alternative);
          }
          this.narrowedSymbols.push(sid); this.narrowedTypes.push(parts.length == 0 ? "!never" : joinTypes(parts,"|")); return;
        }
      }
    }
    let member: number = id; let key: string = "boolean:true";
    if (n.kind == NodeKind.BinaryExpression && ["==","!=","===","!=="].includes(n.get(AttributeKind.Operator))) {
      member = bindingChild(n,EdgeRole.Left); let literal: number = bindingChild(n,EdgeRole.Right); key = this.caseKey(module,literal,[]);
      if (this.kindOf(module,member) != NodeKind.MemberExpression || key == "") { member = bindingChild(n,EdgeRole.Right); literal = bindingChild(n,EdgeRole.Left); key = this.caseKey(module,literal,[]); }
      if (n.get(AttributeKind.Operator) == "!=" || n.get(AttributeKind.Operator) == "!==") truth = !truth;
    }
    if (key != "") this.narrowMember(module,member,[key],truth);
  }
  nominalSymbol(text: string): number {
    if (genericBase(text) == "variant") return this.nominalSymbol(genericArguments(text)[0]);
    const sid: number = canonicalSymbol(text); return sid < this.binding.symbols.length ? sid : -1;
  }
  genericParameters(sid: number): number[] {
    let result: number[] = []; const s = this.binding.symbols[sid]; if ((s.module) < 0) return result;
    for (const e of this.node(s.module,s.node).edges) if (e.role == EdgeRole.TypeParameters) result.push(e.node); return result;
  }
  instantiateMember(receiver: string, text: string): string {
    // Lo heredado habla de los parámetros de tipo del padre.
    const base: string = text.indexOf("@",0) >= 0 ? this.parentClass(receiver) : ""; return this.ownSubstitution(receiver,base == "" ? text : this.instantiateMember(base,text));
  }
  ownSubstitution(receiver: string, text: string): string {
    const value: string = receiver.startsWith("class:") ? receiver.slice(6,receiver.length) : memoryValue(receiver);
    const sid: number = this.nominalSymbol(value); const open: number = value.indexOf("<",0);
    if (sid < 0 || open < 0) return this.settleKeys(text);
    const s = this.binding.symbols[sid]; const params: number[] = this.genericParameters(sid); const args: string[] = splitTypes(value.slice(open+1,value.length-1),",");
    let from: string[] = []; for (let i: number = 0; i < params.length; i = i + 1) from.push("@" + numberToString(this.binding.files[s.module].declarations[params[i]]));
    return this.settleKeys(replaceTypesSimultaneous(text, from, args));
  }
  // T[K] y keyof T con T y K ya conocidos: el tipo que son. Mientras no, se quedan como $at<T,K> y keyof<T>.
  settleKeys(text: string): string {
    if (!this.result.keyed) return text;
    for (const word of ["keyof<","$at<"]) {
      let at: number = text.lastIndexOf(word);
      while (at >= 0) {
        const open: number = at + word.length; let depth: number = 1; let end: number = open; while (end < text.length && depth > 0) { const c: string = text.charAt(end); if (c == "<") depth = depth + 1; else if (c == ">" && text.charAt(end - 1) != "=") depth = depth - 1; end = end + 1; }
        const inner: string = text.slice(open,end - 1);
        if (!this.unboundParameter(inner) && !inner.includes("!")) {
          const parts: string[] = splitTypes(inner,","); let found: string = word == "keyof<" ? this.keyofType(0,this.graph.modules[0].cached.result.ast.root,parts[0]) : this.indexedType(0,this.graph.modules[0].cached.result.ast.root,parts[0],parts[1]);
          if (text.charAt(end) == "[") found = semanticArray(found).slice(0,semanticArray(found).length - 2); text = text.slice(0,at) + found + text.slice(end,text.length);
        }
        at = at > 0 ? text.slice(0,at).lastIndexOf(word) : -1;
      }
    }
    return text;
  }
  // K extends keyof T, o de una unión de literales: el argumento "id" es exactamente "id".
  keyParameter(text: string): boolean {
    const sid: number = parameterToken(text,this.binding.symbols.length); if (sid < 0 || this.binding.symbols[sid].node < 0 || this.binding.symbols[sid].kind != "TypeParameter") return false;
    return this.node(this.binding.symbols[sid].module,this.binding.symbols[sid].node).get(AttributeKind.Constraint).startsWith("keyof<");
  }
  instantiateType(module: number, id: number, sid: number, inputs: string[]): string {
    const s = this.binding.symbols[sid]; const parameters: number[] = this.genericParameters(sid); let values: string[] = inputs;
    if (values.length > parameters.length) { this.report(module,id,"Demasiados argumentos de tipo"); return "!error"; }
    let paramTokens: string[] = [];
    for (let i: number = 0; i < parameters.length; i = i + 1) paramTokens.push("@" + numberToString(this.binding.files[s.module].declarations[parameters[i]]));
    for (let i: number = 0; i < parameters.length; i = i + 1) {
      const parameter: rc<AstNode> = this.node(s.module,parameters[i]);
      if (parameter.get(AttributeKind.Variadic) == "true") { this.report(module,id,"Los packs de tipos sólo se admiten en funciones"); return "!error"; }
      if (i >= values.length || values[i] == "") {
        if (parameter.get(AttributeKind.Default) == "") { this.report(module,id,"Falta un argumento de tipo para '" + parameter.get(AttributeKind.Name) + "'"); return "!error"; }
        const value: string = replaceTypesSimultaneous(this.annotation(s.module,parameters[i],parameter.get(AttributeKind.Default)), paramTokens.slice(0, i), values.slice(0, i));
        if (i >= values.length) values.push(value); else values[i] = value;
      }
      if (parameter.get(AttributeKind.Constraint) != "") {
        const constraint: string = replaceTypesSimultaneous(this.annotation(s.module,parameters[i],parameter.get(AttributeKind.Constraint)), paramTokens.slice(0, i + 1), values.slice(0, i + 1));
        if (!this.compatible(values[i],constraint)) this.report(module,id,"El argumento no satisface la restricción genérica");
      }
    }
    if (s.kind == "TypeAliasDeclaration") {
      // #227: un alias con un tipo condicional se evalúa con los argumentos ya puestos.
      const raw: string = this.node(s.module,s.node).get(AttributeKind.Type);
      if (raw.startsWith("$mapped<")) { this.report(module,id,"Este uso del mapped type '" + s.name + "' no se pudo expandir: el argumento tiene que ser un tipo con nombre"); return "!error"; }
      if (raw.indexOf("$cond<",0) >= 0 || raw.indexOf("$dcond<",0) >= 0 || raw.indexOf("$tpl<",0) >= 0 || raw.indexOf("Uppercase<",0) >= 0 || raw.indexOf("Lowercase<",0) >= 0 || raw.indexOf("Capitalize<",0) >= 0 || raw.indexOf("Uncapitalize<",0) >= 0 || raw.indexOf("...",0) >= 0) {
        const mark: number = this.conditionFrom.length;
        for (let i: number = 0; i < parameters.length; i = i + 1) { this.conditionFrom.push(paramTokens[i]); this.conditionTo.push(values[i]); }
        const evaluated: string = this.annotation(s.module,s.node,raw);
        this.conditionFrom = this.conditionFrom.slice(0,mark); this.conditionTo = this.conditionTo.slice(0,mark);
        return replaceTypesSimultaneous(evaluated, paramTokens, values);
      }
      return replaceTypesSimultaneous(this.symbolType(sid,module,id), paramTokens, values);
    }
    return this.nominal(sid) + (values.length == 0 ? "" : "<" + values.join(",") + ">");
  }
  annotation(module: number, id: number, input: string): string {
    if ((this.depth) > 128) { this.report(module,id,"Límite de resolución de tipos excedido"); return "!error"; }
    this.depth = this.depth + 1; let result: string = this.annotationInner(module, id, input.trim()); this.depth = this.depth - 1;
    if (this.graph.modules[module].refObjects) result = this.sharedAnnotation(module,id,result); return this.dynamics && dynamicType(result) ? this.plainDynamic(module,id,result) : result;
  }
  // any | X es any; unknown | X, unknown; y un Record cuyos valores no son dinámicos, el de siempre.
  plainDynamic(module: number, id: number, text: string): string {
    if (memoryMode(text) == "readonly") return memoryInner(text); if (genericBase(text) == "$dict") return text;
    let found: string = ""; const inner: string = genericBase(text) == "Optional" ? genericArguments(text)[0] : text; for (const part of splitTypes(inner,"|")) { if (part == "any") return "any"; if (part == "unknown") found = "unknown"; } if (found != "") return found;
    for (const part of splitTypes(inner,"&")) if (part == "any") return "any"; return text;
  }
  // Con --ref-objects todo objeto se comparte ya: rc<T> es T. Un préstamo o un dueño único no tienen sentido.
  sharedAnnotation(module: number, id: number, text: string): string {
    const mode: string = memoryMode(text); if (mode == "" || mode == "readonly") return text;
    if (mode == "rc" || mode == "constRc") return memoryInner(text);
    this.report(module,id,"E4211: Con --ref-objects los objetos ya se comparten: no se usa '" + mode + "<T>'" + catalogArg("modo",mode)); return "!error";
  }
  // #227: C extends P ? X : Y. Distributivo (C era un parámetro del alias): se evalúa
  // por cada miembro de la unión (T | undefined incluye undefined) y se juntan los
  // resultados; una rama `never` no aporta nada.
  conditionalType(module: number, id: number, distributive: boolean, args: string[]): string {
    const check: string = this.bound(this.annotation(module,id,args[0])); if (check.startsWith("!")) return check;
    // Con un parámetro de tipo sin argumento (la declaración del alias) se deja sin evaluar.
    if (this.unboundParameter(check)) return (distributive ? "$dcond<" : "$cond<") + args.join(",") + ">";
    let members: string[] = [check];
    if (distributive) {
      members = []; let inner: string = check; let absent: boolean = false;
      if (genericBase(check) == "Optional") { inner = genericArguments(check)[0]; absent = true; }
      for (const member of splitTypes(inner,"|")) members.push(member);
      if (absent) members.push("undefined");
    }
    let out: string[] = []; let absent: boolean = false;
    for (const member of members) {
      let names: string[] = []; let values: string[] = [];
      let branch: string = this.matchPattern(module,id,args[1],member,names,values) ? args[2] : args[3];
      branch = replaceTypesSimultaneous(branch, names, values);
      if (branch.trim() == "never") continue;
      if (branch.trim() == "undefined") { absent = true; continue; }
      const value: string = this.bound(this.annotation(module,id,branch)); if (value.startsWith("!")) return value;
      for (const part of splitTypes(genericBase(value) == "Optional" ? genericArguments(value)[0] : value,"|")) if (!out.includes(part)) out.push(part);
      if (genericBase(value) == "Optional") absent = true;
    }
    if (out.length == 0) { this.report(module,id,"El tipo condicional da never (ninguna rama deja un tipo)"); return "!error"; }
    return absent ? "Optional<" + joinTypes(out,"|") + ">" : joinTypes(out,"|");
  }
  // Los argumentos del alias condicional que se está instanciando.
  bound(text: string): string { let result: string = text; for (let at: number = this.conditionFrom.length - 1; at >= 0; at = at - 1) result = replaceType(result,this.conditionFrom[at],this.conditionTo[at]); return result; }
  unboundParameter(text: string): boolean {
    for (let at: number = 0; at + 1 < text.length; at = at + 1) if (text.charCodeAt(at) == 64) { const next: number = text.charCodeAt(at + 1); if (next >= 48 && next <= 57) return true; }
    return false;
  }
  // #228: ¿encaja `actual` (ya resuelto) en el patrón sin resolver? Cada `infer U`
  // ($infer$U$) captura la parte correspondiente en names/values.
  matchPattern(module: number, id: number, input: string, actual: string, names: ref<string[]>, values: ref<string[]>): boolean {
    const pattern: string = ungroupElement(input.trim());
    if (pattern.startsWith("$infer$") && pattern.endsWith("$") && pattern.indexOf("$",7) == pattern.length - 1) {
      for (let at: number = 0; at < names.length; at = at + 1) if (names[at] == pattern) return values[at] == actual;
      names.push(pattern); values.push(actual); return true;
    }
    if (pattern.indexOf("$infer$",0) < 0) {
      if (pattern == "undefined" || pattern == "null") return actual == "undefined";
      if (actual == "undefined") return false;
      const expected: string = this.bound(this.annotation(module,id,pattern)); if (expected.startsWith("!")) return false;
      return this.compatible(actual,expected);
    }
    if (actual == "undefined") return false;
    const value: string = memoryValue(actual);
    if (functionClose(pattern) >= 0) {
      if (functionClose(value) < 0) return false;
      const want: string[] = functionParams(pattern); const have: string[] = functionParams(value);
      if (want.length != have.length) return false;
      for (let at: number = 0; at < want.length; at = at + 1) if (!this.matchPattern(module,id,want[at],have[at],names,values)) return false;
      return this.matchPattern(module,id,functionReturn(pattern),functionReturn(value),names,values);
    }
    if (pattern.endsWith("[]")) return value.endsWith("[]") && this.matchPattern(module,id,semanticElement(pattern),semanticElement(value),names,values);
    if (semanticTuple(pattern)) {
      if (!semanticTuple(value)) return false;
      const want: string[] = splitTypes(pattern.slice(1,pattern.length-1),","); const have: string[] = splitTypes(value.slice(1,value.length-1),",");
      if (want.length != have.length) return false;
      for (let at: number = 0; at < want.length; at = at + 1) if (!this.matchPattern(module,id,want[at],have[at],names,values)) return false;
      return true;
    }
    if (genericBase(pattern) != "") {
      let base: string = genericBase(pattern); if (base == "Array") base = "";
      const want: string[] = genericArguments(pattern);
      if (base == "" ) return want.length == 1 && value.endsWith("[]") && this.matchPattern(module,id,want[0],semanticElement(value),names,values);
      if (genericBase(value) != base) return false;
      const have: string[] = genericArguments(value); if (want.length != have.length) return false;
      for (let at: number = 0; at < want.length; at = at + 1) if (!this.matchPattern(module,id,want[at],have[at],names,values)) return false;
      return true;
    }
    return false;
  }
  // #230: `a${T}b`: con todas las partes literales, la unión de las combinaciones
  // (como mucho 256); si alguna parte es string o number sin literal, es string.
  templateType(module: number, id: number, parts: string[]): string {
    let combos: string[] = [""];
    for (const part of parts) {
      const value: string = this.bound(this.annotation(module,id,part)); if (value.startsWith("!")) return value;
      if (this.unboundParameter(value)) return "string";
      let options: string[] = [];
      for (const member of splitTypes(value,"|")) {
        const piece: string = member.trim();
        if (literalType(piece)) options.push(literalValue(piece));
        else if (piece == "string" || piece == "boolean" || numericType(piece)) return "string";
        else { this.report(module,id,"Un template literal type solo admite string, number, boolean y sus literales, no '" + this.displayType(piece) + "'"); return "!error"; }
      }
      let next: string[] = [];
      for (const prefix of combos) for (const option of options) next.push(prefix + option);
      if (next.length > 256) { this.report(module,id,"El template literal type da más de 256 combinaciones"); return "!error"; }
      combos = next;
    }
    let result: string[] = []; for (const combo of combos) { const literal: string = literalTypeText("string",combo); if (!result.includes(literal)) result.push(literal); }
    return joinTypes(result,"|");
  }
  // #230: Uppercase/Lowercase/Capitalize/Uncapitalize sobre literales de string.
  casedType(module: number, id: number, name: string, args: string[]): string {
    if (args.length != 1) { this.report(module,id,name + " recibe 1 argumento de tipo"); return "!error"; }
    const value: string = this.bound(this.annotation(module,id,args[0])); if (value.startsWith("!")) return value;
    if (value == "string" || this.unboundParameter(value)) return "string";
    let result: string[] = [];
    for (const member of splitTypes(value,"|")) {
      const piece: string = member.trim();
      if (!literalType(piece) || literalKind(piece) != "string") { this.report(module,id,name + " requiere string o literales de string, no '" + this.displayType(piece) + "'"); return "!error"; }
      const text: string = literalValue(piece); let cased: string = text;
      if (name == "Uppercase") cased = text.toUpperCase(); else if (name == "Lowercase") cased = text.toLowerCase();
      else if (text.length > 0) cased = (name == "Capitalize" ? text.slice(0,1).toUpperCase() : text.slice(0,1).toLowerCase()) + text.slice(1,text.length);
      const literal: string = literalTypeText("string",cased); if (!result.includes(literal)) result.push(literal);
    }
    return joinTypes(result,"|");
  }
  // #229: Exclude/Extract filtran una unión, NonNullable quita el undefined,
  // ReturnType/Parameters miran una firma y Awaited desenvuelve Promise.
  utilityType(module: number, id: number, name: string, args: string[]): string {
    const count: number = name == "Exclude" || name == "Extract" ? 2 : 1;
    if (args.length != count) { this.report(module,id,name + " recibe " + numberToString(count) + " argumento(s) de tipo"); return "!error"; }
    const input: string = this.annotation(module,id,args[0]); if (input.startsWith("!")) return input;
    if (name == "Exclude" || name == "Extract") {
      const filter: string = this.annotation(module,id,args[1]); if (filter.startsWith("!")) return filter;
      let kept: string[] = [];
      for (const member of splitTypes(input,"|")) if (this.compatible(member,filter) == (name == "Extract")) kept.push(member);
      if (kept.length == 0) { this.report(module,id,name + "<" + this.displayType(input) + ", " + this.displayType(filter) + "> no deja ningún tipo (sería never)"); return "!error"; }
      return joinTypes(kept,"|");
    }
    if (name == "NonNullable") return genericBase(input) == "Optional" ? genericArguments(input)[0] : input;
    if (name == "Awaited") { let value: string = input; while (genericBase(value) == "Promise") value = genericArguments(value)[0]; return value; }
    const signature: string = memoryValue(input);
    if (functionClose(signature) < 0) { this.report(module,id,name + " requiere el tipo de una función, no '" + this.displayType(input) + "'\nayuda: con una función declarada, usa " + name + "<typeof f>"); return "!error"; }
    if (name == "ReturnType") return functionReturn(signature);
    return "[" + functionParams(signature).join(",") + "]";
  }
  // #224: keyof T es la unión de los nombres (literales de string) de los miembros de T.
  keyofType(module: number, id: number, input: string): string {
    if (input.startsWith("!")) return input;
    const value: string = memoryValue(input); if (value.startsWith("@")) { this.result.keyed = true; return "keyof<" + value + ">"; }
    if (genericBase(value) == "Map") return genericArguments(value)[0];
    const sid: number = this.nominalSymbol(value);
    if (sid < 0 || !["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[sid].kind)) { this.report(module,id,"keyof requiere una clase, una interfaz, un tipo objeto o un Record, no '" + this.displayType(value) + "'"); return "!error"; }
    const s: rc<BindingSymbol> = this.binding.symbols[sid]; let keys: string[] = [];
    for (const member of this.scopeMembers(s.module,s.node)) {
      const m: rc<BindingSymbol> = this.binding.symbols[member];
      if (!["ClassField","InterfaceField","ClassMethod","InterfaceMethod"].includes(m.kind) || m.name == "constructor") continue;
      if (this.node(m.module,m.node).get(AttributeKind.IsStatic) == "true") continue;
      const key: string = literalTypeText("string",m.name); if (!keys.includes(key)) keys.push(key);
    }
    if (keys.length == 0) { this.report(module,id,"keyof de un tipo sin miembros: '" + this.displayType(value) + "'"); return "!error"; }
    return joinTypes(keys,"|");
  }
  // El "[" del último acceso X[...] (respetando corchetes anidados dentro de la clave).
  indexOpen(text: string): number {
    let depth: number = 0;
    for (let at: number = text.length - 1; at >= 0; at = at - 1) {
      const code: number = text.charCodeAt(at);
      if (code == 93) depth = depth + 1;
      else if (code == 91) { depth = depth - 1; if (depth == 0) return at; }
    }
    return text.lastIndexOf("[");
  }
  // X[clave] es un acceso por índice (no un array fijo X[3] / X[N]) si la clave es un tipo.
  indexedKey(module: number, id: number, raw: string): boolean {
    if (raw == "" || nativeIntegerText(raw) != "") return false;
    if (literalType(raw) || genericBase(raw) == "keyof" || splitTypes(raw,"|").length > 1 || raw == "number" || raw == "string") return true;
    const sid: number = this.lookup(this.binding.files[module].nodeScopes[id],raw,true);
    return sid >= 0 && ["TypeAliasDeclaration","TypeParameter"].includes(this.binding.symbols[sid].kind);
  }
  // #225: T["campo"], T[keyof T], T[number]: el tipo del campo o del elemento; con una unión de claves, la unión.
  indexedType(module: number, id: number, base: string, key: string): string {
    if (base.startsWith("!")) return base; if (key.startsWith("!")) return key;
    // (A | B)["tipo"]: lo que puede valer en cualquiera de las alternativas.
    const sides: string[] = splitTypes(memoryValue(base),"|"); if (sides.length > 1 && !literalType(base)) { let all: string[] = []; for (const side of sides) for (const part of splitTypes(this.indexedType(module,id,side,key),"|")) if (!all.includes(part)) all.push(part); return joinTypes(all,"|"); }
    const value: string = memoryValue(base); let parts: string[] = []; if (value.startsWith("@") || key.startsWith("@") || key.startsWith("keyof<")) { this.result.keyed = true; return "$at<" + value + "," + key + ">"; }
    for (const raw of splitTypes(key,"|")) {
      const part: string = raw.trim(); let found: string = "";
      if (part == "number" && value.endsWith("[]")) found = semanticElement(value);
      else if (part == "number" && fixedArraySize(value) >= 0) found = fixedArrayElement(value);
      else if (part == "number" && semanticTuple(value)) found = joinTypes(splitTypes(value.slice(1,value.length-1),","),"|");
      else if (genericBase(value) == "Map" && this.compatible(part,genericArguments(value)[0])) found = genericArguments(value)[1];
      else if (literalType(part) && literalKind(part) == "string") {
        const member: number = this.memberSymbol(value,literalValue(part));
        if (member >= 0 && ["ClassField","InterfaceField","ClassMethod","InterfaceMethod"].includes(this.binding.symbols[member].kind)) found = this.instantiateMember(value,this.symbolType(member,module,id));
        if (found != "" && this.binding.symbols[member].kind.endsWith("Field") && this.node(this.binding.symbols[member].module,this.binding.symbols[member].node).get(AttributeKind.Optional) == "true" && genericBase(found) != "Optional") found = "Optional<" + found + ">";
      }
      if (found == "") { this.report(module,id,"'" + this.displayType(value) + "' no tiene la clave '" + this.displayType(part) + "'"); return "!error"; }
      if (!parts.includes(found)) parts.push(found);
    }
    return joinTypes(parts,"|");
  }
  // La clase en la que está ese ámbito, con sus parámetros de tipo.
  ownType(module: number, scope: number): string {
    while (scope >= 0 && this.binding.scopes[scope].kind != "ClassDeclaration") scope = this.binding.scopes[scope].parent; if (scope < 0) return "";
    const owner: number = this.binding.files[module].declarations[this.binding.scopes[scope].node]; let inputs: string[] = [];
    for (const p of this.genericParameters(owner)) inputs.push("@" + numberToString(this.binding.files[module].declarations[p])); return this.nominal(owner) + (inputs.length > 0 ? "<" + inputs.join(",") + ">" : "");
  }
  annotationInner(module: number, id: number, text: string): string {
    if (text == "") return "";
    // "a" | "b" | null: los literales van juntos, y lo vacío fuera.
    if (literalType(text)) { const words: string[] = splitTypes(text,"|"); let kept: string[] = []; for (const word of words) if (word.trim() != "null" && word.trim() != "undefined") kept.push(word); if (kept.length < words.length) return "Optional<" + this.annotation(module,id,joinTypes(kept,"|")) + ">"; }
    if (text == "this" && this.graph.modules[module].refObjects) { const own: string = this.ownType(module,this.binding.files[module].nodeScopes[id]); if (own != "") return own; }
    const grouped: string = ungroupElement(text); if (grouped != text) return this.annotation(module,id,grouped);
    if (literalType(text)) {
      const kind: string = literalKind(text); const value: string = literalValue(text);
      if (kind != "string" && kind != "number" && kind != "boolean") { this.report(module,id,"Un literal de tipo debe ser de tipo string, number o boolean"); return "!error"; }
      if (text.indexOf("=", 5) < 0 || (value == "" && kind != "string")) { this.report(module,id,"Un literal de tipo necesita un valor"); return "!error"; }
      return text;
    }
    if (primitiveType(text)) return text;
    if (this.dynamics) {
      if (text == "any" || text == "unknown") return text; if (text == "object") return "$obj";
      if (genericBase(text) == "$dict") { const value: string = this.annotation(module,id,genericArguments(text).join(",")); return value.startsWith("!") ? value : dynamicType(value) || dynamicMention(value) ? "$dict<" + value + ">" : "Map<string," + value + ">"; }
    }
    const mode: string = memoryMode(text);
    if (mode != "") {
      const args: string[] = splitTypes(memoryInner(text),",");
      if (args.length != 1) { this.report(module,id,"El modificador de memoria necesita un tipo"); return "!error"; }
      return mode + "<" + this.annotation(module,id,args[0]) + ">";
    }
    const close: number = functionClose(text);
    if (close >= 0) {
      let params: string[] = []; for (const p of functionParams(text)) params.push(p.startsWith("...") ? "..." + this.annotation(module,id,p.slice(3,p.length)) : this.annotation(module,id,p));
      return "(" + params.join(",") + ")=>" + this.annotation(module,id,functionReturn(text));
    }
    if (text == "null") { this.report(module,id,"'null' solo como parte de un tipo: T | null"); return "!error"; }
    if (text == "undefined") { this.report(module,id,"'undefined' solo como parte de un tipo: T | undefined\nayuda: escribe por ejemplo 'number | undefined'"); return "!error"; }
    const unions: string[] = splitTypes(text,"|");
    if (unions.length > 1) {
      // T | undefined es Optional<T> (std::optional en C++): sin valor especial.
      let present: string[] = []; let absent: boolean = false;
      for (const p of unions) { if (p.trim() == "undefined" || p.trim() == "null") absent = true; else present.push(p); }
      if (absent) { if (present.length == 0) { this.report(module,id,"Un tipo no puede ser solo undefined"); return "!error"; } return "Optional<" + this.annotation(module,id,joinTypes(present,"|")) + ">"; }
      let parts: string[] = [];
      for (const p of unions) parts.push(this.annotation(module,id,p));
      // (…) => void | Promise<void>: una función async; a una flecha que no lo es se le pone (asyncArrow).
      if (this.graph.modules[module].refObjects && parts.length == 2 && parts.includes("void") && parts.includes("Promise<void>")) return "Promise<void>";
      return joinTypes(parts,"|");
    }
    const intersection: string[] = splitTypes(text,"&");
    if (intersection.length > 1) {
      let parts: string[] = []; for (const p of intersection) {
        const part: string = this.annotation(module,id,p); const sid: number = this.nominalSymbol(part);
        if (sid < 0 || !["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[sid].kind)) this.report(module,id,"Una intersección requiere contratos de clase o interfaz");
        parts.push(part);
      } return joinTypes(parts,"&");
    }
    if (text.endsWith("[]")) return semanticArray(this.annotation(module,id,semanticElement(text)));
    if (semanticTuple(text)) {
      let parts: string[] = [];
      for (const p of splitTypes(text.slice(1,text.length-1),",")) {
        const element: string = p.trim();
        if (!element.startsWith("...")) { parts.push(this.annotation(module,id,element)); continue; }
        // #233: [...A, ...B] con A y B tuplas: sus elementos, en orden.
        const spread: string = this.bound(this.annotation(module,id,element.slice(3,element.length))); if (spread.startsWith("!")) return spread;
        if (this.unboundParameter(spread)) { parts.push("..." + spread); continue; }
        // #233: la cola ...T[] (solo al final): [string, ...number[]].
        if (memoryValue(spread).endsWith("[]") && p == splitTypes(text.slice(1,text.length-1),",")[splitTypes(text.slice(1,text.length-1),",").length-1]) { parts.push("..." + memoryValue(spread)); continue; }
        if (!semanticTuple(memoryValue(spread))) { this.report(module,id,"Una tupla solo puede expandir otra tupla (...[A, B]) o terminar en un resto ...T[]"); return "!error"; }
        const inner: string = memoryValue(spread); for (const item of splitTypes(inner.slice(1,inner.length-1),",")) parts.push(item.trim());
      }
      return "[" + parts.join(",") + "]";
    }
    if (text.startsWith("Array<") && text.endsWith(">")) return semanticArray(this.annotation(module,id,text.slice(6,text.length-1)));
    if (genericBase(text) == "keyof" && genericArguments(text).length == 1) return this.keyofType(module,id,this.annotation(module,id,genericArguments(text)[0]));
    if (["Exclude","Extract","NonNullable","ReturnType","Parameters","Awaited"].includes(genericBase(text))) return this.utilityType(module,id,genericBase(text),genericArguments(text));
    if (genericBase(text) == "$tpl") return this.templateType(module,id,genericArguments(text));
    // #240: Iterable<T>, IterableIterator<T>, Iterator<T> y Generator<T, R, N> son el Generator<T> del runtime.
    // #240: AsyncIterable<T>, AsyncIterableIterator<T>, AsyncIterator<T> y AsyncGenerator<T, R, N> son el AsyncGenerator<T> del runtime.
    if (["AsyncGenerator","AsyncIterable","AsyncIterableIterator","AsyncIterator"].includes(genericBase(text)) && genericArguments(text).length >= 1) {
      const args: string[] = genericArguments(text);
      if (args.length > 1 && this.annotation(module,id,args[1]) != "void") { this.report(module,id,"AsyncGenerator<T, R, N> solo admite R = void"); return "!error"; }
      const element: string = this.annotation(module,id,args[0]); if (element.startsWith("!")) return element;
      // #240: N (lo que recibe yield de next(v)); se omite si es void.
      const sent: string = args.length > 2 ? this.annotation(module,id,args[2]) : "void"; if (sent.startsWith("!")) return sent;
      return sent == "void" || sent == "undefined" ? "AsyncGenerator<" + element + ">" : "AsyncGenerator<" + element + "," + sent + ">";
    }
    if (["Generator","Iterable","IterableIterator","Iterator"].includes(genericBase(text)) && genericArguments(text).length >= 1) {
      const args: string[] = genericArguments(text);
      if (args.length > 1 && this.annotation(module,id,args[1]) != "void") { this.report(module,id,"Generator<T, R, N> solo admite R = void (el valor de return de un generador no se usa)"); return "!error"; }
      const element: string = this.annotation(module,id,args[0]); if (element.startsWith("!")) return element;
      // #240: N (lo que recibe yield de next(v)); se omite si es void.
      const sent: string = args.length > 2 ? this.annotation(module,id,args[2]) : "void"; if (sent.startsWith("!")) return sent;
      return sent == "void" || sent == "undefined" ? "Generator<" + element + ">" : "Generator<" + element + "," + sent + ">";
    }
    // #231: una función con `x is T` devuelve boolean; el estrechamiento lo hace narrowCondition.
    if ((genericBase(text) == "$pred" || genericBase(text) == "$assert") && genericArguments(text).length == 2) { const target: string = this.annotation(module,id,genericArguments(text)[1]); return target.startsWith("!") ? target : genericBase(text) == "$pred" ? "boolean" : "void"; }
    if (["Uppercase","Lowercase","Capitalize","Uncapitalize"].includes(genericBase(text))) return this.casedType(module,id,genericBase(text),genericArguments(text));
    if ((genericBase(text) == "$cond" || genericBase(text) == "$dcond") && genericArguments(text).length == 4) return this.conditionalType(module,id,genericBase(text) == "$dcond",genericArguments(text));
    if (text == "never") return "never";
    // #226: el cuerpo de un alias genérico con mapped type; cada uso lo expande antes de enlazar.
    if (genericBase(text) == "$mapped") return text;
    if (text.endsWith("]") && text.lastIndexOf("[") > 0) {
      const open: number = this.indexOpen(text); const raw: string = text.slice(open+1,text.length-1);
      if (this.indexedKey(module,id,raw)) return this.indexedType(module,id,this.annotation(module,id,text.slice(0,open)),this.annotation(module,id,raw));
      let extent: string = nativeIntegerText(raw);
      if (extent == "") {
        let sid: number = this.lookup(this.binding.files[module].nodeScopes[id],raw,false); let seen: number[] = [];
        while (sid >= 0 && !seen.includes(sid)) {
          seen.push(sid); const s = this.binding.symbols[sid];
          if ((s.module) < 0 || s.kind != "VariableDeclaration") break;
          const declaration: rc<AstNode> = this.node(s.module,s.node); if (declaration.get(AttributeKind.Mutable) == "true") break;
          const init: number = bindingChild(declaration,EdgeRole.Initializer); if (init < 0) break;
          const value: rc<AstNode> = this.node(s.module,init);
          if (value.kind == NodeKind.LiteralExpression && value.get(AttributeKind.LiteralType) == "number") { extent = nativeIntegerText(value.get(AttributeKind.Raw)); break; }
          if (value.kind == NodeKind.IdentifierExpression) sid = this.origin(this.reference(s.module,init)); else sid = -1;
        }
      }
      const size = nativeNumericLiteral(extent);
      if (extent == "" || !size.valid || size.value <= 0 || size.value > 2147483647) { this.report(module,id,"Tamaño de array fijo fuera de rango; requiere constante entera positiva hasta 2147483647"); return "!error"; }
      const element: string = this.annotation(module,id,text.slice(0,open));
      if (element == "void") this.report(module,id,"Un array fijo no puede contener void");
      return semanticFixedArray(element,size.value);
    }
    if (text.startsWith("$typeof$")) return this.queryType(module,id,text.slice(8,text.length));
    // Campo de Partial/Pick/Omit/Required<X> ($fieldof$campo$X): el tipo del campo en X.
    if (text.startsWith("$fieldof$") || text.startsWith("$fieldreq$")) {
      const required: boolean = text.startsWith("$fieldreq$"); const tail: string = text.slice(required ? 10 : 9,text.length); const split: number = tail.indexOf("$",0);
      const base: string = this.annotation(module,id,tail.slice(split+1,tail.length)); if (base.startsWith("!")) return base;
      const member: number = this.memberSymbol(base,tail.slice(0,split));
      if (member < 0) { this.report(module,id,"El tipo '" + this.displayType(base) + "' no tiene el campo '" + tail.slice(0,split) + "'"); return "!error"; }
      const fieldType: string = this.instantiateMember(base,this.symbolType(member,this.binding.symbols[member].module,this.binding.symbols[member].node));
      if (required && genericBase(fieldType) == "Optional") return genericArguments(fieldType)[0];
      return fieldType;
    }
    // Método heredado por una interfaz (interface A extends B): el tipo sale del método de B.
    if (text.startsWith("$paramof$") || text.startsWith("$returnof$")) {
      const input: boolean = text.startsWith("$paramof$"); let tail: string = text.slice(input ? 9 : 10,text.length); let position: number = 0;
      if (input) { const mark: number = tail.indexOf("$",0); for (let at: number = 0; at < mark; at = at + 1) position = position * 10 + tail.charCodeAt(at) - 48; tail = tail.slice(mark+1,tail.length); }
      const split: number = tail.indexOf("$",0); const base: string = this.annotation(module,id,tail.slice(split+1,tail.length)); if (base.startsWith("!")) return base;
      const member: number = this.memberSymbol(base,tail.slice(0,split)); if (member < 0) return "!error";
      const signature: string = this.instantiateMember(base,this.symbolType(member,this.binding.symbols[member].module,this.binding.symbols[member].node)); if (functionClose(signature) < 0) return "!error";
      if (!input) return functionReturn(signature); const params: string[] = functionParams(signature); if (position >= params.length) return "!error";
      const found: string = params[position].startsWith("...") ? params[position].slice(3,params[position].length) : params[position];
      return this.attributeOf(module,id,AttributeKind.Optional) == "true" && genericBase(found) == "Optional" ? genericArguments(found)[0] : found;
    }
    // #223: campo de la interfaz sintética de un literal sin tipo: el tipo de su valor.
    if (text.startsWith("$valueof$")) { let node: number = 0; for (let at: number = 9; at < text.length; at = at + 1) node = node * 10 + text.charCodeAt(at) - 48;
      // Un literal de objeto anidado no se comprueba aquí: lo hará su propio literal,
      // quizá con contexto (o se quedaría tipado sin él y en caché).
      if (this.kindOf(module,node) == NodeKind.ObjectLiteralExpression && this.childKey(module,node) && !this.resolveKeys(module,node)) return this.expression(module,node,"");
      if (this.kindOf(module,node) == NodeKind.ObjectLiteralExpression && this.attributeOf(module,node,AttributeKind.DeclaredType) != "") return this.annotation(module,node,this.attributeOf(module,node,AttributeKind.DeclaredType));
      // { b: [] } sin más pistas: una lista de textos vacía.
      if (this.graph.modules[module].refObjects && this.kindOf(module,node) == NodeKind.ArrayLiteralExpression && this.node(module,node).edges.length == 0) return this.expression(module,node,"string[]");
      if (this.graph.modules[module].refObjects && this.undefinedLiteral(module,node)) { this.expression(module,node,"Optional<string>"); return "Optional<string>"; }
      let valueType: string = this.expression(module,node,"");
      // { title: s } con s: constRef<string> guarda una copia, no el préstamo (#503).
      if (borrowedType(valueType)) valueType = memoryInner(valueType); if (valueType == "undefined" && this.graph.modules[module].anyValues) valueType = "any";
      return literalType(valueType) ? literalKind(valueType) : valueType; }
    const generic: number = text.indexOf("<",0);
    if (generic > 0 && text.endsWith(">")) {
      const sid: number = this.qualifiedType(module,id,text.slice(0,generic));
      if (sid >= 0 && ["ClassDeclaration","InterfaceDeclaration","TypeAliasDeclaration","UnionDeclaration"].includes(this.binding.symbols[sid].kind)) {
        let inputs: string[] = []; for (const raw of splitTypes(text.slice(generic+1,text.length-1),",")) inputs.push(this.annotation(module,id,raw));
        return this.instantiateType(module,id,sid,inputs);
      }
      if (sid >= 0 && this.binding.symbols[sid].kind == "builtin-type" && ["Optional","Result","Promise","Map","Set","weak","WeakMap","WeakSet","IteratorResult"].includes(this.binding.symbols[sid].name)) {
        const name: string = this.binding.symbols[sid].name; let inputs: string[] = [];
        for (const raw of splitTypes(text.slice(generic+1,text.length-1),",")) inputs.push(this.annotation(module,id,raw));
        if (name == "Result" && inputs.length == 1) inputs.push("string");
        const count: number = name == "Map" || name == "Result" || name == "WeakMap" ? 2 : 1;
        if (inputs.length != count) { this.report(module,id,"Aridad de tipo incorrecta para " + name); return "!error"; }
        return name + "<" + inputs.join(",") + ">";
      }
    }
    if (generic >= 0 || text.indexOf("[",0) >= 0) return this.unsupported(module,id,"tipo " + text);
    const sid: number = this.qualifiedType(module,id,text);
    if (sid < 0) { this.report(module,id,"No se pudo resolver el tipo '" + text + "'"); return "!error"; }
    const s: rc<BindingSymbol> = this.binding.symbols[sid];
    if (s.kind == "TypeParameter") return "@" + numberToString(sid);
    if (["ClassDeclaration","InterfaceDeclaration","TypeAliasDeclaration","UnionDeclaration"].includes(s.kind) && this.genericParameters(sid).length > 0) { let empty: string[] = []; return this.instantiateType(module,id,sid,empty); }
    if (s.kind == "TypeAliasDeclaration") return this.symbolType(sid,module,id);
    if (["ClassDeclaration","InterfaceDeclaration","EnumDeclaration","UnionDeclaration"].includes(s.kind)) { if (this.dynamics && s.kind == "InterfaceDeclaration") { const rest: number = this.memberSymbol(this.nominal(sid),"#resto"); if (rest >= 0 && dynamicType(this.symbolType(rest,module,id))) return "$dict<any>"; } this.adoptLiteral(sid); return this.nominal(sid); }
    if (s.kind == "builtin-type" && bytesType(s.name)) return s.name;
    if (s.kind == "builtin-type" && ["JsonValue","TcpListener","TcpConnection","TlsContext","TlsConnection","CancellationSource","CancellationToken","Request","Response","Server","HttpClientResponse","Timer","Console","ProcessReadable","ProcessWritable","ChildProcess"].includes(s.name)) return s.name;
    return this.unsupported(module,id,"tipo " + text);
  }
  // El miembro resuelto en `id` es un método `async` que no es `static`.
  asyncInstanceMethod(module: number, id: number): boolean {
    const sid: number = this.result.files[module].members[id];
    if (sid < 0 || sid >= this.binding.symbols.length) return false;
    const symbol: rc<BindingSymbol> = this.binding.symbols[sid];
    if (symbol.node < 0) return false;
    const declaration: rc<AstNode> = this.node(symbol.module,symbol.node);
    return declaration.kind == NodeKind.ClassMethod && declaration.get(AttributeKind.Async) == "true" && declaration.get(AttributeKind.IsStatic) != "true";
  }
  // El miembro resuelto en `id` es un método generador que no es `static` (o, visto por una interfaz, puede serlo).
  generatorMethod(module: number, id: number): boolean {
    const sid: number = this.result.files[module].members[id]; if (sid < 0 || sid >= this.binding.symbols.length || this.binding.symbols[sid].node < 0) return false;
    const symbol: rc<BindingSymbol> = this.binding.symbols[sid]; const declaration: rc<AstNode> = this.node(symbol.module,symbol.node);
    if (declaration.kind == NodeKind.ClassMethod) return declaration.get(AttributeKind.Generator) == "true" && declaration.get(AttributeKind.IsStatic) != "true";
    if (declaration.kind != NodeKind.InterfaceMethod) return false; const name: string = declaration.get(AttributeKind.Name);
    for (const other of this.binding.symbols) if (other.kind == "ClassMethod" && other.name == name && other.module >= 0 && other.node >= 0 && this.node(other.module,other.node).get(AttributeKind.Generator) == "true" && this.node(other.module,other.node).get(AttributeKind.IsStatic) != "true") return true;
    return false;
  }
  // Un generador guarda 'this' prestado: se recorre en la misma expresión, o desde una variable local
  // que solo se recorre. Así no puede vivir más que su objeto.
  generatorReceiver(module: number, id: number, called: boolean): void {
    const name: string = this.attributeOf(module,id,called ? AttributeKind.Method : AttributeKind.Member); const parent: number = this.binding.files[module].parents[id]; let safe: boolean = called && this.consumedGenerator(module,id);
    if (called && !safe && parent >= 0 && this.kindOf(module,parent) == NodeKind.VariableDeclaration && this.binding.files[module].declarations[parent] >= 0) {
      const sid: number = this.binding.files[module].declarations[parent]; const owner: number = this.callableOwner(module,parent); let root: number = this.childOf(module,id,EdgeRole.Object);
      while (this.kindOf(module,root) == NodeKind.MemberExpression) root = this.childOf(module,root,EdgeRole.Object);
      safe = this.kindOf(module,root) == NodeKind.IdentifierExpression;
      for (let at: number = 0; at < this.binding.files[module].valueTargets.length && safe; at = at + 1) if (at != parent && this.binding.files[module].valueTargets[at] == sid && (this.callableOwner(module,at) != owner || !this.consumedGenerator(module,at))) safe = false;
    }
    if (!safe) { this.report(module,id,"E4204: un método generador guarda 'this' prestado y hay que recorrerlo aquí mismo\nayuda: escribe 'for (const x of objeto." + name + "(...))', '[...objeto." + name + "(...)]' o 'yield* objeto." + name + "(...)', o usa un generador 'static' que reciba lo que necesita"); return; }
    if (!this.stableReceiver(module,this.childOf(module,id,EdgeRole.Object))) this.report(module,id,"E4204: el objeto de este generador está dentro de un array, un Map o un campo que puede vaciarse mientras se recorre\nayuda: guárdalo como rc<T>, que lo mantiene vivo");
  }
  callableOwner(module: number, id: number): number { let at: number = this.binding.files[module].parents[id]; while (at >= 0 && !isCallableNodeKind(this.kindOf(module,at))) at = this.binding.files[module].parents[at]; return at; }
  consumedGenerator(module: number, id: number): boolean {
    const parent: number = this.binding.files[module].parents[id]; if (parent < 0) return false; const n: rc<AstNode> = this.node(module,parent);
    if (n.kind == NodeKind.SpreadElement) return true; if (n.kind == NodeKind.ForOfStatement) return bindingChild(n,EdgeRole.Iterable) == id;
    if (n.kind == NodeKind.UnaryExpression) return n.get(AttributeKind.Operator) == "yield*";
    if (n.kind == NodeKind.NewExpression) return n.get(AttributeKind.ClassName).startsWith("Set") || n.get(AttributeKind.ClassName).startsWith("Map");
    if (n.kind != NodeKind.MemberCallExpression) return false; if (bindingChild(n,EdgeRole.Object) == id) return n.get(AttributeKind.Method) == "next";
    return n.get(AttributeKind.Method) == "from" && this.attributeOf(module,bindingChild(n,EdgeRole.Object),AttributeKind.Name) == "Array";
  }
  // El objeto no puede moverse ni destruirse mientras se recorre: una variable, un campo de otro que
  // tampoco, un temporal, o algo tras un rc<T> (el lowering lo retiene).
  stableReceiver(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id); if (["rc","constRc"].includes(memoryMode(this.result.files[module].types[id]))) return true;
    if (n.kind == NodeKind.IdentifierExpression) {
      const sid: number = this.reference(module,id); if (sid < 0 || this.binding.symbols[sid].module < 0 || this.binding.symbols[sid].node < 0) return true;
      if (genericBase(memoryValue(this.symbolType(sid,module,id))) != "Optional") return true;
      const declaration: rc<AstNode> = this.node(this.binding.symbols[sid].module,this.binding.symbols[sid].node); return declaration.kind == NodeKind.VariableDeclaration && declaration.get(AttributeKind.Mutable) != "true";
    }
    if (n.kind == NodeKind.IndexExpression) return false;
    if (n.kind == NodeKind.UnaryExpression) return this.stableReceiver(module,this.childOf(module,id,EdgeRole.Operand));
    if (n.kind != NodeKind.MemberExpression) return true;
    const sid: number = this.result.files[module].members[id]; if (sid >= 0 && genericBase(memoryValue(this.symbolType(sid,module,id))) == "Optional") return false;
    return this.stableReceiver(module,this.childOf(module,id,EdgeRole.Object));
  }
  // #200: la clase de `valueType` define el operador `op` como método.
  operatorMethod(valueType: string, op: string): boolean {
    if (!operatorMethodNames().includes(op)) return false;
    const sid: number = this.nominalSymbol(valueType.startsWith("class:") ? valueType.slice(6,valueType.length) : valueType);
    if (sid < 0 || this.binding.symbols[sid].kind != "ClassDeclaration") return false;
    return this.memberSymbol(valueType,op) >= 0;
  }
  // Convierte el nodo `id` (binario, unario, índice o asignación por índice) en la
  // llamada object."op"(args) y la tipa como tal: el resto del compilador (efectos,
  // préstamos, IR) ve una llamada a método normal.
  operatorCall(module: number, id: number, op: string, object: number, args: number[], expected: string): string {
    rewriteOperatorCall(this.graph,module,id,op,object,args);
    return this.dispatchExpression(module,id,expected);
  }
  // return p() con p una promesa, en una función async: se espera (awaitReturned). Da el valor a comprobar.
  awaitedValue(module: number, owner: number, role: EdgeRole, value: number): number {
    if (value < 0 || genericBase(this.result.files[module].types[value]) != "Promise" || this.childOf(module,owner,EdgeRole.Operand) < 0) return value;
    let at: number = this.binding.files[module].parents[owner];
    while (at >= 0 && !isCallableNodeKind(this.kindOf(module,at))) { if (this.kindOf(module,at) == NodeKind.TryStatement) { this.report(module,owner,"'return promesa' dentro de un try no la espera ahí: sus errores no llegan al catch\nayuda: escribe 'return await …'"); return value; } at = this.binding.files[module].parents[at]; }
    const waited: number = awaitReturned(this.graph,module,owner,role); if (waited < 0) return value;
    this.binding.files[module].parents[value] = waited; this.result.files[module].types[waited] = genericArguments(this.result.files[module].types[value])[0]; this.result.files[module].states[waited] = 2; this.forgetCalled(module,-1); return waited;
  }
  // return c ? p() : q(): ¿es una promesa alguna de las ramas?
  branchPromise(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id); if (n.kind == NodeKind.TernaryExpression) return this.branchPromise(module,bindingChild(n,EdgeRole.ThenBranch)) || this.branchPromise(module,bindingChild(n,EdgeRole.ElseBranch));
    if (n.kind == NodeKind.MemberCallExpression) return genericBase(memoryValue(this.expression(module,id,""))) == "Promise"; if (n.kind != NodeKind.IdentifierExpression && n.kind != NodeKind.CallExpression) return false;
    const sid: number = this.reference(module,id); if (sid < 0) return false; const found: string = this.symbolType(sid,module,id); return genericBase(n.kind == NodeKind.IdentifierExpression ? found : functionReturn(found)) == "Promise";
  }
  // ¿Acaba el bloque llamando a una función que no vuelve (never)?
  endsNever(module: number, body: number): boolean {
    let last: number = -1; for (const edge of this.node(module,body).edges) if (edge.role == EdgeRole.Statements) last = edge.node;
    if (last < 0 || this.kindOf(module,last) != NodeKind.ExpressionStatement) return false; const call: number = this.childOf(module,last,EdgeRole.Expression); if (call < 0) return false;
    if (this.result.files[module].types[call] == "never") return true; if (![NodeKind.CallExpression,NodeKind.MemberCallExpression].includes(this.kindOf(module,call))) return false;
    const sid: number = this.reference(module,call); return sid >= 0 && functionReturn(this.symbolType(sid,module,call)) == "never";
  }
  asynchronous(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id); return n.get(AttributeKind.Async) == "true" || n.get(AttributeKind.IsAsync) == "true";
  }
  suspensionContext(module: number, id: number): void {
    let at: number = this.binding.files[module].parents[id];
    while (at >= 0) {
      const n: rc<AstNode> = this.node(module,at); if (isCallableNodeKind(n.kind)) return;
      if (n.kind == NodeKind.ClassField) { this.report(module,id,"E4204: suspender en un inicializador de campo requiere un contrato de duración del constructor"); return; }
      at = this.binding.files[module].parents[at];
    }
  }
  awaitContext(module: number, id: number): void {
    this.suspensionContext(module,id);
    let at: number = this.binding.files[module].parents[id];
    while (at >= 0) {
      const n: rc<AstNode> = this.node(module,at);
      if (n.kind == NodeKind.Parameter) { this.report(module,id,"await no es válido en un default de parámetro"); return; }
      if (isCallableNodeKind(n.kind)) {
        if (!this.asynchronous(module,at)) {
          const file: string = this.graph.modules[module].file;
          const fnRel: string = relatedArg(file, n.start.offset, n.end.endOffset, "esta función no está marcada como 'async'");
          const fnSug: string = (n.kind == NodeKind.FunctionDeclaration || n.kind == NodeKind.ArrowFunctionExpression || n.kind == NodeKind.ClassMethod)
            ? suggestionArg(file, n.start.offset, n.start.offset, "async ", "añade 'async' a esta función")
            : "";
          this.report(module,id,"await sólo es válido dentro de async o en el nivel superior" + fnRel + fnSug);
        }
        return;
      }
      at = this.binding.files[module].parents[at];
    }
  }
  // () => ({ … }) donde se espera () => Props: el retorno sin anotar se comprueba con
  // Props, como si estuviera escrito (estatic_ts#506). Un genérico sin resolver o un
  // préstamo no sirven de contexto: se infiere como siempre.
  // ¿Es una flecha con algún parámetro sin tipo, como (x) => …?
  untypedArrow(module: number, id: number): boolean {
    let at: number = id; if (this.kindOf(module,at) == NodeKind.NamedArgumentExpression) at = this.childOf(module,at,EdgeRole.Value);
    if (this.kindOf(module,at) != NodeKind.ArrowFunctionExpression) return false;
    for (const edge of this.node(module,at).edges) if (edge.role == EdgeRole.Params && this.attributeOf(module,edge.node,AttributeKind.Type) == "") return true;
    return false;
  }
  arrowContext(module: number, id: number, expected: string): void {
    this.arrowParameters(module,id,expected);
    if (expected == "" || this.attributeOf(module,id,AttributeKind.ReturnType) != "") return;
    const key: string = numberToString(module) + ":" + numberToString(id); if (this.arrowReturns.has(key)) return;
    let target: string = borrowedType(expected) ? memoryInner(expected) : expected; if (genericBase(target) == "Optional") target = genericArguments(target)[0];
    if (functionClose(target) < 0) return;
    let returns: string = functionReturn(target);
    if (this.asynchronous(module,id)) { if (genericBase(returns) != "Promise") return; returns = genericArguments(returns)[0]; }
    // ({ a }) => xs.push(a) donde se espera () => void: también se descarta (el parser le hizo un cuerpo con return).
    const block: number = this.childOf(module,id,EdgeRole.Body);
    if (returns == "void" && !this.asynchronous(module,id) && this.attributeOf(module,block,AttributeKind.Form) == "expression") for (const edge of this.node(module,block).edges) if (this.kindOf(module,edge.node) == NodeKind.ReturnStatement) { const value: number = this.childOf(module,edge.node,EdgeRole.Value); if (value >= 0) this.setNode(module,edge.node,NodeKind.ExpressionStatement,[],[new AstEdge(EdgeRole.Expression,value)]); }
    // Donde se espera () => void, () => xs.push(1) vale: su valor se descarta, como en TypeScript.
    if (returns == "void" && !this.asynchronous(module,id) && this.kindOf(module,this.childOf(module,id,EdgeRole.Body)) != NodeKind.BlockStatement) { this.arrowReturns.set(key,returns); return; }
    if (returns == "" || returns == "void" || returns == "never" || returns.includes("@") || returns.includes("!") || borrowedType(returns)) return;
    this.arrowReturns.set(key,returns);
  }
  // El tipo con el que cuenta un return: el del contexto si el valor encaja en él.
  returnedType(module: number, id: number, context: string): string {
    const value: string = this.expression(module,id,context);
    if (context == "" || value == "!error" || value == context) return value;
    if (this.compatible(value,context)) return context;
    if ((ownedType(context) || sharedType(context)) && value == memoryInner(context) && id >= 0 && this.kindOf(module,id) == NodeKind.NewExpression) return context;
    if (this.freshShared(module,id,value,context)) return context;
    if (this.literalKindMatchesNode(module,id,value,context)) return context;
    return value;
  }
  signature(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id); let params: string[] = [];
    for (const e of n.edges) if (e.role == EdgeRole.Params) {
      let value: string = this.parameterType(module,e.node); const rest: boolean = this.attributeOf(module,e.node,AttributeKind.Variadic) == "true";
      if (rest && genericBase(value) == "pack") value = genericArguments(value)[0];
      params.push((rest ? "..." : "") + value);
    }
    let returns: string = this.annotation(module,id,n.get(AttributeKind.ReturnType));
    if (returns == "" && n.kind != NodeKind.ArrowFunctionExpression) return "(" + params.join(",") + ")=>" + this.deducedReturn(module,id);
    if (returns == "") {
      const context: string = n.kind == NodeKind.ArrowFunctionExpression ? this.arrowReturns.get(numberToString(module) + ":" + numberToString(id)) ?? "" : "";
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes; this.enterClosure(n.kind);
      const body: number = bindingChild(n,EdgeRole.Body);
      if (body >= 0 && this.kindOf(module,body) == NodeKind.BlockStatement) {
        let values: string[] = []; this.inferReturns(module,body,values,context);
        if (this.asynchronous(module,id)) for (let at: number = 0; at < values.length; at = at + 1) if (genericBase(values[at]) == "Promise") values[at] = genericArguments(values[at])[0];
        if (values.length == 0) returns = "void"; else returns = joinTypes(values,"|");
        // (c) => { if (c) return 5; } da number | undefined, como en TypeScript.
        let some: boolean = false; for (const value of values) if (!["void","undefined","never","!error"].includes(value) && genericBase(value) != "Optional") some = true;
        if (some && context == "" && !this.alwaysReturns(module,body) && !this.endsNever(module,body)) { values.push("undefined"); const merged: string = this.mergeReturns(values); if (merged != "!error") returns = merged; }
      } else if (context == "void") { returns = this.expression(module,body,"") == "never" ? "never" : "void"; }
      else { returns = this.returnedType(module,body,context); if (this.asynchronous(module,id) && genericBase(returns) == "Promise") returns = genericArguments(returns)[0]; }
      this.narrowedSymbols = symbols; this.narrowedTypes = types;
    }
    if (this.asynchronous(module,id)) {
      if (n.get(AttributeKind.ReturnType) == "") returns = "Promise<" + returns + ">";
      else if (genericBase(returns) != "Promise" && !(n.get(AttributeKind.Generator) == "true" && genericBase(returns) == "AsyncGenerator")) this.report(module,id,"Una función async debe retornar Promise<T>");
    }
    return "(" + params.join(",") + ")=>" + returns;
  }
  // Dos funciones (o métodos) con cuerpo, el mismo nombre y los mismos parámetros: ninguna llamada
  // podría elegir una (estatic_ts#489). El tipo de retorno no las distingue.
  repeatedSignature(module: number, id: number, sid: number, signature: string): void {
    const n: rc<AstNode> = this.node(module,id); const body: number = bindingChild(n,EdgeRole.Body); if (body < 0 || n.get(AttributeKind.Name) == "constructor") return;
    if (this.node(module,body).start.kind == ";") return;
    let shape: string = functionParams(signature).join(","); let position: number = 0;
    for (const edge of n.edges) if (edge.role == EdgeRole.TypeParameters) {
      shape = replaceType(shape,"@" + numberToString(this.binding.files[module].declarations[edge.node]),"!p" + numberToString(position)) + "<" + this.attributeOf(module,edge.node,AttributeKind.Constraint); position = position + 1;
    }
    const symbol: rc<BindingSymbol> = this.binding.symbols[sid]; const key: string = numberToString(symbol.scope) + ":" + symbol.name + ":" + n.get(AttributeKind.IsStatic) + ":" + numberToString(position) + ":" + shape;
    const first: number = this.bodySignatures.get(key) ?? -1; if (first < 0) { this.bodySignatures.set(key,id); return; }
    if (first != id) this.report(module,id,"'" + symbol.name + "' ya está declarada con los mismos parámetros en la línea " + numberToString(this.node(module,first).start.line) + "\nayuda: borra una de las dos, o cambia sus parámetros para que sea una sobrecarga");
  }
  inferReturns(module: number, id: number, values: ref<string[]>, context: string): void {
    const n: rc<AstNode> = this.node(module,id);
    // Nested callables own their returns; they cannot determine this signature.
    if (isCallableNodeKind(n.kind) || n.kind == NodeKind.ClassDeclaration) return;
    if ([NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression,NodeKind.AssignmentExpression,NodeKind.CompoundAssignmentExpression,NodeKind.UpdateExpression].includes(n.kind)) { this.invalidate(module,id); return; }
    if (n.kind == NodeKind.SwitchStatement) {
      const value: number = bindingChild(n,EdgeRole.Discriminant); const valueType: string = this.expression(module,value,"");
      for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Labels && !this.undefinedLiteral(module,item.node)) this.expression(module,item.node,genericBase(memoryValue(valueType)) == "Optional" ? genericArguments(memoryValue(valueType))[0] : valueType);
      this.switchCoverage(module,id,valueType); const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) { this.narrowClause(module,id,edge.node); this.narrowAbsent(module,id,edge.node); for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Body) this.inferReturns(module,item.node,values,context); this.narrowedSymbols = symbols; this.narrowedTypes = types; }
      this.afterSwitch(module,id); return;
    }
    if (n.kind == NodeKind.TryStatement) {
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      for (const role of [EdgeRole.Body,EdgeRole.Handler,EdgeRole.Finalizer]) { const part: number = bindingChild(n,role); if (part < 0) continue; if (role != EdgeRole.Body) this.invalidate(module,id); this.inferReturns(module,part,values,context); this.narrowedSymbols = symbols; this.narrowedTypes = types; }
      this.invalidate(module,id); return;
    }
    if (n.kind == NodeKind.IfStatement) {
      const condition: number = bindingChild(n,EdgeRole.Condition); this.truth(module,condition);
      const yes: number = bindingChild(n,EdgeRole.ThenBranch); const no: number = bindingChild(n,EdgeRole.ElseBranch);
      if (n.get(AttributeKind.Form) == "comptime") {
        const cv: number = evalMetaStaticBool(this.graph,this.binding,this.result.files[module],module,condition);
        if (cv == 1) { if (yes >= 0) this.inferReturns(module,yes,values,context); return; }
        if (cv == 0) { if (no >= 0) this.inferReturns(module,no,values,context); return; }
      }
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      this.narrowCondition(module,condition,true); if (yes >= 0) this.inferReturns(module,yes,values,context);
      this.narrowedSymbols = symbols; this.narrowedTypes = types; this.narrowCondition(module,condition,false);
      if (no >= 0) this.inferReturns(module,no,values,context);
      this.narrowedSymbols = symbols; this.narrowedTypes = types;
      this.afterIf(module,condition,yes,no);
      return;
    }
    if (n.kind == NodeKind.ReturnStatement) {
      const value: string = this.returnedType(module,bindingChild(n,EdgeRole.Value),context);
      if (!values.includes(value)) values.push(value);
      return;
    }
    for (const edge of n.edges) this.inferReturns(module,edge.node,values,context);
  }
  // --infer-returns: el retorno de una función sin `: Tipo`, de sus return, como TypeScript. Se
  // recorre el cuerpo como al comprobarlo, apuntando el tipo de cada return. Si la función se
  // llama a sí misma (o a otra que la llama), el primer recorrido da un tipo provisional con los
  // return que no dependen de ello, y se repite con él hasta que sale el mismo: así el resultado
  // siempre cumple todos los return. Si no hay con qué empezar o no se estabiliza, es un error.
  deducedReturn(module: number, id: number): string {
    const key: string = numberToString(module) + ":" + numberToString(id); const known: string = this.deduced.get(key) ?? ""; if (known != "") return known;
    const running: number = this.deducing.indexOf(key);
    if (running >= 0) {
      if (this.deducingTypes[running] != "") return this.deducingTypes[running];
      this.deducingHit[running] = true; this.deduceHits = this.deduceHits + 1; if (running < this.deducingLowest) this.deducingLowest = running;
      return "!error";
    }
    const body: number = this.childOf(module,id,EdgeRole.Body); if (body < 0 || this.attributeOf(module,body,AttributeKind.Form) == "signature") return "!error";
    const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes; const switches: number = this.switches;
    const collectedTypes: string[] = this.collectedTypes; const collectedTaints: boolean[] = this.collectedTaints; const collectedYields: number[] = this.collectedYields; const collectedElements: string[] = this.collectedElements; const outerLowest: number = this.deducingLowest;
    const own: number = this.deducing.length; const generator: boolean = this.attributeOf(module,id,AttributeKind.Generator) == "true";
    this.deducing.push(key); this.deducingTypes.push(""); this.deducingHit.push(false); this.yieldTypes.push(generator ? "!collect" : ""); this.sentTypes.push("");
    const reported: number = this.result.diagnostics.length; const journal: number = this.journalSymbols.length; const nodes: number = this.journalNodes.length; const depth: number = this.depth; this.depth = 0; const keys: number = this.journalKeys.length; const shapes: number = this.literalShapeKeys.length; const queries: number = this.result.queries.length;
    let found: string = ""; let failure: string = ""; let reached: number = 1000000;
    for (let round: number = 0; round < 8 && found == "" && failure == ""; round = round + 1) {
      if (round > 0) this.forgetDeduction(journal,nodes,keys,shapes,queries,reported);
      this.narrowedSymbols = []; this.narrowedTypes = []; this.switches = 0; this.collectedTypes = []; this.collectedTaints = []; this.collectedYields = []; this.collectedElements = []; this.deducingLowest = 1000000; this.deducingHit[own] = false;
      this.statement(module,body,"!collect",0);
      if (!generator && this.collectedTypes.length > 0 && !this.alwaysReturns(module,body)) { this.collectedTypes.push("undefined"); this.collectedTaints.push(false); }
      let values: string[] = this.collectedTypes;
      // async: devolver (o hacer yield de) una promesa es devolver lo que hay dentro.
      if (this.asynchronous(module,id)) for (let at: number = 0; at < values.length; at = at + 1) if (genericBase(values[at]) == "Promise") values[at] = genericArguments(values[at])[0];
      const taints: boolean[] = this.collectedTaints; const guess: string = this.deducingTypes[own];
      if (this.deducingLowest < own && this.deducingLowest < reached) reached = this.deducingLowest;
      if (guess == "" && this.deducingHit[own]) {
        // Primero los return que no dependen de la recursión; si no dicen nada, los demás que tengan tipo.
        let certain: string[] = []; let other: string[] = [];
        for (let at: number = 0; at < values.length; at = at + 1) if (!values[at].includes("!error")) { if (!taints[at]) certain.push(values[at]); other.push(values[at]); }
        let start: string = this.mergeReturns(certain); if (start == "void" && values.length > 0) start = this.mergeReturns(other);
        if (start == "!error" || (start == "void" && values.length > 0)) failure = "recursive"; else this.deducingTypes[own] = this.wrapReturn(module,id,start);
        continue;
      }
      // Una función que depende de otra de más afuera se queda con lo que se sepa: aquella la repetirá.
      let usable: string[] = []; for (const value of values) if (reached == 1000000 || !value.includes("!error")) usable.push(value);
      const merged: string = usable.length == 0 && values.length > 0 ? "!error" : this.mergeReturns(usable); const next: string = merged.includes("!error") ? "!error" : this.wrapReturn(module,id,merged);
      if (next == "!error") { failure = guess == "" ? "unknown" : "recursive"; continue; }
      if (guess == "") { found = next; continue; }
      const shape: string = this.returnShape(next,[]); if (shape == "") { failure = "recursive"; continue; }
      if (shape == this.returnShape(guess,[])) found = guess; else this.deducingTypes[own] = next;
    }
    if (found == "" && failure == "") failure = "recursive";
    // Un yield es una expresión y no se vuelve a comprobar: aquí se ajusta su valor al tipo deducido.
    if (generator && found != "" && reached == 1000000) {
      const element: string = genericArguments(found)[0]; const yields: number[] = this.collectedYields; const elements: string[] = this.collectedElements;
      for (let at: number = 0; at < yields.length; at = at + 1) this.requireType(module,yields[at],elements[at] != "" ? elements[at] : this.expression(module,yields[at],element),element);
    }
    this.depth = depth; if (failure == "recursive") this.forgetDeduction(journal,nodes,keys,shapes,queries,reported);
    this.deducing.pop(); this.deducingTypes.pop(); this.deducingHit.pop(); this.yieldTypes.pop(); this.sentTypes.pop();
    this.narrowedSymbols = symbols; this.narrowedTypes = types; this.switches = switches; this.collectedTypes = collectedTypes; this.collectedTaints = collectedTaints; this.collectedYields = collectedYields; this.collectedElements = collectedElements; this.deducingLowest = reached < outerLowest ? reached : outerLowest;
    if (found == "") { if (reached < 1000000) return "!error"; found = "!error"; this.deduceFailed.set(key,failure); }
    this.deduced.set(key,found); if (this.deducing.length > 0) this.journalKeys.push(key); else { this.journalSymbols = []; this.journalKeys = []; this.journalModules = []; this.journalNodes = []; }
    return found;
  }
  // Olvida lo que se ha tipado desde ese punto: se hizo sin saber aún el retorno de una función.
  forgetDeduction(symbols: number, nodes: number, keys: number, shapes: number, queries: number, diagnostics: number): void {
    while (this.journalSymbols.length > symbols) {
      const sid: number = this.journalSymbols[this.journalSymbols.length - 1]; this.journalSymbols.pop(); this.result.symbolTypes[sid] = ""; this.symbolStates[sid] = 0;
      if (["ClassField","InterfaceField","UnionVariant"].includes(this.binding.symbols[sid].kind) && !this.pendingFields.includes(sid)) this.pendingFields.push(sid);
    }
    while (this.journalNodes.length > nodes) {
      const module: number = this.journalModules[this.journalModules.length - 1]; const id: number = this.journalNodes[this.journalNodes.length - 1]; this.journalModules.pop(); this.journalNodes.pop();
      this.result.files[module].states[id] = 0; this.result.files[module].types[id] = ""; this.result.files[module].conversions[id] = ""; this.result.files[module].settled.delete(id);
      if (this.kindOf(module,id) != NodeKind.ArrowFunctionExpression) continue;
      this.arrowReturns.delete(numberToString(module) + ":" + numberToString(id));
      for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Params) this.parameterContexts.delete(numberToString(module) + ":" + numberToString(edge.node));
    }
    while (this.journalKeys.length > keys) { this.deduced.delete(this.journalKeys[this.journalKeys.length - 1]); this.journalKeys.pop(); }
    if (this.literalShapeKeys.length > shapes) { this.literalShapeKeys.splice(shapes,this.literalShapeKeys.length - shapes); this.literalShapeTypes.splice(shapes,this.literalShapeTypes.length - shapes); }
    if (this.result.queries.length > queries) this.result.queries.splice(queries,this.result.queries.length - queries);
    if (this.result.diagnostics.length > diagnostics) this.result.diagnostics.splice(diagnostics,this.result.diagnostics.length - diagnostics);
    this.transferMemo = new Map<string,boolean>();
  }
  reportUndeduced(module: number, id: number, recursive: boolean): void {
    const name: string = this.attributeOf(module,id,AttributeKind.Name);
    this.report(module,id,"E3013: No se puede deducir el tipo de retorno de " + (name == "" ? "esta función" : "'" + name + "'") + (recursive ? ": depende de lo que devuelve ella misma" : "") + "\nayuda: escribe ': Tipo' después de los parámetros" + catalogArg("nombre",name) + (recursive ? catalogVariant("recursiva") : ""));
  }
  collectReturn(module: number, value: number): void {
    const hits: number = this.deduceHits; let found: string = "undefined";
    // return [] toma el tipo de los demás return.
    if (value >= 0) found = this.kindOf(module,value) == NodeKind.ArrayLiteralExpression && this.node(module,value).edges.length == 0 ? "!empty" : this.expression(module,value,"");
    // return n < 2 ? n : f(n - 1): cada rama cuenta como un return.
    if (this.deduceHits > hits && this.kindOf(module,value) == NodeKind.TernaryExpression) { this.collectBranches(module,value); return; }
    if (genericBase(found) == "variant") found = genericArguments(found)[0];
    // Un préstamo se devuelve como valor, igual que con el tipo escrito.
    while (borrowedType(found) || memoryMode(found) == "readonly") found = memoryInner(found);
    this.collectedTypes.push(found); this.collectedTaints.push(this.deduceHits > hits);
  }
  collectBranches(module: number, id: number): void {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.ThenBranch || edge.role == EdgeRole.ElseBranch) {
      if (this.kindOf(module,edge.node) == NodeKind.TernaryExpression) { this.collectBranches(module,edge.node); continue; }
      let found: string = this.result.files[module].types[edge.node]; while (borrowedType(found) || memoryMode(found) == "readonly") found = memoryInner(found);
      this.collectedTypes.push(found); this.collectedTaints.push(false);
    }
  }
  wrapReturn(module: number, id: number, value: string): string {
    const waits: boolean = this.asynchronous(module,id);
    if (this.attributeOf(module,id,AttributeKind.Generator) == "true") return value == "void" ? "!error" : (waits ? "AsyncGenerator<" : "Generator<") + value + ">";
    if (!waits) return value;
    return "Promise<" + value + ">";
  }
  // La unión de los valores de los return: sin repetir y con los literales ensanchados.
  mergeReturns(values: string[]): string {
    let parts: string[] = []; let absent: boolean = false; let empty: boolean = false;
    for (const item of values) {
      let value: string = item; if (value == "!empty") { empty = true; continue; } if (value.startsWith("!")) return "!error";
      if (genericBase(value) == "Optional") { absent = true; value = genericArguments(value)[0]; }
      let alternatives: string[] = [value]; if (functionClose(value) < 0) alternatives = splitTypes(value,"|");
      for (const found of alternatives) {
        let part: string = found; if (part == "undefined" || part == "null" || part == "void") { absent = true; continue; } if (part == "never" || parts.includes(part)) continue;
        // La clase genérica de `return this` lleva sus propios parámetros.
        const sid: number = this.nominalSymbol(part);
        if (sid >= 0 && part == this.nominal(sid) && this.genericParameters(sid).length > 0) { let own: string[] = []; for (const p of this.genericParameters(sid)) own.push("@" + numberToString(this.binding.files[this.binding.symbols[sid].module].declarations[p])); part = part + "<" + own.join(",") + ">"; if (parts.includes(part)) continue; }
        let kept: string[] = []; let covered: boolean = false;
        for (const other of parts) {
          if (numericType(part) && numericType(other)) { part = nativeBinaryPromotion(other,part,"+"); continue; }
          if (literalType(other) && literalKind(other) == part) continue;
          if ((literalType(part) && literalKind(part) == other) || this.returnCovers(other,part)) covered = true;
          if (!covered && this.returnCovers(part,other)) continue;
          kept.push(other);
        }
        if (!covered) kept.push(part); parts = kept;
      }
    }
    if (empty) { let array: boolean = false; for (const part of parts) if (part.endsWith("[]")) array = true; if (!array) return "!error"; }
    if (parts.length == 0) return "void";
    // Una unión escrita ("a" | "b") conserva su texto: el mismo tipo tiene que ser el mismo texto.
    let joined: string = joinTypes(parts,"|");
    if (parts.length > 1) for (const item of values) {
      const value: string = genericBase(item) == "Optional" ? genericArguments(item)[0] : item; if (functionClose(value) >= 0) continue; const own: string[] = splitTypes(value,"|"); let same: boolean = own.length == parts.length;
      for (const part of own) if (!parts.includes(part)) same = false; if (same) { joined = value; break; }
    }
    return absent ? "Optional<" + joined + ">" : joined;
  }
  // ¿Un return de tipo `inner` ya cabe en otro de tipo `outer` sin perder nada? Una clase en una
  // interfaz con métodos que cumple, o un literal con los mismos campos que una interfaz.
  returnCovers(outer: string, inner: string): boolean {
    const target: number = this.nominalSymbol(outer); const source: number = this.nominalSymbol(inner); if (target < 0 || source < 0 || memoryMode(outer) != "" || memoryMode(inner) != "") return false;
    const contract: rc<BindingSymbol> = this.binding.symbols[target]; const value: rc<BindingSymbol> = this.binding.symbols[source]; if (contract.kind != "InterfaceDeclaration" || this.literalInterface(contract.module,contract.node)) return false;
    if (value.kind == "ClassDeclaration") { let methods: boolean = false; for (const edge of this.node(contract.module,contract.node).edges) if (edge.role == EdgeRole.Methods) methods = true; return methods && this.compatible(inner,outer); }
    if (!this.literalInterface(value.module,value.node)) return false;
    return this.scopeMembers(contract.module,contract.node).length == this.scopeMembers(value.module,value.node).length && this.compatible(inner,outer) && this.compatible(outer,inner);
  }
  // El tipo con las formas de los literales de objeto a la vista: dos recorridos dan lo mismo si
  // coincide. "" si un literal se contiene a sí mismo, que no tiene tipo sin nombre posible.
  returnShape(text: string, seen: string[]): string {
    let result: string = ""; let at: number = 0;
    while (at < text.length) {
      if (text.charAt(at) != "#") { result = result + text.charAt(at); at = at + 1; continue; }
      let end: number = at + 1; while (end < text.length && text.charCodeAt(end) >= 48 && text.charCodeAt(end) <= 57) end = end + 1;
      const name: string = text.slice(at,end); at = end; const sid: number = this.nominalSymbol(name);
      if (sid < 0 || !this.literalInterface(this.binding.symbols[sid].module,this.binding.symbols[sid].node)) { result = result + name; continue; }
      if (seen.includes(name)) return ""; let inside: string[] = seen; inside.push(name); let fields: string[] = [];
      for (const member of this.scopeMembers(this.binding.symbols[sid].module,this.binding.symbols[sid].node)) { const field: string = this.returnShape(this.symbolType(member,this.binding.symbols[sid].module,this.binding.symbols[sid].node),inside); if (field == "") return ""; fields.push(this.binding.symbols[member].name + ":" + field); }
      result = result + "{" + fields.join(";") + "}";
    }
    return result;
  }
  // Los parámetros sin tipo toman el que pide el contexto: (number)=>void hace que x sea number.
  arrowParameters(module: number, id: number, expected: string): void {
    if (expected == "" || !this.untypedArrow(module,id)) return;
    let target: string = borrowedType(expected) ? memoryInner(expected) : expected; if (genericBase(target) == "Optional") target = genericArguments(target)[0];
    // De una unión, la alternativa que sea una función.
    for (const part of splitTypes(target,"|")) if (functionClose(target) < 0 && functionClose(ungroupElement(part)) >= 0) target = ungroupElement(part);
    if (functionClose(target) < 0) return;
    const inputs: string[] = functionParams(target); let position: number = 0;
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Params) {
      const parameter: rc<AstNode> = this.node(module,edge.node); let found: string = position < inputs.length ? inputs[position] : "";
      const rest: number = restPosition(target); if (rest >= 0 && position >= rest) { found = inputs[rest].startsWith("...") ? inputs[rest].slice(3,inputs[rest].length) : inputs[rest]; if (parameter.get(AttributeKind.Variadic) != "true" && found.endsWith("[]")) found = semanticElement(found); }
      position = position + 1; if (parameter.get(AttributeKind.Type) != "" || found == "" || found.includes("!")) continue;
      this.parameterContexts.set(numberToString(module) + ":" + numberToString(edge.node),found);
    }
  }
  parameterType(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id);
    if (n.get(AttributeKind.Type) == "") {
      const known: string = this.parameterContexts.get(numberToString(module) + ":" + numberToString(id)) ?? ""; if (known != "") return known;
      if (this.graph.modules[module].anyValues) return n.get(AttributeKind.Variadic) == "true" ? "any[]" : "any";
      const name: string = n.get(AttributeKind.Name); this.report(module,id,(name.startsWith("__arg") ? "El patrón" : "'" + name + "'") + " necesita tipo: no se puede deducir de cómo se usa la función\nayuda: escribe (" + (name.startsWith("__arg") ? "{ … }" : name) + ": Tipo) => …"); return "!error";
    }
    const text: string = this.annotation(module,id,n.get(AttributeKind.Type));
    if (n.get(AttributeKind.Variadic) == "true" && this.packToken(text)) return "pack<" + text + ">";
    return n.get(AttributeKind.Optional) == "true" && genericBase(text) != "Optional" && !looseType(text) ? "Optional<" + text + ">" : text;
  }
  // Un campo de clase sin tipo escrito: es el de su valor ($valueof$).
  inferredField(sid: number): boolean {
    const field: rc<BindingSymbol> = this.binding.symbols[sid];
    return field.kind == "ClassField" && field.module >= 0 && field.node >= 0 && this.result.symbolTypes[sid] == "" && this.attributeOf(field.module,field.node,AttributeKind.Type).startsWith("$valueof$");
  }
  transferType(text: string): boolean {
    // Mismo recorrido que antes sobre todos los símbolos, pero solo por los
    // campos que siguen sin tipo (los demás ya no cambian).
    this.index(); let more: boolean = true;
    while (more) {
      more = false; const pending: number[] = this.pendingFields;
      for (const sid of pending) if (this.result.symbolTypes[sid] == "" && this.symbolStates[sid] != 1 && !(this.depth > 0 && this.inferredField(sid))) {
        if (this.symbolStates[sid] == 0) more = true;
        const field = this.binding.symbols[sid]; this.symbolType(sid,field.module,field.node);
      }
      // Tipar un campo puede hacer que un literal adopte su forma y añada los suyos: otra vuelta.
    }
    let rest: number[] = []; for (const sid of this.pendingFields) if (this.result.symbolTypes[sid] == "") rest.push(sid);
    this.pendingFields = rest;
    // Con todos los campos ya tipados el resultado no cambia: se memoriza. Cada
    // consulta de una clase recorría todos los símbolos buscando sus campos (#344).
    if (!this.resourceIndex.built) this.resourceIndex = resourceFields(this.graph,this.binding);
    if (rest.length > 0) return resourceType(this.graph,this.binding,this.result,this.resourceIndex,text,[]);
    const found: Optional<boolean> = this.transferMemo.get(text); if (found.isPresent()) return found.value();
    const result: boolean = resourceType(this.graph,this.binding,this.result,this.resourceIndex,text,[]); this.transferMemo.set(text,result); return result;
  }
  packToken(text: string): boolean {
    const sid: number = parameterToken(text,this.binding.symbols.length); if (sid < 0) return false;
    const symbol = this.binding.symbols[sid]; return symbol.kind == "TypeParameter" && this.attributeOf(symbol.module,symbol.node,AttributeKind.Variadic) == "true";
  }
  packActuals(module: number, args: number[], actual: string[], positions: number[], rest: number): string[] {
    let values: string[] = [];
    for (let at: number = 0; at < args.length; at = at + 1) if (positions[at] == rest) {
      if (genericBase(actual[at]) == "pack") { for (const item of genericArguments(actual[at])) values.push(item); }
      else if (this.kindOf(module,args[at]) == NodeKind.SpreadElement) {
        if (semanticTuple(actual[at])) for (const item of splitTypes(actual[at].slice(1,actual[at].length-1),",")) values.push(item);
        else values.push("!invalid-pack-spread");
      } else values.push(actual[at]);
    }
    return values;
  }
  inferToken(pattern: string, actual: string, token: string): string {
    // Iterable<T> con una lista de X: T es X.
    if (genericBase(pattern) == "Generator" && genericBase(actual) != "Generator" && this.iterableArray(memoryValue(actual)) + (actual.endsWith("[]") ? actual : "") != "") return this.inferToken(genericArguments(pattern)[0],semanticElement(actual.endsWith("[]") ? actual : this.iterableArray(memoryValue(actual))),token);
    const inferred: string = resourceSubstitution(pattern,actual,token);
    // Un parámetro constRef<T[]> presta cualquier T[] (o ref<T[]>): T sale del valor prestado (#503).
    if (inferred != "" || memoryMode(pattern) != "constRef" || memoryMode(actual) == "constRef") return inferred;
    return resourceSubstitution(memoryInner(pattern),borrowedType(actual) ? memoryInner(actual) : actual,token);
  }
  packSignature(module: number, id: number, ownerModule: number, candidate: number, args: number[], actual: string[], positions: number[], expected: string): string {
    const declaration: rc<AstNode> = this.node(ownerModule,candidate); let signature: string = this.signature(ownerModule,candidate);
    const parameters: string[] = functionParams(signature); const rest: number = restPosition(signature); if (rest < 0) return "";
    let genericNodes: number[] = []; let explicitTypes: string[] = [];
    for (const edge of declaration.edges) if (edge.role == EdgeRole.TypeParameters) genericNodes.push(edge.node);
    for (const attr of this.node(module,id).attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,attr.value));
    const values: string[] = this.packActuals(module,args,actual,positions,rest);
    if (values.includes("!invalid-pack-spread")) return "";
    const normal: number = genericNodes.length-1;
    if (explicitTypes.length > 0 && (explicitTypes.length) < normal) return "";
    for (let g: number = 0; g < genericNodes.length; g = g + 1) {
      const parameter: rc<AstNode> = this.node(ownerModule,genericNodes[g]); const token: string = "@" + numberToString(this.binding.files[ownerModule].declarations[genericNodes[g]]); let value: string = "";
      if (parameter.get(AttributeKind.Variadic) == "true") {
        let elements: string[] = values;
        if (explicitTypes.length > 0) { elements = []; for (let at: number = normal; at < explicitTypes.length; at = at + 1) elements.push(explicitTypes[at]); }
        if (elements.length != values.length) return "";
        for (let at: number = 0; at < values.length; at = at + 1) if (!this.compatible(values[at],elements[at])) return "";
        value = "pack<" + elements.join(",") + ">";
      } else {
        if (g < explicitTypes.length) value = explicitTypes[g];
        else for (let at: number = 0; at < args.length; at = at + 1) {
          const position: number = positions[at]; if (position < 0 || position >= rest) continue;
          const inferred: string = this.inferToken(parameters[position],actual[at],token);
          if (inferred != "") { if (value != "" && value != inferred) return ""; value = inferred; }
        }
        if (value == "" && expected != "") value = this.inferToken(functionReturn(signature),expected,token);
        if (value == "" && parameter.get(AttributeKind.Default) != "") value = this.annotation(ownerModule,genericNodes[g],parameter.get(AttributeKind.Default));
        if (value == "") return "";
        if (parameter.get(AttributeKind.Constraint) != "" && !this.compatible(value,this.annotation(ownerModule,genericNodes[g],parameter.get(AttributeKind.Constraint)))) return "";
      }
      signature = replaceType(signature,token,value);
    }
    const instantiated: string[] = functionParams(signature); let at: number = 0;
    for (const edge of declaration.edges) if (edge.role == EdgeRole.Params) {
      const parameter: rc<AstNode> = this.node(ownerModule,edge.node);
      if (at != rest && parameter.get(AttributeKind.Optional) != "true" && bindingChild(parameter,EdgeRole.DefaultValue) < 0 && !positions.includes(at)) return "";
      at = at + 1;
    }
    let used: number[] = [];
    for (let a: number = 0; a < args.length; a = a + 1) {
      const position: number = positions[a]; if (position < 0 || position > rest) return "";
      if (position == rest) { if (this.kindOf(module,args[a]) == NodeKind.NamedArgumentExpression) return ""; continue; }
      if (used.includes(position) || this.kindOf(module,args[a]) == NodeKind.SpreadElement) return ""; used.push(position);
      let target: string = instantiated[position];
      if (this.optionalParameter(ownerModule,candidate,position) && genericBase(target) == "Optional" && genericBase(actual[a]) != "Optional" && actual[a] != "undefined") target = genericArguments(target)[0];
      if (!this.compatible(actual[a],target) && !this.literalMatchesNode(module,this.argumentValue(module,args[a]),actual[a],target)) return "";
    }
    return signature;
  }
  defaulted(module: number, id: number, position: number): boolean { let at: number = 0; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Params) { if (at == position) return this.childOf(module,edge.node,EdgeRole.DefaultValue) >= 0; at = at + 1; } return false; }
  optionalParameter(module: number, id: number, position: number): boolean {
    let at: number = 0; for (const e of this.node(module,id).edges) if (e.role == EdgeRole.Params) { if (at == position) return this.attributeOf(module,e.node,AttributeKind.Optional) == "true"; at = at + 1; } return false;
  }
  argumentPosition(module: number, declaration: number, sourceModule: number, argument: number, position: number): number {
    const n: rc<AstNode> = this.node(sourceModule,argument);
    if (n.kind != NodeKind.NamedArgumentExpression) {
      const rest: number = restPosition(this.signature(module,declaration));
      return rest >= 0 && position >= rest ? rest : position;
    }
    let at: number = 0;
    for (const edge of this.node(module,declaration).edges) if (edge.role == EdgeRole.Params) {
      if (this.attributeOf(module,edge.node,AttributeKind.Name) == n.get(AttributeKind.Name)) return at;
      at = at + 1;
    } return -1;
  }
  argumentValue(module: number, id: number): number {
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.NamedArgumentExpression) return bindingChild(n,EdgeRole.Value);
    if (n.kind == NodeKind.SpreadElement) return bindingChild(n,EdgeRole.Expression);
    return id;
  }
  symbolType(sid: number, useModule: number, useNode: number): string {
    const target: number = this.origin(sid); if (target < 0) { this.report(useModule,useNode,"No se pudo recuperar el símbolo vinculado"); return "!error"; }
    if (this.result.symbolTypes[target] != "") return this.result.symbolTypes[target];
    if (this.symbolStates[target] == 1 && this.deducing.length > 0 && callableBinding(this.binding.symbols[target].kind) && this.deducing.includes(numberToString(this.binding.symbols[target].module) + ":" + numberToString(this.binding.symbols[target].node))) return this.signature(this.binding.symbols[target].module,this.binding.symbols[target].node);
    if (this.symbolStates[target] == 1) { this.report(useModule,useNode,"Inferencia circular; añade una anotación de tipo"); return "!error"; }
    this.symbolStates[target] = 1;
    const s: rc<BindingSymbol> = this.binding.symbols[target]; let valueType: string = "!error";
    if ((s.module) < 0) {
      valueType = this.builtin(s.name); if (valueType == "!error") valueType = this.unsupported(useModule,useNode,"builtin " + s.name);
    } else {
      const n: rc<AstNode> = this.node(s.module,(s.node) < 0 ? this.graph.modules[s.module].cached.result.ast.root : s.node);
      if (callableBinding(s.kind)) valueType = this.signature(s.module,s.node);
      else if (["ClassDeclaration","EnumDeclaration","UnionDeclaration"].includes(s.kind)) valueType = "class:" + this.nominal(target);
      else if (s.kind == "UnionVariant") {
        const owner: number = this.binding.files[s.module].parents[s.node]; const unionSymbol: number = this.binding.files[s.module].declarations[owner]; let inputs: string[] = [];
        for (const p of this.genericParameters(unionSymbol)) inputs.push("@" + numberToString(this.binding.files[s.module].declarations[p]));
        const base: string = this.nominal(unionSymbol) + (inputs.length == 0 ? "" : "<" + inputs.join(",") + ">");
        const payload: string = this.annotation(s.module,s.node,n.get(AttributeKind.Payload));
        valueType = "(" + payload + ")=>variant<" + base + "," + numberToString(s.node) + ">";
      }
      else if (s.kind == "EnumMember") {
        const owner: number = this.binding.scopes[s.scope].node; valueType = this.nominal(this.binding.files[s.module].declarations[owner]);
      }
      else if (s.kind == "InterfaceDeclaration") valueType = this.nominal(target);
      else if (s.kind == "TypeParameter") valueType = "@" + numberToString(target);
      else if (s.kind == "ArrayBinding" || s.kind == "ObjectBinding") {
        this.destructure(s.module,this.binding.files[s.module].parents[s.node]); valueType = this.result.symbolTypes[target];
        if (valueType == "") valueType = "!error";
      }
      else if (s.kind == "receiver") {
        let scope: number = s.scope;
        while (scope >= 0 && this.binding.scopes[scope].kind != "ClassDeclaration") scope = this.binding.scopes[scope].parent;
        if (scope >= 0) {
          const owner: number = this.binding.files[s.module].declarations[this.binding.scopes[scope].node]; valueType = this.nominal(owner);
          // `this` puede guardarse o devolverse: su tipo lleva los parámetros de la clase.
          if (this.graph.modules[s.module].refObjects) { let inputs: string[] = []; for (const p of this.genericParameters(owner)) inputs.push("@" + numberToString(this.binding.files[s.module].declarations[p])); if (inputs.length > 0) valueType = valueType + "<" + inputs.join(",") + ">"; }
        }
      } else if (s.kind == "TypeAliasDeclaration") valueType = this.annotation(s.module,s.node,n.get(AttributeKind.Type));
      else if (s.kind == "VariableDeclaration" || s.kind == "UsingDeclaration") {
        valueType = this.annotation(s.module,s.node,n.get(AttributeKind.DeclaredType));
        if (this.sparing && valueType == "any") { const plain: string = this.spareAny(target,s.module,s.node); if (plain != "") { valueType = plain; this.result.spared.push(target); } }
        if (valueType == "" && bindingChild(n,EdgeRole.Initializer) < 0) {
          // La variable de un for…of que se consulta antes de comprobar el bucle (el retorno de una arrow).
          const loop: number = this.binding.files[s.module].parents[s.node]; if (loop >= 0 && [NodeKind.ForOfStatement,NodeKind.ForInStatement].includes(this.kindOf(s.module,loop))) { this.bindLoop(s.module,loop); valueType = this.result.symbolTypes[target]; }
        }
        if (valueType == "" && bindingChild(n,EdgeRole.Initializer) < 0 && this.graph.modules[s.module].anyValues) valueType = "any";
        if (valueType == "") valueType = this.expression(s.module,bindingChild(n,EdgeRole.Initializer),"");
        if (this.dynamics && valueType == "undefined" && this.graph.modules[s.module].anyValues) valueType = "any";
        if (genericBase(valueType) == "variant") valueType = genericArguments(valueType)[0];
      } else if (s.kind == "Parameter" || s.kind == "ClassField" || s.kind == "InterfaceField" || s.kind == "UnionVariantBinding") { if (n.kind == NodeKind.Parameter) valueType = this.parameterType(s.module,s.node); else valueType = this.annotation(s.module,s.node,n.get(AttributeKind.Type));
        // #223: un campo opcional (b?: T) es T | undefined, como en TypeScript.
        if (s.kind == "InterfaceField" && s.scope >= 0) valueType = this.literalField(s,valueType);
        if (s.kind == "InterfaceField" && n.get(AttributeKind.Optional) == "true" && genericBase(valueType) != "Optional" && !looseType(valueType)) valueType = "Optional<" + valueType + ">"; }
      else if (s.namespaceModule >= 0) valueType = "namespace";
      else if (s.kind.endsWith("Expression")) valueType = this.expression(s.module,s.node,"");
      else valueType = this.unsupported(useModule,useNode,"símbolo " + s.kind);
    }
    this.result.symbolTypes[target] = valueType; this.symbolStates[target] = 2; if (this.deducing.length > 0) this.journalSymbols.push(target); return valueType;
  }
  // El valor de un campo de { a, b } usa los parámetros de tipo de la función; su interfaz
  // sintética, si es genérica, tiene los suyos con el mismo nombre.
  literalField(field: constRef<BindingSymbol>, valueType: string): string {
    const shape: number = this.binding.files[field.module].parents[field.node]; if (!this.literalInterface(field.module,shape)) return valueType;
    const written: string = this.attributeOf(field.module,field.node,AttributeKind.Type); if (!written.startsWith("$valueof$")) return valueType;
    let node: number = 0; for (let at: number = 9; at < written.length; at = at + 1) node = node * 10 + written.charCodeAt(at) - 48;
    let result: string = valueType;
    for (const edge of this.node(field.module,shape).edges) if (edge.role == EdgeRole.TypeParameters) {
      const outer: number = this.lookup(this.binding.files[field.module].nodeScopes[node],this.attributeOf(field.module,edge.node,AttributeKind.Name),true);
      if (outer >= 0) result = replaceType(result,"@" + numberToString(outer),"@" + numberToString(this.binding.files[field.module].declarations[edge.node]));
    }
    return result;
  }
  builtin(name: string): string {
    if (numericType(name)) return "!cast:" + name;
    // null es el mismo valor vacío que undefined (al ejecutar recuerda cuál de los dos es).
    if (name == "undefined" || name == "null") return "undefined";
    if (name == "comptime") return "!comptime";
    if (name == "match") return "!match";
    if (name == "optionalMap" || name == "optionalAndThen") return "!optionalGlobal:"+(name == "optionalMap" ? "map" : "andThen");
    if (["when","whenType","otherwise"].includes(name)) return "!matchCase";
    if (name == "print" || name == "printError" || name == "write" || name == "writeError") return "!print";
    if (name == "numberToString") return "(number)=>string";
    if (name == "sleep") return "(number)=>Promise<void>";
    if (["all","race","promiseAll","promiseRace"].includes(name)) return "!tasks:" + name;
    if (name == "spawn") return "(Promise<void>)=>void";
    if (name == "move" || name == "ref" || name == "constRef") return "!" + name;
    if (["Math","JSON","Date","String","Array","Object","Promise","Symbol","BigInt","Number","Boolean"].includes(name)) return "!" + name;
    if (name == "console") return "Console";
    if (nativeBuiltinSignatures(name).length > 0) return "!builtin:"+name;

    if (name == "jsonAsNumber" || name == "jsonArrayLength") return "(JsonValue)=>number";
    if (["optionalSome","optionalNone","optionalIsPresent","optionalValueOr","optionalOrElse","resultOk","resultErr","resultIsOk","resultValueOr","ok","err"].includes(name)) return "!container:" + name;
    return "!error";
  }
  // Nombres de los miembros declarados de un tipo nominal (para sugerencias).
  // Array.isArray(x), Array.of(...items) y Array.from(fuente, mapFn?) con la firma de TypeScript.
  // Promise.all/race/any/allSettled/resolve. Sin --exceptions una promesa no se
  // rechaza: any es race y allSettled da Result<T, Error>[] (todos correctos).
  promiseStaticCall(module: number, id: number, method: string, expected: string): string {
    let args: number[] = []; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (method == "resolve") {
      if (args.length == 0) { this.result.files[module].signatures[id] = "()=>Promise<void>"; return "Promise<void>"; }
      if (args.length != 1) { this.report(module,id,"Promise.resolve recibe como mucho un argumento"); return "!error"; }
      const inner: string = genericBase(expected) == "Promise" ? genericArguments(expected)[0] : "";
      let value: string = memoryValue(this.expression(module,args[0],inner)); if (literalType(value)) value = literalKind(value);
      if (inner != "") { this.requireType(module,args[0],value,inner); value = inner; }
      this.result.files[module].signatures[id] = "(" + value + ")=>Promise<" + value + ">"; return "Promise<" + value + ">";
    }
    if (method == "reject") {
      // Promise.reject(error): del tipo que se espera; suelta, Promise<void>.
      if (args.length != 1) { this.report(module,id,"Promise.reject requiere un argumento"); return "!error"; }
      const failure: string = memoryValue(this.expression(module,args[0],"")); this.requireType(module,args[0],failure,this.annotation(module,id,"Error"));
      const wanted: string = genericBase(expected) == "Promise" ? expected : "Promise<void>";
      this.result.files[module].signatures[id] = "(" + failure + ")=>" + wanted; this.result.files[module].argumentParameters[args[0]] = 0; return wanted;
    }
    if (args.length != 1) { this.report(module,id,"Promise." + method + " requiere un array de Promise<T>"); return "!error"; }
    let context: string = "";
    if (genericBase(expected) == "Promise") {
      const awaited: string = genericArguments(expected)[0];
      if (method == "all" && awaited.endsWith("[]")) context = "Promise<" + semanticElement(awaited) + ">[]";
      if (method == "race" || method == "any") context = "Promise<" + awaited + ">[]";
    }
    // [p(), Promise.reject(e)]: la que falla es del tipo de la primera que no.
    if (context == "" && this.kindOf(module,args[0]) == NodeKind.ArrayLiteralExpression) for (const edge of this.node(module,args[0]).edges) if (context == "" && this.kindOf(module,edge.node) == NodeKind.MemberCallExpression && this.attributeOf(module,edge.node,AttributeKind.Method) == "reject") {
      for (const other of this.node(module,args[0]).edges) if (context == "" && this.kindOf(module,other.node) != NodeKind.SpreadElement && !(this.kindOf(module,other.node) == NodeKind.MemberCallExpression && this.attributeOf(module,other.node,AttributeKind.Method) == "reject")) { const first: string = memoryValue(this.expression(module,other.node,"")); if (genericBase(first) == "Promise") context = first + "[]"; }
    }
    const input: string = memoryValue(this.expression(module,args[0],context));
    if (this.dynamics && dynamicType(input)) { this.requireDynamic(module,args[0],input); return method == "race" || method == "any" ? "Promise<any>" : "Promise<any[]>"; }
    if (!input.endsWith("[]") || genericBase(semanticElement(input)) != "Promise") { this.report(module,args[0],"Promise." + method + " requiere Promise<T>[]"); return "!error"; }
    const element: string = genericArguments(semanticElement(input))[0];
    let result: string = element;
    if (method == "all") result = semanticArray(element);
    if (method == "allSettled") result = semanticArray("Result<" + element + "," + this.annotation(module,id,"Error") + ">");
    this.result.files[module].signatures[id] = "(" + input + ")=>Promise<" + result + ">"; this.result.files[module].argumentParameters[args[0]] = 0;
    return "Promise<" + result + ">";
  }
  // new Map([["a", 1]]) y new Map(pares): el tipo sale de los pares; en una lista escrita, del primero.
  entriesType(module: number, id: number, list: number): string {
    let pair: string[] = []; let first: number = -1;
    if (this.kindOf(module,list) == NodeKind.ArrayLiteralExpression) first = this.childOf(module,list,EdgeRole.Elements);
    if (first >= 0 && this.kindOf(module,first) == NodeKind.ArrayLiteralExpression) { for (const edge of this.node(module,first).edges) if (edge.role == EdgeRole.Elements) { const found: string = this.kindOf(module,edge.node) == NodeKind.ArrayLiteralExpression && this.node(module,edge.node).edges.length == 0 ? "!empty" : this.expression(module,edge.node,""); if (found == "!error") return found; pair.push(literalType(found) ? literalKind(found) : found); } }
    else if (first >= 0 || this.kindOf(module,list) != NodeKind.ArrayLiteralExpression) {
      let source: string = memoryValue(this.expression(module,list,"")); if (source == "!error") return source;
      if (this.dynamics && dynamicType(source) && !(source.endsWith("[]") && semanticTuple(semanticElement(source)))) { const loose: string = this.looseResult(module); return "Map<" + loose + "," + loose + ">"; }
      if (genericBase(source) == "Map") pair = genericArguments(source); else if (source.endsWith("[]") && semanticTuple(semanticElement(source))) { source = semanticElement(source); pair = splitTypes(source.slice(1,source.length - 1),","); }
    }
    if (pair.length == 2 && !pair.includes("!empty") && !pair.includes("undefined")) return "Map<" + pair[0].trim() + "," + pair[1].trim() + ">";
    this.report(module,id,"No se sabe el tipo de este Map\nayuda: escríbelo: new Map<string, number>(…)"); return "!error";
  }
  // p.then(f), p.catch(f) y p.finally(f). f puede devolver otra promesa, que se espera.
  promiseCall(module: number, id: number, method: string, receiver: string): string {
    // p.then(resolve, reject), con el resolve de new Promise: como resolve no lanza, es p.then(resolve).catch(reject).
    if (method == "then") {
      const n: rc<AstNode> = this.node(module,id); let both: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) both.push(edge.node); const first: number = both.length == 2 && this.kindOf(module,both[0]) == NodeKind.IdentifierExpression ? this.reference(module,both[0]) : -1;
      if (first >= 0 && this.binding.symbols[first].kind == "Parameter") {
        const inner: number = this.addNode(module,NodeKind.MemberCallExpression,id,[new AstAttribute(AttributeKind.Method,"then"),new AstAttribute(AttributeKind.Optional,"false")],[new AstEdge(EdgeRole.Object,bindingChild(n,EdgeRole.Object)),new AstEdge(EdgeRole.Args,both[0])]);
        this.setNode(module,id,NodeKind.MemberCallExpression,[new AstAttribute(AttributeKind.Method,"catch"),new AstAttribute(AttributeKind.Optional,"false")],[new AstEdge(EdgeRole.Object,inner),new AstEdge(EdgeRole.Args,both[1])]); return this.expressionInner(module,id,"");
      }
    }
    let args: number[] = []; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) args.push(edge.node); const value: string = genericArguments(memoryValue(receiver))[0];
    if (args.length != 1) { this.report(module,id,"Promise." + method + " recibe una función" + (method == "then" && args.length == 2 ? "\nayuda: para los errores, encadena .catch(…)" : "")); return "!error"; }
    if (method == "catch" && !this.graph.modules[module].exceptions) { this.report(module,id,"E4501: 'catch' necesita el modo con excepciones\nayuda: compila con --exceptions o pon \"compiler\": { \"exceptions\": true } en estatic.config.json; sin él, devuelve Result<T, Error>" + catalogArg("palabra","catch")); return "!error"; }
    const given: string = method == "then" ? (value == "void" ? "" : value) : method == "catch" ? this.annotation(module,id,"Error") : "";
    // .catch(() => undefined): el valor de la promesa, o undefined.
    const absent: boolean = method == "catch" && value != "void" && this.kindOf(module,args[0]) == NodeKind.ArrowFunctionExpression && this.undefinedLiteral(module,this.childOf(module,args[0],EdgeRole.Body));
    const signature: string = this.expression(module,args[0],absent ? "(" + given + ")=>" + this.optionalOf(value) : this.untypedArrow(module,args[0]) ? "(" + given + ")=>!any" : ""); if (signature == "!error") return "!error";
    if (functionClose(signature) < 0) { this.report(module,args[0],"Promise." + method + " recibe una función"); return "!error"; }
    const inputs: string[] = functionParams(signature); if (inputs.length > (given == "" ? 0 : 1)) { this.report(module,args[0],"La función de " + method + (given == "" ? " no recibe parámetros" : " recibe un parámetro")); return "!error"; }
    if (inputs.length == 1) this.requireType(module,args[0],given,inputs[0]);
    const returned: string = functionReturn(signature); let inner: string = genericBase(returned) == "Promise" ? genericArguments(returned)[0] : returned; if (literalType(inner)) inner = literalKind(inner);
    if (inner == "undefined" || (inner == "never" && method == "then")) inner = "void"; let result: string = value;
    if (method == "then") result = inner; else if (method == "catch" && inner != "never" && !(inner == "void" && value == "void") && !this.compatible(inner,value)) {
      const present: string = genericBase(inner) == "Optional" ? genericArguments(inner)[0] : inner;
      if (value != "void" && (inner == "void" || this.compatible(present,value))) result = this.optionalOf(value);
      else { this.report(module,args[0],"La función de catch devuelve '" + this.displayType(inner) + "' y la promesa, '" + this.displayType(value) + "': tienen que ser el mismo tipo"); return "!error"; }
    }
    this.result.files[module].argumentParameters[args[0]] = 0; this.result.files[module].signatures[id] = "(" + signature + ")=>Promise<" + result + ">"; return "Promise<" + result + ">";
  }
  // new Promise((resolve, reject) => …). La función se llama en el momento, como en JavaScript.
  // T sale de new Promise<T> o de lo que se espera; sin nada que lo diga, es void.
  promiseConstruct(module: number, id: number, raw: string, expected: string): string {
    let args: number[] = []; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (args.length != 1) { this.report(module,id,"new Promise requiere una función: new Promise<T>((resolve, reject) => …)"); return "!error"; }
    const valueType: string = raw != "Promise" ? this.annotation(module,id,raw) : genericBase(memoryValue(expected)) == "Promise" ? memoryValue(expected) : "Promise<void>";
    if (genericBase(valueType) != "Promise") return "!error";
    const value: string = genericArguments(valueType)[0]; const executor: rc<AstNode> = this.node(module,args[0]); let count: number = 1;
    if (executor.kind == NodeKind.ArrowFunctionExpression) { count = 0; for (const edge of executor.edges) if (edge.role == EdgeRole.Params) count = count + 1; }
    if (count > 2) { this.report(module,args[0],"La función de new Promise recibe como mucho resolve y reject"); return "!error"; }
    if (count == 2 && !this.graph.modules[module].exceptions) { this.report(module,args[0],"E4501: 'reject' necesita el modo con excepciones\nayuda: compila con --exceptions o pon \"compiler\": { \"exceptions\": true } en estatic.config.json; sin él, devuelve Result<T, Error>" + catalogArg("palabra","reject")); }
    const resolve: string = "(" + (value == "void" ? "" : value) + ")=>void";
    const wanted: string = "(" + (count == 0 ? "" : count == 1 ? resolve : resolve + ",(" + this.annotation(module,id,"Error") + ")=>void") + ")=>void";
    const actual: string = this.expression(module,args[0],wanted); this.requireType(module,args[0],memoryValue(actual),wanted);
    if (raw == "Promise" && value == "void" && genericBase(memoryValue(expected)) != "Promise" && this.resolvesValue(module,args[0])) this.report(module,id,"Sin un tipo, new Promise es Promise<void> y resolve no recibe nada\nayuda: escribe new Promise<T>(…)");
    this.result.files[module].signatures[id] = "(" + wanted + ")=>" + valueType; this.result.files[module].argumentParameters[args[0]] = 0; return valueType;
  }
  // ¿Llama la función a su primer parámetro con algún argumento?
  resolvesValue(module: number, executor: number): boolean {
    const first: number = bindingChild(this.node(module,executor),EdgeRole.Params); const sid: number = first < 0 ? -1 : this.binding.files[module].declarations[first]; if (sid < 0) return false;
    let pending: number[] = [executor];
    for (let at: number = 0; at < pending.length; at = at + 1) {
      const n: rc<AstNode> = this.node(module,pending[at]); if (n.kind == NodeKind.CallExpression && this.reference(module,pending[at]) == sid && bindingChild(n,EdgeRole.Args) >= 0) return true;
      for (const edge of n.edges) pending.push(edge.node);
    }
    return false;
  }
  // Object.keys/values/entries de un Record (Map, en orden de inserción) o de un
  // objeto con campos (en orden de declaración); values y entries piden que todos
  // los campos tengan el mismo tipo.
  objectStaticCall(module: number, id: number, method: string): string {
    let args: number[] = []; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (args.length != 1) { for (const arg of args) this.expression(module,arg,""); this.report(module,id,"Object." + method + " requiere un argumento"); return "!error"; }
    const source: string = memoryValue(this.expression(module,args[0],"")); if (source.startsWith("!")) return "!error";
    let keyType: string = "string"; let valueType: string = "";
    if (this.dynamics && dynamicType(source)) {
      if (source == "unknown" || source == "$some" || genericBase(source) == "Optional") return this.unknownUse(module,args[0],source); this.requireDynamic(module,args[0],source); valueType = genericBase(source) == "$dict" ? genericArguments(source)[0] : source == "$obj" ? "unknown" : "any";
      return method == "keys" ? "string[]" : method == "entries" ? "[string," + valueType + "][]" : semanticArray(valueType);
    }
    if (genericBase(source) == "Map") { keyType = genericArguments(source)[0]; valueType = genericArguments(source)[1]; }
    else {
      const sid: number = this.nominalSymbol(source);
      if (sid < 0 || !["InterfaceDeclaration","ClassDeclaration"].includes(this.binding.symbols[sid].kind)) { this.report(module,args[0],"Object." + method + " acepta un Record o un objeto con campos, no " + this.displayType(source)); return "!error"; }
      const owner = this.binding.symbols[sid];
      for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Fields && this.attributeOf(owner.module,edge.node,AttributeKind.IsStatic) != "true") {
        const field: string = memoryValue(this.instantiateMember(source,this.symbolType(this.binding.files[owner.module].declarations[edge.node],owner.module,edge.node)));
        if (valueType == "") valueType = field;
        else if (valueType != field && method != "keys" && this.sharing && genericBase(field) != "Optional" && genericBase(valueType) != "Optional" && functionClose(field) < 0 && functionClose(valueType) < 0) { if (!splitTypes(valueType,"|").includes(field)) valueType = joinTypes(splitTypes(valueType,"|").concat([field]),"|"); }
        else if (valueType != field && this.graph.modules[module].anyValues) valueType = "any";
        else if (valueType != field && method != "keys") { this.report(module,id,"Object." + method + " necesita que todos los campos de " + this.displayType(source) + " tengan el mismo tipo"); return "!error"; }
      }
      if (valueType == "") valueType = "never";
    }
    // Como en TypeScript, las claves de un Record<"a" | "b", V> o de un enum son string.
    if (this.literalKeys(keyType).length > 0) keyType = "string"; else if (numericType(keyType)) { this.report(module,id,"Object." + method + " de un Record con claves number no está soportado: usa un Map"); return "!error"; }
    let result: string = keyType + "[]"; if (method == "values") result = semanticArray(valueType); if (method == "entries") result = "[" + keyType + "," + valueType + "][]"; if (splitTypes(valueType,"|").length > 1 && method == "entries") result = "[" + keyType + "," + valueType + "][]";
    if (method != "keys" && valueType == "never") { this.report(module,id,"Object." + method + " de un objeto sin campos"); return "!error"; }
    this.result.files[module].signatures[id] = "(" + source + ")=>" + result; return result;
  }
  arrayStaticCall(module: number, id: number, method: string, expected: string): string {
    let args: number[] = []; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (method == "isArray") {
      if (args.length != 1) { this.report(module,id,"Array.isArray requiere un argumento"); return "!error"; }
      const value: string = this.expression(module,args[0],"");
      // Con x: T | undefined, Array.isArray(x) es x !== undefined && Array.isArray(x!).
      if (this.sharing && genericBase(memoryValue(value)) == "Optional" && this.pure(module,args[0])) {
        const none: number = this.addNode(module,NodeKind.IdentifierExpression,id,[new AstAttribute(AttributeKind.Name,"undefined")],[]); this.binding.files[module].valueTargets[none] = this.lookup(this.binding.files[module].nodeScopes[id],"undefined",false);
        const there: number = this.addNode(module,NodeKind.BinaryExpression,id,[new AstAttribute(AttributeKind.Operator,"!="),new AstAttribute(AttributeKind.Form,"loose")],[new AstEdge(EdgeRole.Left,this.copyTree(module,args[0])),new AstEdge(EdgeRole.Right,none)]);
        const own: rc<AstNode> = this.node(module,id); const inner: number = this.addNode(module,NodeKind.UnaryExpression,id,[new AstAttribute(AttributeKind.Operator,"value!")],[new AstEdge(EdgeRole.Operand,args[0])]);
        const test: number = this.addNode(module,NodeKind.MemberCallExpression,id,own.attributes,[new AstEdge(EdgeRole.Object,bindingChild(own,EdgeRole.Object)),new AstEdge(EdgeRole.Args,inner)]);
        this.setNode(module,id,NodeKind.BinaryExpression,[new AstAttribute(AttributeKind.Operator,"&&")],[new AstEdge(EdgeRole.Left,there),new AstEdge(EdgeRole.Right,test)]); return this.expressionInner(module,id,expected);
      }
      this.result.files[module].signatures[id] = "(" + value + ")=>boolean"; return "boolean";
    }
    if (method == "of") {
      let element: string = semanticElement(expected) != "" && expected.endsWith("[]") ? semanticElement(expected) : "";
      let actual: string[] = [];
      for (const arg of args) {
        let value: string = memoryValue(this.expression(module,arg,element)); if (literalType(value)) value = literalKind(value);
        if (element == "") element = value;
        this.requireType(module,arg,value,element); actual.push(element);
      }
      if (element == "") { this.report(module,id,"Array.of() sin elementos necesita un tipo de destino"); return "!error"; }
      this.result.files[module].signatures[id] = "(" + actual.join(",") + ")=>" + element + "[]"; return element + "[]";
    }
    // Array.from(fuente, mapFn?): fuente array, Set, Map o string.
    if (args.length < 1 || args.length > 2) { for (const arg of args) this.expression(module,arg,""); this.report(module,id,"Aridad incorrecta de Array.from"); return "!error"; }
    const source: string = memoryValue(this.expression(module,args[0],""));
    let element: string = "";
    if (this.dynamics && dynamicType(source)) { element = this.dynamicItem(source); if (element == "" || splitTypes(source,"|").length > 1) return this.unknownUse(module,args[0],source); }
    else if (source.endsWith("[]")) element = semanticElement(source);
    else if (genericBase(source) == "Set") element = genericArguments(source)[0];
    else if (genericBase(source) == "Map") element = "[" + genericArguments(source)[0] + "," + genericArguments(source)[1] + "]";
    else if (source == "string") element = "string"; else if (genericBase(source) == "Generator") element = genericArguments(source)[0]; else if (typedArrayElement(source) != "") element = "number";
    else { this.report(module,args[0],"Array.from acepta un array, Set, Map, generador o string, no " + this.displayType(source)); return "!error"; }
    if (args.length == 1) { this.result.files[module].signatures[id] = "(" + source + ")=>" + element + "[]"; return element + "[]"; }
    const callback: string = this.expression(module,args[1],this.untypedArrow(module,args[1]) ? "(" + element + ",number)=>!any" : "");
    if (functionClose(callback) < 0) { this.report(module,args[1],"Array.from requiere un callback como segundo argumento"); return "!error"; }
    const inputs: string[] = functionParams(callback);
    if (inputs.length < 1 || inputs.length > 2) { this.report(module,args[1],"El callback de Array.from recibe (valor) o (valor, índice)"); return "!error"; }
    this.requireType(module,args[1],memoryValue(inputs[0]),element);
    if (inputs.length == 2) this.requireType(module,args[1],memoryValue(inputs[1]),"number");
    const result: string = functionReturn(callback);
    this.result.files[module].signatures[id] = "(" + source + "," + callback + ")=>" + result + "[]"; return result + "[]";
  }

  // Número de argumentos de la llamada id (0 si no es una llamada).
  // Tipo del primer argumento si es el RegExp de estatic:regexp ("" si no).
  regexpArgument(module: number, id: number): string {
    let first: number = -1; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args && first < 0) first = edge.node;
    if (first < 0) return "";
    const argument: string = memoryValue(this.expression(module,first,""));
    const sid: number = this.nominalSymbol(argument); if (sid < 0 || this.binding.symbols[sid].kind != "ClassDeclaration" || this.binding.symbols[sid].module < 0) return "";
    return this.graph.modules[this.binding.symbols[sid].module].file.endsWith("runtime/lib/regexp.ts") ? argument : "";
  }
  // replace(/re/, (todo, grupo1, …, posición) => …): los tipos salen de los grupos del literal. "" si no es una función.
  replacer(module: number, id: number): string {
    let args: number[] = []; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (args.length != 2 || this.kindOf(module,args[1]) != NodeKind.ArrowFunctionExpression) return "";
    let count: number = 0; for (const edge of this.node(module,args[1]).edges) if (edge.role == EdgeRole.Params) count = count + 1; let inputs: string[] = [];
    let groups: number = -1; if (this.kindOf(module,args[0]) == NodeKind.NewExpression) { const literal: number = this.childOf(module,args[0],EdgeRole.Args); if (literal >= 0 && this.kindOf(module,literal) == NodeKind.LiteralExpression) groups = regexpGroups(this.attributeOf(module,literal,AttributeKind.Value)); }
    if (count > 1 && groups < 0) { this.report(module,args[1],"Una función de replace con varios parámetros necesita la expresión regular escrita en la llamada: /re/"); return "()=>string"; }
    if (groups >= 0 && count > groups + 3) { this.report(module,args[1],"La función de replace recibe como mucho " + numberToString(groups + 3) + " parámetros"); return "()=>string"; }
    for (let at: number = 0; at < count; at = at + 1) inputs.push(groups >= 0 && at == groups + 1 ? "number" : "string");
    return "(" + inputs.join(",") + ")=>string";
  }
  firstArgumentKind(module: number, id: number): NodeKind {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) return this.kindOf(module,edge.node);
    return NodeKind.Program;
  }
  spreadArgument(module: number, id: number): boolean {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args && this.kindOf(module,edge.node) == NodeKind.SpreadElement) return true;
    return false;
  }
  callArity(module: number, id: number): number {
    let count: number = 0; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) count = count + 1;
    return count;
  }
  // Miembros de los tipos del runtime que el checker resuelve a mano (para sugerir "¿querías decir 'push'?").
  // Hay un test que comprueba que cada nombre se acepta, para que la lista no se desfase.
  builtinMemberNames(valueType: string): string[] {
    const plain: string = memoryValue(valueType);
    if (numericType(plain)) return ["toExponential","toFixed","toPrecision","toString"];
    if (plain == "string") return ["length","at","charAt","charCodeAt","codePointAt","concat","endsWith","includes","indexOf","lastIndexOf","localeCompare","normalize","match","matchAll","padEnd","padStart","repeat","replace","replaceAll","search","slice","split","startsWith","substr","substring","toLowerCase","toString","toUpperCase","trim","trimEnd","trimStart"];
    if (plain.endsWith("[]")) return ["length","at","concat","entries","every","fill","filter","find","findIndex","findLast","findLastIndex","flat","flatMap","forEach","includes","indexOf","join","keys","lastIndexOf","map","pop","push","reduce","reduceRight","reverse","shift","slice","some","sort","splice","toReversed","toSorted","toSpliced","unshift","values","with"];
    if (genericBase(plain) == "Map") return ["size","clear","delete","entries","forEach","get","has","keys","set","values"];
    if (genericBase(plain) == "Set") return ["size","add","clear","delete","entries","forEach","has","keys","values"];
    return [];
  }
  memberNames(valueType: string): string[] {
    const builtin: string[] = this.builtinMemberNames(valueType); if (builtin.length > 0) return builtin;
    let names: string[] = []; let receiver: string = memoryValue(valueType); if (receiver.startsWith("class:")) receiver = receiver.slice(6,receiver.length);
    for (const part of splitTypes(receiver,"&")) {
      const owner: number = this.nominalSymbol(part); if (owner < 0) continue;
      const s: rc<BindingSymbol> = this.binding.symbols[owner];
      for (const i of this.scopeMembers(s.module,s.node)) { const item = this.binding.symbols[i]; if (item.name != "constructor" && !names.includes(item.name)) names.push(item.name); }
    }
    return names;
  }
  // Firma legible de una declaración: `f(x: number, y: string): number`.
  signatureText(ownerModule: number, candidate: number): string {
    const declaration: rc<AstNode> = this.node(ownerModule,candidate); const signature: string = this.signature(ownerModule,candidate);
    const parameters: string[] = functionParams(signature); let shown: string[] = []; let at: number = 0;
    for (const edge of declaration.edges) if (edge.role == EdgeRole.Params) {
      const param: rc<AstNode> = this.node(ownerModule,edge.node); const marker: string = param.get(AttributeKind.Variadic) == "true" ? "..." : "";
      const optional: string = param.get(AttributeKind.Optional) == "true" ? "?" : "";
      const shownType: string = optional != "" && genericBase(parameters[at]) == "Optional" ? genericArguments(parameters[at])[0] : parameters[at];
      if (at < parameters.length) shown.push(marker + param.get(AttributeKind.Name) + optional + ": " + this.displayType(shownType)); at = at + 1;
    }
    return this.attributeOf(ownerModule,candidate,AttributeKind.Name) + "(" + shown.join(", ") + "): " + this.displayType(functionReturn(signature));
  }
  // Con sobrecargas, la lista de firmas candidatas ayuda a ver cuál se quería llamar.
  signatureList(ownerModule: number, candidates: number[]): string {
    if (candidates.length < 2 || candidates.length > 6) return "";
    let lines: string[] = []; for (const candidate of candidates) lines.push(this.signatureText(ownerModule,candidate));
    return "\nnota: firmas disponibles: " + lines.join(" | ");
  }
  // Una sola declaración candidata: dice si sobran o faltan argumentos o cuál no encaja (en el argumento, no en la llamada).
  explainCall(module: number, id: number, ownerModule: number, candidate: number, args: number[], actual: string[]): boolean {
    const declaration: rc<AstNode> = this.node(ownerModule,candidate);
    for (const edge of declaration.edges) if (edge.role == EdgeRole.TypeParameters) return false;
    for (const argument of args) { const kind: NodeKind = this.kindOf(module,argument); if (kind == NodeKind.SpreadElement || kind == NodeKind.NamedArgumentExpression) return false; }
    let required: number = 0; let total: number = 0; let names: string[] = []; let paramNodes: number[] = [];
    for (const edge of declaration.edges) if (edge.role == EdgeRole.Params) {
      const param: rc<AstNode> = this.node(ownerModule,edge.node);
      if (param.get(AttributeKind.Variadic) == "true") return false;
      if (param.get(AttributeKind.Optional) != "true" && bindingChild(param,EdgeRole.DefaultValue) < 0) required = required + 1;
      names.push(param.get(AttributeKind.Name)); paramNodes.push(edge.node); total = total + 1;
    }
    const name: string = this.attributeOf(ownerModule,candidate,AttributeKind.Name); const shown: string = this.signatureText(ownerModule,candidate);
    const ownerFile: string = this.graph.modules[ownerModule].file;
    const parameters: string[] = functionParams(this.signature(ownerModule,candidate));
    if (args.length < required || args.length > total) {
      const expected: string = required == total ? numberToString(total) : "de " + numberToString(required) + " a " + numberToString(total);
      let extra: string = relatedArg(ownerFile, declaration.start.offset, declaration.end.endOffset, "'" + name + "' se declara aquí");
      if (args.length < required && args.length < paramNodes.length && args.length < parameters.length) {
        const missingNode: rc<AstNode> = this.node(ownerModule, paramNodes[args.length]);
        const missingName: string = names[args.length];
        const missingType: string = this.displayType(parameters[args.length]);
        extra = extra + relatedArg(ownerFile, missingNode.start.offset, missingNode.end.endOffset, "parámetro '" + missingName + "' declarado aquí");
        extra = extra + primaryLabelArg("falta el argumento '" + missingName + ": " + missingType + "'");
      }
      this.report(module,id,"E3007: Número de argumentos incorrecto al llamar a '" + name + "': esperados " + expected + ", recibidos " + numberToString(args.length) + "\nnota: firma: " + shown + catalogArg("funcion",name) + catalogArg("esperado",expected) + catalogArg("recibidos",numberToString(args.length)) + catalogArg("firma",shown) + extra);
      return true;
    }
    for (let a: number = 0; a < args.length && a < parameters.length; a = a + 1) {
      const target: string = parameters[a]; const inner: string = genericBase(target) == "Optional" ? genericArguments(target)[0] : target;
      const argNode: number = this.argumentValue(module,args[a]);
      if (this.compatible(actual[a],target) || this.compatible(actual[a],inner) || this.literalMatchesNode(module,argNode,actual[a],target)) continue;
      if (this.literalMismatch(module,argNode,actual[a],target)) return true;
      let extra: string = "";
      if (a < paramNodes.length) {
        const pNode: rc<AstNode> = this.node(ownerModule, paramNodes[a]);
        extra = relatedArg(ownerFile, pNode.start.offset, pNode.end.endOffset, "parámetro '" + names[a] + "' declarado aquí");
      }
      this.report(module,args[a],"E3008: Argumento " + numberToString(a + 1) + " de '" + name + "' ('" + names[a] + "'): se esperaba '" + this.displayType(target) + "' y se encontró '" + this.displayType(actual[a]) + "'\nnota: firma: " + shown + catalogArg("numero",numberToString(a + 1)) + catalogArg("funcion",name) + catalogArg("parametro",names[a]) + catalogArg("esperado",this.displayType(target)) + catalogArg("encontrado",this.displayType(actual[a])) + catalogArg("firma",shown) + extra);
      return true;
    }
    return false;
  }
  unknownMember(valueType: string, name: string, module: number = -1, id: number = -1): string {
    const display: string = this.displayType(valueType);
    const message: string = "E3002: El tipo '" + display + "' no declara el miembro '" + name + "'";
    const args: string = catalogArg("tipo", display) + catalogArg("miembro", name);
    if (display == "ProcessReadable") return message + "\nayuda: un stream de lectura (process.stdin, child.stdout) solo tiene .on(\"data\" | \"end\", ...)\nnota: para dejar de leer antes de que acabe la entrada, usa process.exit(código)" + args + catalogVariant("lectura");
    if (display == "ProcessWritable") return message + "\nayuda: un stream de escritura (process.stdout, child.stdin) tiene .write(texto) y .end()" + args + catalogVariant("escritura");
    const names: string[] = this.memberNames(valueType);
    const suggestion: string = closestName(name, names);
    if (suggestion != "") {
      let fix: string = "";
      if (module >= 0 && id >= 0) {
        const n: rc<AstNode> = this.node(module, id);
        if (n.kind == NodeKind.MemberExpression && n.end.endOffset >= n.start.offset + name.length) {
          fix = suggestionArg(this.graph.modules[module].file, n.end.endOffset - name.length, n.end.endOffset, suggestion, "cambia '" + name + "' por '" + suggestion + "'", false);
        }
      }
      return message + "\nayuda: ¿querías decir '" + suggestion + "'?" + args + catalogArg("sugerencia", suggestion) + catalogVariant("sugerencia") + fix;
    }
    if (names.length > 0 && names.length <= 10) return message + "\nnota: miembros de '" + display + "': " + names.join(", ") + args + catalogArg("miembros", names.join(", ")) + catalogVariant("lista");
    return message + args;
  }
  memberSymbol(valueType: string, name: string): number {
    let receiver: string = memoryValue(valueType); if (receiver.startsWith("class:")) receiver = receiver.slice(6,receiver.length);
    const parts: string[] = splitTypes(receiver,"&");
    if (parts.length > 1) { for (const part of parts) { const found: number = this.memberSymbol(part,name); if (found >= 0) return found; } return -1; }
    const owner: number = this.nominalSymbol(receiver); if (owner < 0) return -1;
    const s: rc<BindingSymbol> = this.binding.symbols[owner];
    const base: string = s.kind == "ClassDeclaration" && name != "" ? this.parentClass(receiver) : "";
    for (const i of this.scopeMembers(s.module,s.node)) if (this.binding.symbols[i].name == name && !(base != "" && this.inheritedCopy(i))) return i;
    return base == "" ? -1 : this.memberSymbol(valueType.startsWith("class:") ? "class:" + base : base,name);
  }
  // --inheritance (#535). La clase de la que hereda ese tipo: Base<string> para Caja<string>. "" si ninguna.
  parentClass(text: string): string {
    if (!this.hierarchy) return ""; const value: string = text.startsWith("class:") ? text.slice(6,text.length) : memoryValue(text); const sid: number = this.nominalSymbol(value); if (sid < 0) return ""; const s = this.binding.symbols[sid];
    if (s.kind != "ClassDeclaration" || s.module < 0 || s.node < 0 || !this.graph.modules[s.module].inheritance) return "";
    let base: string = ""; const known: Optional<string> = this.parentTypes.get(sid);
    if (known.isPresent()) base = known.value();
    else {
      const source: string = this.attributeOf(s.module,s.node,AttributeKind.Extends); this.parentTypes.set(sid,""); if (source == "") return "";
      base = this.annotation(s.module,s.node,source); const owner: number = this.nominalSymbol(base); if (owner < 0 || this.binding.symbols[owner].kind != "ClassDeclaration") base = ""; this.parentTypes.set(sid,base);
    }
    return base == "" ? "" : this.ownSubstitution(value,base);
  }
  // Un campo que está en la clase solo como copia de la declaración de su padre.
  inheritedCopy(sid: number): boolean { const s = this.binding.symbols[sid]; return s.kind == "ClassField" && s.node >= 0 && this.attributeOf(s.module,s.node,AttributeKind.Type).startsWith("$fieldof$"); }
  // ¿Es `text` esa clase o una hija suya?
  derives(text: string, target: number): boolean {
    let at: string = memoryValue(text); let steps: number = 0; while (at != "" && steps < 64) { if (this.nominalSymbol(at) == target) return true; at = this.parentClass(at); steps = steps + 1; } return false;
  }
  // La clase con sus propios parámetros de tipo: Caja<@T>.
  openClass(sid: number): string {
    const s = this.binding.symbols[sid]; let inputs: string[] = []; for (const p of this.genericParameters(sid)) inputs.push("@" + numberToString(this.binding.files[s.module].declarations[p]));
    return this.nominal(sid) + (inputs.length > 0 ? "<" + inputs.join(",") + ">" : "");
  }
  // Un método que devuelve `this`, llamado sobre un hijo, devuelve el hijo.
  returnsReceiver(module: number, node: number, valueType: string, receiver: string): string {
    if (!this.hierarchy || module < 0 || node < 0 || functionClose(valueType) < 0) return valueType; if (this.kindOf(module,node) != NodeKind.ClassMethod || this.attributeOf(module,node,AttributeKind.ReturnType) != "this" || this.nominalSymbol(memoryValue(receiver)) < 0) return valueType;
    return "(" + functionParams(valueType).join(",") + ")=>" + memoryValue(receiver);
  }
  // super(…) y super.m(…), que llegan como this."$super."(…) y this."$super.m"(…).
  superCall(module: number, id: number, expected: string): string {
    const n: rc<AstNode> = this.node(module,id); const object: number = bindingChild(n,EdgeRole.Object); const own: string = memoryValue(this.expression(module,object,"")); const base: string = this.parentClass(own); if (base == "") return "!error";
    const name: string = n.get(AttributeKind.Method).slice(7,n.get(AttributeKind.Method).length); this.result.files[module].receivers[id] = base;
    if (name == "") {
      const constructor: number = this.memberSymbol(base,"constructor"); if (constructor >= 0) { this.result.files[module].members[id] = constructor; this.call(module,id,this.instantiateMember(base,this.symbolType(constructor,module,id)),constructor,base); return "void"; }
      for (const edge of n.edges) if (edge.role == EdgeRole.Args) { this.report(module,edge.node,"E4506: '" + this.displayType(base) + "' no tiene constructor: super() va sin argumentos"); return "void"; }
      this.result.files[module].signatures[id] = "()=>void"; return "void";
    }
    const valueType: string = this.member(module,id,base,name); if (valueType == "!error") return valueType; const member: number = this.result.files[module].members[id];
    if (member < 0 || this.binding.symbols[member].kind != "ClassMethod") { this.report(module,id,"E4506: super." + name + " no es un método de '" + this.displayType(base) + "'\nayuda: los campos heredados se usan con this"); return "!error"; }
    if (this.attributeOf(this.binding.symbols[member].module,this.binding.symbols[member].node,AttributeKind.Abstract) == "true") { this.report(module,id,"E4507: super." + name + " es abstract: no hay nada que ejecutar"); return "!error"; }
    return this.call(module,id,valueType,member,base,expected);
  }
  // Una clase hija: lo que redefine encaja con lo heredado, y no falta nada por implementar.
  childContract(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const own: string = this.openClass(this.binding.files[module].declarations[id]); const base: string = this.parentClass(own); if (base == "") return;
    this.result.files[module].types[id] = this.parentClass(own); const label: string = n.get(AttributeKind.Name);
    for (const edge of n.edges) if (edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) {
      const member: rc<AstNode> = this.node(module,edge.node); const name: string = member.get(AttributeKind.Name); const sid: number = this.binding.files[module].declarations[edge.node]; if (sid < 0 || name == "constructor" || this.inheritedCopy(sid)) continue;
      this.redefinition(module,edge.node,sid,base,own,label);
    }
    for (const sid of this.scopeMembers(module,id)) if (this.binding.symbols[sid].kind == "ClassField" && this.kindOf(module,this.binding.symbols[sid].node) == NodeKind.Parameter) this.redefinition(module,this.binding.symbols[sid].node,sid,base,own,label);
    this.earlyCalls(module,id,own);
    if (n.get(AttributeKind.Abstract) == "true") return; let missing: string[] = []; let at: string = base; let steps: number = 0;
    while (at != "" && steps < 64) {
      const owner = this.binding.symbols[this.nominalSymbol(at)];
      for (const edge of this.node(owner.module,owner.node).edges) if ((edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) && this.attributeOf(owner.module,edge.node,AttributeKind.Abstract) == "true") {
        const name: string = this.attributeOf(owner.module,edge.node,AttributeKind.Name); const found: number = this.memberSymbol(own,name);
        if (found >= 0 && this.attributeOf(this.binding.symbols[found].module,this.binding.symbols[found].node,AttributeKind.Abstract) == "true" && !missing.includes(name)) missing.push(name);
      }
      at = this.parentClass(at); steps = steps + 1;
    }
    if (missing.length > 0) this.report(module,id,"E4507: '" + label + "' no implementa '" + missing.join("', '") + "' de '" + this.displayType(base) + "'\nayuda: escríbelo en '" + label + "', o declárala abstract class");
  }
  redefinition(module: number, node: number, sid: number, base: string, own: string, label: string): void {
    const member: rc<AstNode> = this.node(module,node); const name: string = member.get(AttributeKind.Name); const isStatic: boolean = member.get(AttributeKind.IsStatic) == "true"; const inherited: number = this.memberSymbol(isStatic ? "class:" + base : base,name);
    if (inherited < 0) { if (member.get(AttributeKind.Override) == "true") this.report(module,node,"E4506: '" + name + "' lleva override, pero '" + this.displayType(base) + "' no tiene ese método"); return; }
    const s = this.binding.symbols[inherited]; const old: rc<AstNode> = this.node(s.module,s.node); const from: string = "'" + name + "' de '" + this.displayType(base) + "'"; const method: boolean = this.binding.symbols[sid].kind == "ClassMethod";
    if ((old.get(AttributeKind.IsStatic) == "true") != isStatic) { this.report(module,node,"E4506: " + from + (isStatic ? " no es static" : " es static") + " y en '" + label + "' sí cambia"); return; }
    if (old.get(AttributeKind.Access) == "private") { this.report(module,node,"E4506: " + from + " es privado: '" + label + "' no puede tener otro '" + name + "'\nayuda: declara el del padre protected, o usa otro nombre"); return; }
    if (old.get(AttributeKind.Access) != "protected" && ["private","protected"].includes(member.get(AttributeKind.Access))) { this.report(module,node,"E4506: " + from + " es público y no puede ser " + member.get(AttributeKind.Access) + " en '" + label + "'"); return; }
    if ((s.kind == "ClassMethod") != method) { this.report(module,node,"E4506: " + from + (method ? " es un campo" : " es un método") + " y en '" + label + "' es " + (method ? "un método" : "un campo")); return; }
    const actual: string = this.symbolType(sid,module,node); const wanted: string = this.instantiateMember(base,this.symbolType(inherited,module,node)); if (actual.startsWith("!") || wanted.startsWith("!")) return;
    if (!method) {
      if (isStatic) return;
      // El campo es el mismo: ocupa el sitio del heredado.
      if (actual != wanted) this.report(module,node,"E4506: " + from + " es '" + this.displayType(wanted) + "' y en '" + label + "' es '" + this.displayType(actual) + "'\nayuda: un campo heredado conserva su tipo; dale valor en el constructor o usa un parámetro de tipo");
      else if (member.kind == NodeKind.ClassField && this.childOf(module,node,EdgeRole.DefaultValue) < 0 && old.get(AttributeKind.Abstract) != "true") this.report(module,node,"E4506: " + from + " se declara otra vez en '" + label + "' sin valor: en JavaScript eso lo borra\nayuda: quita esta línea (ya se hereda) o dale un valor");
      return;
    }
    if (old.get(AttributeKind.Generator) != member.get(AttributeKind.Generator)) { this.report(module,node,"E4506: " + from + " y el de '" + label + "' tienen que ser los dos generadores, o ninguno"); return; }
    let generic: boolean = false; for (const edge of member.edges) if (edge.role == EdgeRole.TypeParameters) generic = true; for (const edge of old.edges) if (edge.role == EdgeRole.TypeParameters) generic = true;
    if (isStatic) return; if (generic) { this.report(module,node,"E4506: no se puede redefinir un método con parámetros de tipo propios: " + from + "\nayuda: pon el parámetro de tipo en la clase"); return; }
    // Los parámetros de un método redefinido son contravariantes: debe aceptar todo lo que acepta el padre.
    const a: string[] = functionParams(actual); const w: string[] = functionParams(wanted); let fits: boolean = functionReturn(wanted) == functionReturn(actual) || this.compatible(functionReturn(actual),functionReturn(wanted));
    for (let at: number = 0; at < a.length; at = at + 1) { if (at >= w.length) { if (genericBase(a[at]) != "Optional") fits = false; } else if (a[at].startsWith("...") || w[at].startsWith("...")) { if (a[at] != w[at] || a.length != w.length) fits = false; } else if (!this.compatible(w[at],a[at])) fits = false; }
    for (let at: number = a.length; at < w.length; at = at + 1) if (w[at].startsWith("...")) fits = false;
    if (!fits) this.report(module,node,"E4506: '" + name + "' es '" + this.displayType(actual) + "' en '" + label + "' y '" + this.displayType(wanted) + "' en '" + this.displayType(base) + "'\nayuda: quien tenga un '" + this.displayType(base) + "' llamará a '" + name + "' con ese tipo");
  }
  // Un constructor que llama a un método redefinido lo ejecuta antes de que el hijo dé valor a sus
  // campos: en JavaScript los lee como undefined, que aquí no se puede guardar en su tipo.
  earlyCalls(module: number, id: number, own: string): void {
    let at: string = this.parentClass(own); let steps: number = 0;
    while (at != "" && steps < 64) {
      const constructor: number = this.ownMember(at,"constructor"); let pending: string[] = []; let seen: string[] = []; const base = this.binding.symbols[this.nominalSymbol(at)];
      if (constructor >= 0) this.thisUses(base.module,this.childOf(base.module,this.binding.symbols[constructor].node,EdgeRole.Body),pending,true,false);
      for (const edge of this.node(base.module,base.node).edges) if (edge.role == EdgeRole.Fields) this.thisUses(base.module,this.childOf(base.module,edge.node,EdgeRole.DefaultValue),pending,true,false);
      for (let k: number = 0; k < pending.length; k = k + 1) {
        const name: string = pending[k]; if (seen.includes(name)) continue; seen.push(name); const method: number = this.memberSymbol(own,name); if (method < 0 || this.binding.symbols[method].kind != "ClassMethod") continue;
        const m = this.binding.symbols[method]; const body: number = this.childOf(m.module,m.node,EdgeRole.Body); if (body < 0) continue; this.thisUses(m.module,body,pending,true,false);
        let reads: string[] = []; this.thisUses(m.module,body,reads,false,false); let assigned: string[] = []; this.thisUses(m.module,body,assigned,false,true);
        for (const field of reads) {
          const found: number = this.memberSymbol(own,field); if (found < 0 || this.binding.symbols[found].kind != "ClassField") continue; const f = this.binding.symbols[found]; let owner: number = -1; if (f.scope >= 0) owner = this.binding.files[f.module].declarations[this.binding.scopes[f.scope].node];
          if (owner < 0 || this.derives(at,owner) || this.attributeOf(f.module,f.node,AttributeKind.IsStatic) == "true" || assigned.includes(field) || !((f.module == module && this.binding.scopes[f.scope].node == id) || (m.module == module && this.binding.files[module].parents[m.node] == id))) continue;
          this.report(m.module,m.node,"E4508: '" + name + "' lee 'this." + field + "', y el constructor de '" + this.displayType(at) + "' lo llama antes de que '" + this.displayType(own) + "' le dé valor: en JavaScript sería undefined\nayuda: llama a '" + name + "' después de crear el objeto, o pasa ese valor a super(…)"); return;
        }
      }
      at = this.parentClass(at); steps = steps + 1;
    }
  }
  // [new Dog(), new Cat()] sin anotar: el array es de la clase padre más cercana. "" si no hay, o si
  // se desestructura ahí mismo (const [d, c] = […] conserva el tipo de cada uno).
  commonClass(module: number, id: number, items: string[]): string {
    const parent: number = this.binding.files[module].parents[id]; if (parent >= 0 && this.kindOf(module,parent) == NodeKind.VariableDeclaration && this.attributeOf(module,parent,AttributeKind.Pattern) != "") return "";
    let common: string = items[0]; let steps: number = 0;
    while (common != "" && steps < 64) { let all: boolean = memoryMode(common) == "" && this.nominalSymbol(common) >= 0 && this.binding.symbols[this.nominalSymbol(common)].kind == "ClassDeclaration"; for (const item of items) if (all && item != common && !this.compatible(item,common)) all = false; if (all) return common; common = this.parentClass(common); steps = steps + 1; }
    return "";
  }
  ownMember(text: string, name: string): number { const s = this.binding.symbols[this.nominalSymbol(text)]; for (const i of this.scopeMembers(s.module,s.node)) if (this.binding.symbols[i].name == name) return i; return -1; }
  // Los this.m(…) que ejecuta ese código (calls), o los this.campo que lee, o a los que da valor
  // (writes). Una función guardada para luego no cuenta; la que se pasa a forEach o map, sí.
  thisUses(module: number, id: number, found: ref<string[]>, calls: boolean, writes: boolean): void {
    if (id < 0) return; const n: rc<AstNode> = this.node(module,id); if (n.kind == NodeKind.ClassDeclaration || n.kind == NodeKind.FunctionDeclaration) return;
    if (n.kind == NodeKind.ArrowFunctionExpression) { const parent: number = this.binding.files[module].parents[id]; if (parent < 0 || this.kindOf(module,parent) != NodeKind.MemberCallExpression || !["forEach","map","filter","find","some","every","reduce","sort","flatMap","findIndex"].includes(this.attributeOf(module,parent,AttributeKind.Method))) return; }
    const object: number = bindingChild(n,EdgeRole.Object); const self: boolean = object >= 0 && this.kindOf(module,object) == NodeKind.IdentifierExpression && this.attributeOf(module,object,AttributeKind.Name) == "this";
    if (self && calls && n.kind == NodeKind.MemberCallExpression) { const name: string = n.get(AttributeKind.Method); if (!name.startsWith("$super.")) found.push(name); }
    if (self && !calls && n.kind == NodeKind.MemberExpression) { const parent: number = this.binding.files[module].parents[id]; if ((parent >= 0 && this.kindOf(module,parent) == NodeKind.AssignmentExpression && this.childOf(module,parent,EdgeRole.Target) == id) == writes) found.push(n.get(AttributeKind.Member)); }
    for (const edge of n.edges) this.thisUses(module,edge.node,found,calls,writes);
  }
  // #241: new ArrayBuffer(n); new Uint8Array(n | number[]); new Uint8Array(ref(buf), offset?, length?)
  // y new DataView(ref(buf), offset?, length?). Una vista es un préstamo del buffer: ref<X> o constRef<X>.
  bytesConstruct(module: number, id: number, valueType: string): string {
    const n: rc<AstNode> = this.node(module,id); let args: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    let actual: string[] = []; for (const arg of args) actual.push(this.expression(module,arg,""));
    if (args.length == 0) { this.report(module,id,"new " + valueType + " necesita un argumento"); return "!error"; }
    for (const value of actual) if (value == "!error") return "!error";
    const first: string = actual[0];
    if (borrowedType(first) && memoryValue(first) == "ArrayBuffer" && valueType != "ArrayBuffer") {
      if (args.length > 3) { this.report(module,id,"Una vista acepta como mucho (buffer, offset, length)"); return "!error"; }
      let params: string[] = [first]; for (let at: number = 1; at < args.length; at = at + 1) { this.requireType(module,args[at],actual[at],"number"); params.push("number"); }
      return this.bytesSignature(module,id,params,memoryMode(first) + "<" + valueType + ">");
    }
    if (memoryValue(first) == "ArrayBuffer" && valueType != "ArrayBuffer") { this.report(module,args[0],"Una vista toma prestado el buffer de forma explícita\nayuda: new " + valueType + "(ref(buffer)) o new " + valueType + "(constRef(buffer))"); return "!error"; }
    if (valueType == "DataView") { this.report(module,args[0],"DataView solo es una vista: new DataView(ref(buffer))"); return "!error"; }
    if (args.length > 1) { this.report(module,id,"new " + valueType + "(n) acepta un solo argumento"); return "!error"; }
    if (valueType != "ArrayBuffer" && memoryValue(first) == "number[]") return this.bytesSignature(module,id,["number[]"],valueType);
    this.requireType(module,args[0],memoryValue(first),"number");
    return this.bytesSignature(module,id,["number"],valueType);
  }
  // #239: new WeakRef(x) con x un rc<T> da un weak<T>.
  weakKeyAllowed(module: number, text: string): boolean {
    const plain: string = memoryValue(text);
    if (!this.graph.modules[module].refObjects) {
      const keySymbol: number = this.nominalSymbol(plain);
      return keySymbol >= 0 && this.binding.symbols[keySymbol].kind == "ClassDeclaration";
    }
    if (plain == "" || plain.startsWith("!") || literalType(plain) || numericType(plain) || ["number","string","boolean","void","undefined","null","bigint","symbol","never","unknown","any"].includes(plain)) return false;
    const unionParts: string[] = splitTypes(plain,"|");
    if (unionParts.length > 1) { for (const part of unionParts) if (!this.weakKeyAllowed(module,part)) return false; return true; }
    const interParts: string[] = splitTypes(plain,"&");
    if (interParts.length > 1) { for (const part of interParts) if (!this.weakKeyAllowed(module,part)) return false; return true; }
    if (plain.endsWith("[]") || semanticTuple(plain) || functionClose(plain) >= 0) return true;
    const base: string = genericBase(plain);
    if (["Map","Set","WeakMap","WeakSet"].includes(base)) return true;
    const sym: number = this.nominalSymbol(plain);
    return sym >= 0 && ["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[sym].kind);
  }
  weakRefConstruct(module: number, id: number): string {
    let args: number[] = []; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (args.length != 1) { this.report(module,id,"new WeakRef necesita un argumento"); return "!error"; }
    const actual: string = this.expression(module,args[0],""); if (actual == "!error") return actual;
    if (this.graph.modules[module].refObjects) {
      if (!this.weakKeyAllowed(module,actual)) { this.report(module,args[0],"WeakRef solo apunta a un objeto o clase, no a '" + actual + "'"); return "!error"; }
      const result: string = "weak<" + memoryValue(actual) + ">";
      this.result.files[module].conversions[args[0]] = result; this.result.files[module].signatures[id] = "(" + actual + ")=>" + result; return result;
    }
    if (memoryMode(actual) != "rc") { this.report(module,args[0],"WeakRef solo apunta a un rc<T>: el objeto tiene que ser compartido\nayuda: crea el objeto como rc<T> (T^)"); return "!error"; }
    const result: string = "weak<" + memoryInner(actual) + ">";
    this.result.files[module].conversions[args[0]] = result; this.result.files[module].signatures[id] = "(" + actual + ")=>" + result; return result;
  }
  // #409: ...origen dentro de un literal: aporta los campos del destino que tiene el origen (con su tipo).
  spreadOptional(member: number): boolean { const s: rc<BindingSymbol> = this.binding.symbols[member]; return s.module >= 0 && s.node >= 0 && this.attributeOf(s.module,s.node,AttributeKind.Optional) == "true"; }
  // ¿Tiene el tipo todos los campos que aporta el literal { ...a, ...b, c: 1 }?
  coversSpread(module: number, id: number, target: string): boolean {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Properties) {
      if (this.kindOf(module,edge.node) != NodeKind.SpreadElement) { if (this.memberSymbol(target,this.attributeOf(module,edge.node,AttributeKind.Key)) < 0) return false; continue; }
      const source: number = this.nominalSymbol(memoryValue(this.expression(module,this.childOf(module,edge.node,EdgeRole.Expression),""))); if (source < 0) continue; const owner: rc<BindingSymbol> = this.binding.symbols[source];
      for (const field of this.node(owner.module,owner.node).edges) if (field.role == EdgeRole.Fields && this.memberSymbol(target,this.attributeOf(owner.module,field.node,AttributeKind.Name)) < 0) return false;
    }
    return true;
  }
  objectSpread(module: number, id: number, expected: string, contracts: string[], fields: ref<string[]>, later: string[]): void {
    const sourceNode: number = bindingChild(this.node(module,id),EdgeRole.Expression); const source: string = memoryValue(this.expression(module,sourceNode,""));
    if (source == "!error") return;
    if (this.nominalSymbol(source) < 0) { this.report(module,id,"Solo se puede expandir un objeto (interfaz o clase), no '" + this.displayType(source) + "'"); return; }
    for (const contract of contracts) {
      const sid: number = this.nominalSymbol(contract); const owner = this.binding.symbols[sid];
      for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Fields) {
        const name: string = this.attributeOf(owner.module,edge.node,AttributeKind.Name); const member: number = this.memberSymbol(source,name); if (member < 0) continue; if (later.includes(name)) continue;
        const actual: string = this.instantiateMember(source,this.symbolType(member,module,id)); const wanted: string = this.symbolType(this.binding.files[owner.module].declarations[edge.node],module,id);
        // Un campo opcional (b?: T) que falta no pisa el que ya hubiera: basta con que su valor encaje.
        const loose: boolean = genericBase(actual) == "Optional" && this.spreadOptional(member);
        if (loose && genericBase(wanted) != "Optional" && !this.transferType(actual) && this.compatible(genericArguments(actual)[0],wanted)) continue;
        if (this.transferType(actual)) this.report(module,id,"E4101: el spread copiaría el campo con ownership '" + name + "'\nayuda: muévelo a mano: { campo: move(origen.campo), … }");
        if (!this.compatible(actual,wanted)) this.report(module,id,"E3001: Tipos incompatibles en el campo '" + name + "' del spread: se esperaba '" + this.displayType(wanted) + "' y se encontró '" + this.displayType(actual) + "'" + catalogArg("esperado",this.displayType(wanted)) + catalogArg("encontrado",this.displayType(actual)));
        if (!fields.includes(name)) fields.push(name);
      }
    }
  }
  // T | undefined | undefined es T | undefined: o?.x con x?: T no envuelve dos veces (#520).
  optionalOf(text: string): string { return genericBase(text) == "Optional" ? text : "Optional<" + text + ">"; }
  bytesSignature(module: number, id: number, params: string[], result: string): string { this.result.files[module].signatures[id] = "(" + params.join(",") + ")=>" + result; return result; }
  member(module: number, id: number, input: string, name: string, query: boolean = false): string {
    const boundType: string = this.parameterBound(memoryValue(input));
    const valueType: string = boundType == "" ? memoryValue(input) : boundType;
    const bound: number = query ? -1 : this.reference(module,id); if (bound >= 0) { this.result.files[module].members[id] = bound; return this.symbolType(bound,module,id); }
    if (valueType == "!error") return valueType;
    if (valueType == "!never") return "!error";
    // op: "=" | "<": lo que se le pide se le pide a un string.
    if (literalType(valueType) && literalKind(valueType) != "boolean") return this.member(module,id,literalKind(valueType),name,query);
    if (this.dynamics && dynamicType(valueType)) { const found: string = this.dynamicMember(module,id,valueType,name); if (found != "") return found; }
    const alternatives: string[] = splitTypes(valueType,"|");
    if (alternatives.length > 1) {
      let values: string[] = []; for (const alternative of alternatives) { const found: string = this.member(module,id,alternative,name,query); if (!values.includes(found)) values.push(found); }
      // { ok: true } | { ok: false }: el campo es un boolean.
      if (values.length == 2 && literalKind(values[0]) == "boolean" && literalKind(values[1]) == "boolean") return "boolean";
      return joinTypes(values,"|");
    }
    if (valueType.startsWith("class:")) {
      const receiver: string = valueType.slice(6,valueType.length); const owner: number = this.nominalSymbol(receiver);
      if (owner >= 0 && this.binding.symbols[owner].kind == "UnionDeclaration") {
        const declaration = this.binding.symbols[owner];
        for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Variants && this.attributeOf(declaration.module,edge.node,AttributeKind.Name) == name) {
          const sid: number = this.binding.files[declaration.module].declarations[edge.node]; if (!query) this.result.files[module].members[id] = sid;
          return this.instantiateMember(receiver,this.symbolType(sid,module,id));
        }
        this.report(module,id,"La unión no declara la variante '" + name + "'"); return "!error";
      }
    }
    const unionOwner: number = this.nominalSymbol(valueType);
    if (unionOwner >= 0 && this.binding.symbols[unionOwner].kind == "UnionDeclaration") {
      const declaration = this.binding.symbols[unionOwner]; const refinement: string[] = genericBase(valueType) == "variant" ? genericArguments(valueType) : [];
      const base: string = refinement.length > 0 ? refinement[0] : valueType; let values: string[] = []; let selectedMember: number = -1;
      for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Variants && (refinement.length == 0 || refinement[1] == numberToString(edge.node))) {
        const variant: rc<AstNode> = this.node(declaration.module,edge.node); let found: string = "";
        const discriminator: number = bindingChild(variant,EdgeRole.Discriminator);
        if (name == "kind") found = "string";
        if (discriminator >= 0 && this.attributeOf(declaration.module,discriminator,AttributeKind.Field) == name) found = this.attributeOf(declaration.module,discriminator,AttributeKind.LiteralType);
        let bindings: number = 0;
        for (const field of variant.edges) if (field.role == EdgeRole.Bindings) {
          bindings = bindings + 1;
          if (this.attributeOf(declaration.module,field.node,AttributeKind.Name) == name) { selectedMember = this.binding.files[declaration.module].declarations[field.node]; found = this.instantiateMember(base,this.symbolType(selectedMember,module,id)); }
        }
        if (name == "value" && bindings == 0 && variant.get(AttributeKind.Payload) != "") found = this.instantiateMember(base,this.annotation(declaration.module,edge.node,variant.get(AttributeKind.Payload)));
        if (found == "") { this.report(module,id,"El miembro '" + name + "' requiere narrowing a una variante que lo declare"); return "!error"; }
        if (!values.includes(found)) values.push(found);
      }
      if (refinement.length > 0 && !query) this.result.files[module].members[id] = selectedMember;
      return values.length == 0 ? "!error" : joinTypes(values,"|");
    }
    if (valueType == "!Math") {
      if (["PI","E"].includes(name)) return "number";
      if (["floor","ceil","round","abs","sqrt"].includes(name)) return "(number)=>number";
      // max y min con cualquier número de argumentos y con listas (...xs); con dos, la llamada directa.
      if (name == "min" || name == "max") return this.callArity(module,id) == 2 && !this.spreadArgument(module,id) ? "(number,number)=>number" : "(...number[])=>number";
      if (name == "pow") return "(number,number)=>number";
      if (name == "random") return "()=>number";
    }
    if (valueType == "!JSON") {
      if (name == "parse" || name == "stringify") return "(string)=>string";
      if (name == "parseValue") return "(string)=>JsonValue";
      if (name == "stringifyNumber") return "(number)=>string";
      if (name == "stringifyBool") return "(boolean)=>string";
      if (name == "stringifyValue") return "(JsonValue)=>string";
    }
    if (valueType == "!Date") { if (name == "now") return "()=>number"; if (name == "utc") return "(number,number,number)=>number"; }
    if (valueType == "Console" && ["log","info","debug","trace","warn","error"].includes(name)) return "!consoleLog";
    if (name == "length" && (valueType == "string" || valueType.endsWith("[]") || fixedArraySize(valueType) >= 0)) return "number";
    if (valueType == "string") {
      // Firmas de TypeScript: los argumentos opcionales se resuelven por la
      // aridad de la llamada (el runtime C++ tiene los mismos valores por defecto).
      const count: number = this.callArity(module,id);
      // Con un RegExp de estatic:regexp: las firmas de TypeScript (match da
      // undefined si no hay match, matchAll un array de matches).
      if (["replace","replaceAll","match","matchAll","search","split"].includes(name)) {
        const pattern: string = this.regexpArgument(module,id);
        if (pattern != "") {
          if ((name == "replace" || name == "replaceAll") && this.replacer(module,id) != "") return "(" + pattern + "," + this.replacer(module,id) + ")=>string";
          if (name == "replace" || name == "replaceAll") return "(" + pattern + ",string)=>string";
          if (name == "match") return "(" + pattern + ")=>Optional<string[]>";
          if (name == "matchAll") return "(" + pattern + ")=>string[][]";
          if (name == "search") return "(" + pattern + ")=>number";
          return "(" + pattern + ")=>string[]";
        }
      }
      if (name == "charAt") return count == 0 ? "()=>string" : "(number)=>string";
      if (name == "charCodeAt") return count == 0 ? "()=>number" : "(number)=>number";
      if (name == "at") return "(number)=>Optional<string>";
      if (name == "codePointAt") return "(number)=>Optional<number>";
      if (name == "includes") return "!builtin:string.includes";
      if (["startsWith","endsWith"].includes(name)) return count == 2 ? "(string,number)=>boolean" : "(string)=>boolean";
      if (name == "indexOf" || name == "lastIndexOf") return count == 2 ? "(string,number)=>number" : "(string)=>number";
      if (name == "localeCompare") return "(string)=>number"; if (name == "normalize") return count == 0 ? "()=>string" : "(string)=>string";
      if (["trim","trimStart","trimEnd","trimLeft","trimRight","toUpperCase","toLowerCase","toString"].includes(name)) return "()=>string";
      if (name == "slice") return count == 0 ? "()=>string" : count == 1 ? "(number)=>string" : "(number,number)=>string";
      if (name == "substring" || name == "substr") return count == 1 ? "(number)=>string" : "(number,number)=>string";
      if (name == "split") return count == 2 ? "(string,number)=>string[]" : "(string)=>string[]";
      if (name == "concat") return "(...string[])=>string";
      if (name == "repeat") return "(number)=>string";
      if (name == "padStart" || name == "padEnd") return count == 1 ? "(number)=>string" : "(number,string)=>string";
      if (name == "replace" || name == "replaceAll") return "(string,string)=>string";
    }
    if (valueType == "!String" && (name == "fromCharCode" || name == "fromCodePoint")) return "(...number[])=>string";
    // #221: Symbol.for(clave) / Symbol.keyFor(s); s.description y s.toString().
    if (valueType == "!Symbol" && name == "for") return "(string)=>symbol";
    if (valueType == "!Symbol" && name == "keyFor") return "(symbol)=>Optional<string>";
    // n.toString(16), n.toFixed(2)… Los enteros de 64 bits solo tienen toString(), que no pierde dígitos.
    if (numericType(valueType)) {
      const count: number = this.callArity(module,id); const wide: boolean = ["i64","u64"].includes(valueType);
      if (name == "toString") return count == 0 || wide ? "()=>string" : "(number)=>string";
      if (["toFixed","toPrecision","toExponential"].includes(name) && !wide) return count == 0 ? "()=>string" : "(number)=>string";
    }
    if (valueType == "symbol" && name == "description") return "Optional<string>";
    if (valueType == "symbol" && name == "toString") return "()=>string";
    if (valueType == "bigint" && name == "toString") return "()=>string";
    if (semanticTuple(valueType) && name == "length") return "number";
    // #240: g.next(v?) da un IteratorResult<T>: done y value (T | undefined).
    if (["Generator","AsyncGenerator"].includes(genericBase(valueType)) && name == "next") {
      const parts: string[] = genericArguments(valueType); const result: string = genericBase(valueType) == "Generator" ? "IteratorResult<" + parts[0] + ">" : "Promise<IteratorResult<" + parts[0] + ">>";
      if (this.callArity(module,id) == 0) return "()=>" + result;
      if (parts.length < 2) { if (!query) this.report(module,id,"next(v) necesita un " + genericBase(valueType) + "<T, void, N> que reciba valores"); return "!error"; }
      return "(" + parts[1] + ")=>" + result;
    }
    if (genericBase(valueType) == "IteratorResult") {
      if (name == "done") return "boolean";
      if (name == "value") return "Optional<" + genericArguments(valueType)[0] + ">";
    }
    // #244: w.deref() sube el weak a un rc<T> si el objeto sigue vivo.
    if (genericBase(valueType) == "weak") {
      if (name == "deref") return "()=>" + this.optionalOf(this.graph.modules[module].refObjects ? genericArguments(valueType)[0] : "rc<" + genericArguments(valueType)[0] + ">");
      if (!query) this.report(module,id,"'" + name + "' no existe en weak<T>: un weak no da acceso directo al objeto\nayuda: w.deref() devuelve un rc<T> | undefined");
      return "!error";
    }
    // #241: ArrayBuffer, typed arrays y DataView. Los argumentos opcionales siguen el número de la llamada.
    if (bytesType(valueType)) {
      const count: number = this.callArity(module,id);
      const element: string = typedArrayElement(valueType);
      if (name == "byteLength") return "number";
      if (element != "" && name == "length") return "number";
      if (name == "slice" && valueType != "DataView") return count == 0 ? "()=>" + valueType : count == 1 ? "(number)=>" + valueType : "(number,number)=>" + valueType;
      if (element != "") {
        if (name == "fill") return count <= 1 ? "(number)=>void" : count == 2 ? "(number,number)=>void" : "(number,number,number)=>void";
        if (name == "set") { const source: string = this.firstArgumentKind(module,id) == NodeKind.ArrayLiteralExpression ? "number[]" : "constRef<" + valueType + ">"; return count <= 1 ? "(" + source + ")=>void" : "(" + source + ",number)=>void"; }
        if (name == "indexOf") return "(number)=>number";
        if (name == "includes") return "(number)=>boolean";
        if (name == "join") return count == 0 ? "()=>string" : "(string)=>string";
        if (name == "toString") return "()=>string";
      }
      if (valueType == "DataView" && dataViewAccessor(name) != "") {
        if (name.startsWith("get")) return count <= 1 ? "(number)=>number" : "(number,boolean)=>number";
        return count <= 2 ? "(number,number)=>void" : "(number,number,boolean)=>void";
      }
      if (!query) this.report(module,id,"'" + name + "' no existe en " + valueType + (name == "subarray" ? "\nayuda: una vista se crea con new " + valueType + "(ref(buffer), offset, length)" : ""));
      return "!error";
    }
    if (valueType == "!Array" && ["isArray","from","of"].includes(name)) return "!arrayStatic." + name;
    if (valueType == "!Object" && ["keys","values","entries"].includes(name)) return "!objectStatic." + name;
    if (genericBase(valueType) == "Promise" && ["then","catch","finally"].includes(name) && !query) return "!promise." + name;
    if (valueType == "!Promise" && (["all","race","any","allSettled","resolve"].includes(name) || (name == "reject" && this.graph.modules[module].exceptions))) return "!promiseStatic." + name;
    if (valueType.endsWith("[]")) {
      const element: string = semanticElement(valueType);
      if (["map","filter","reduce","reduceRight","forEach","find","findIndex","findLast","findLastIndex","some","every","flatMap","sort","toSorted","concat"].includes(name)) return "!array." + name;
      // Firmas de TypeScript; los argumentos opcionales se resuelven por aridad.
      const count: number = this.callArity(module,id);
      // Con un solo valor la firma es fija para que el valor conserve su conversión (move).
      if (name == "push" || name == "unshift") return count == 1 && this.firstArgumentKind(module,id) != NodeKind.SpreadElement ? "(" + element + ")=>number" : "(..." + valueType + ")=>number";
      if (name == "pop" || name == "shift") return "()=>Optional<" + element + ">";
      if (name == "at") return "(number)=>Optional<" + element + ">";
      if (name == "includes") return count == 2 ? "(" + element + ",number)=>boolean" : "(" + element + ")=>boolean";
      if (name == "indexOf" || name == "lastIndexOf") return count == 2 ? "(" + element + ",number)=>number" : "(" + element + ")=>number";
      if (name == "join") return count == 0 ? "()=>string" : "(string)=>string";
      if (name == "reverse" || name == "toReversed") return "()=>" + valueType;
      if (name == "fill") return "(" + element + (count > 1 ? ",number" : "") + (count > 2 ? ",number" : "") + ")=>" + valueType;
      if (name == "with") return "(number," + element + ")=>" + valueType;
      if (name == "keys") return "()=>number[]";
      if (name == "values") return "()=>" + valueType;
      if (name == "entries") return "()=>[number," + element + "][]";
      if (name == "setLength") return "(number)=>void";
      if (name == "splice" || name == "toSpliced") {
        // splice(start, deleteCount?, ...items): splice devuelve lo quitado, toSpliced la copia.
        let params: string = "number"; if (count > 1) params = params + ",number"; for (let k: number = 2; k < count; k = k+1) params = params + "," + element;
        return "(" + params + ")=>" + valueType;
      }
      if (name == "flat") {
        // flat(profundidad = 1): la profundidad debe ser un literal para conocer el tipo.
        let depth: number = 1;
        if (count > 0) {
          let argument: number = -1; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args && argument < 0) argument = edge.node;
          const literal: rc<AstNode> = this.node(module,argument);
          const digits: string = literal.get(AttributeKind.Raw) == "" ? literal.get(AttributeKind.Value) : literal.get(AttributeKind.Raw);
          let integer: boolean = digits.length > 0; for (let at: number = 0; at < digits.length; at = at+1) if (digits.charCodeAt(at) < 48 || digits.charCodeAt(at) > 57) integer = false;
          if (literal.kind != NodeKind.LiteralExpression || literal.get(AttributeKind.LiteralType) != "number" || !integer) { this.report(module,argument,"flat requiere una profundidad entera literal"); return "!error"; }
          depth = 0;
          for (let at: number = 0; at < digits.length; at = at+1) depth = depth * 10 + (digits.charCodeAt(at) - 48);
        }
        let result: string = valueType;
        for (let level: number = 0; level < depth && semanticElement(result).endsWith("[]"); level = level+1) result = semanticElement(result);
        return (count > 0 ? "(number)=>" : "()=>") + result;
      }
      if (name == "slice") {
        // Como en JavaScript, slice(start) llega hasta el final: process.argv.slice(2).
        return (this.callArity(module,id) == 1 ? "(number)=>" : "(number,number)=>") + valueType;
      }
    }
    const container: string = genericBase(valueType); const parts: string[] = genericArguments(valueType);
    // #239: WeakMap<K, V> y WeakSet<K>: claves rc<K> (o K directo con --ref-objects), sin recorrido ni size.
    if (container == "WeakMap" || container == "WeakSet") {
      const shared: boolean = this.graph.modules[module].refObjects;
      const key: string = shared ? parts[0] : "rc<" + parts[0] + ">";
      if (name == "has" || name == "delete") return "(" + key + ")=>boolean";
      if (container == "WeakMap" && name == "get") return "(" + key + ")=>" + this.optionalOf(parts[1]);
      if (container == "WeakMap" && name == "set") return "(" + key + "," + parts[1] + ")=>" + (shared ? valueType : "void");
      if (container == "WeakSet" && name == "add") return "(" + key + ")=>" + (shared ? valueType : "void");
      if (!query) this.report(module,id,"'" + name + "' no existe en " + container + (["size","keys","values","entries","forEach","clear"].includes(name) ? ": una colección débil no se puede recorrer" : ""));
      return "!error";
    }
    if (container == "Map" || container == "Set") {
      if (name == "size") return this.kindOf(module,id) == NodeKind.MemberCallExpression ? "()=>number" : "number";
      if (name == "forEach") return "!array.forEach";
      if (name == "has" || name == "delete") return "(" + parts[0] + ")=>boolean";
      if (name == "clear") return "()=>void";
      if (container == "Map" && (name == "get" || (name == "at" && this.attributeOf(module,id,AttributeKind.Form) == "index"))) return "(" + parts[0] + ")=>" + this.optionalOf(parts[1]);
      if (container == "Map" && name == "set") return "(" + parts[0] + "," + parts[1] + ")=>Map<" + parts[0] + "," + parts[1] + ">";
      if (container == "Set" && name == "add") return "(" + parts[0] + ")=>Set<" + parts[0] + ">";
      // keys/values/entries devuelven arrays (en JavaScript son iteradores), o un Generator si se usa su next().
      if (["keys","values","entries"].includes(name) && !query && this.cursor(module,id)) return "()=>Generator<" + (name == "keys" || container == "Set" && name == "values" ? parts[0] : name == "values" ? parts[1] : "[" + parts[0] + "," + (container == "Map" ? parts[1] : parts[0]) + "]") + ">";
      if (name == "keys") return "()=>" + parts[0] + "[]";
      if (name == "values") return "()=>" + (container == "Map" ? parts[1] : parts[0]) + "[]";
      if (name == "entries") return "()=>[" + parts[0] + "," + (container == "Map" ? parts[1] : parts[0]) + "][]";
    }
    if (container == "Optional" || container == "Result") {
      if (container == "Result" && name == "kind") return "string";
      if (container == "Result" && name == "ok") return "boolean";
      // Promise.allSettled como en Node: r.status, r.value y r.reason. r.value con paréntesis es el método.
      if (container == "Result" && this.graph.modules[module].exceptions && this.kindOf(module,id) == NodeKind.MemberExpression) { if (name == "status") return "string"; if (name == "value") return parts[0]; if (name == "reason") return parts[1]; }
      if (container == "Optional" && ["map","andThen"].includes(name)) return "!optional." + name;
      if (container == "Optional" && name == "orElse") return "(" + valueType + ")=>" + valueType;
      // #246: o.take() devuelve el contenido y deja o vacío.
      if (container == "Optional" && name == "take") return "()=>" + valueType;
      if (name == "value") return "()=>" + parts[0];
      if (name == "valueOr") return "(" + parts[0] + ")=>" + parts[0];
      if ((container == "Optional" && ["isPresent","isEmpty"].includes(name)) || (container == "Result" && name == "isOk")) return "()=>boolean";
      if (container == "Result" && name == "error") return "()=>" + parts[1];
    }
    if (valueType == "ChildProcess" && name == "stdin") return "ProcessWritable";
    if (valueType == "ChildProcess" && ["stdout","stderr"].includes(name)) return "ProcessReadable";
    if (valueType == "Request" && this.kindOf(module,id) == NodeKind.MemberExpression && ["method","path","rawQuery","body"].includes(name)) return "string";
    const catalog: string = valueType+"."+name;
    if (nativeBuiltinSignatures(catalog).length > 0) return "!builtin:"+catalog;
    const sid: number = this.memberSymbol(valueType,name);
    if (sid < 0) { this.report(module,id,this.unknownMember(valueType,name,module,id)); return "!error"; }
    if (!query) this.result.files[module].members[id] = sid;
    const s: rc<BindingSymbol> = this.binding.symbols[sid]; const n: rc<AstNode> = this.node(s.module,(s.node) < 0 ? this.graph.modules[s.module].cached.result.ast.root : s.node);
    if (((n.get(AttributeKind.IsStatic) == "true") || s.kind == "EnumMember") != valueType.startsWith("class:")) this.report(module,id,"Receptor estático/de instancia incorrecto para '" + name + "'");
    if (n.get(AttributeKind.Access) == "private" || n.get(AttributeKind.Access) == "protected") {
      const owner: number = this.binding.scopes[s.scope].node; let scope: number = this.binding.files[module].nodeScopes[id]; let allowed: boolean = false;
      while (scope >= 0) { if (this.binding.scopes[scope].module == s.module && this.binding.scopes[scope].node == owner) allowed = true; scope = this.binding.scopes[scope].parent; }
      if (this.hierarchy && !allowed && n.get(AttributeKind.Access) == "protected") {
        const parent: number = this.binding.files[s.module].declarations[owner]; scope = this.binding.files[module].nodeScopes[id];
        while (scope >= 0 && !allowed) { if (this.binding.scopes[scope].kind == "ClassDeclaration") { const inside: number = this.binding.files[module].declarations[this.binding.scopes[scope].node]; if (inside >= 0 && this.derives(this.openClass(inside),parent)) allowed = true; } scope = this.binding.scopes[scope].parent; }
        if (!allowed) { this.report(module,id,"Miembro protegido '" + name + "': solo lo usan su clase y las que la extienden"); allowed = true; }
      }
      if (!allowed) this.report(module,id,"Miembro privado '" + name + "'");
    }
    return this.returnsReceiver(s.module,s.node,this.instantiateMember(valueType,this.symbolType(sid,module,id)),valueType);
  }
  // Un método de la misma clase al que se llama sobre `this` solo muta si
  // ese método muta: un getter encadenado no invalida al receptor.
  // ¿Se usa el resultado de m.keys() como iterador? m.keys().next(), o const it = m.keys() con un it.next().
  cursor(module: number, id: number): boolean {
    if (id < 0 || this.kindOf(module,id) != NodeKind.MemberCallExpression || (this.sharing && this.attributeOf(module,id,AttributeKind.Method) == "entries")) return false; const parent: number = this.binding.files[module].parents[id]; if (parent < 0) return false; const user: rc<AstNode> = this.node(module,parent);
    if (user.kind == NodeKind.MemberCallExpression) return user.get(AttributeKind.Method) == "next" && bindingChild(user,EdgeRole.Object) == id;
    if (user.kind != NodeKind.VariableDeclaration || user.get(AttributeKind.DeclaredType) != "" || user.get(AttributeKind.Pattern) != "" || bindingChild(user,EdgeRole.Initializer) != id) return false;
    if (!this.steppedReady) {
      this.steppedReady = true;
      for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let call: number = 0; call < this.binding.files[m].nodeScopes.length; call = call + 1) if (this.binding.files[m].nodeScopes[call] >= 0 && this.kindOf(m,call) == NodeKind.MemberCallExpression && this.attributeOf(m,call,AttributeKind.Method) == "next") {
        const object: number = this.childOf(m,call,EdgeRole.Object); if (object >= 0 && this.kindOf(m,object) == NodeKind.IdentifierExpression) this.stepped.add(this.reference(m,object));
      }
    }
    return this.stepped.has(this.binding.files[module].declarations[parent]);
  }
  // Con --ref-objects, r[k] donde hace falta un V (r[k].push(x), const n: number = r[k]) es un V, como en
  // TypeScript; si la clave no está, termina con un mensaje, igual que lista[i].
  presentEntry(module: number, id: number, expected: string, value: string): boolean {
    if (!this.sharing || genericBase(value) == "Optional" || splitTypes(value,"|").includes("undefined")) return false;
    const plain: string = memoryValue(expected); if (plain != "" && plain == value) return true;
    const parent: number = this.binding.files[module].parents[id]; if (parent < 0) return false; const user: rc<AstNode> = this.node(module,parent);
    // commands[k](x), y las cuentas y comparaciones con r[k]: en TypeScript r[k] es un V.
    if (user.kind == NodeKind.CallExpression) return user.get(AttributeKind.Optional) != "true" && bindingChild(user,EdgeRole.Expression) == id;
    if (user.kind == NodeKind.BinaryExpression) return ["+","-","*","/","%","**","<",">","<=",">=","&","|","^","<<",">>"].includes(user.get(AttributeKind.Operator));
    if (user.kind == NodeKind.UnaryExpression) return ["-","+","~"].includes(user.get(AttributeKind.Operator));
    return [NodeKind.MemberExpression,NodeKind.MemberCallExpression,NodeKind.IndexExpression].includes(user.kind) && user.get(AttributeKind.Optional) != "true" && bindingChild(user,EdgeRole.Object) == id;
  }
  siblingMethod(s: rc<BindingSymbol>, name: string): number {
    if (name == "") return -1;
    if (s.scope < 0) return -1;
    for (const at of this.binding.scopes[s.scope].symbols) {
      const candidate: rc<BindingSymbol> = this.binding.symbols[at];
      if (candidate.kind == "ClassMethod" && candidate.module == s.module && candidate.name == name) return at;
    }
    return -1;
  }
  methodMutates(sid: number): boolean {
    const s: rc<BindingSymbol> = this.binding.symbols[sid]; if ((s.module) < 0 || s.kind != "ClassMethod") return false;
    const key: string = numberToString(s.module) + ":" + numberToString(s.node);
    const cached: Optional<number> = this.mutationCache.get(key);
    if (cached.isPresent()) {
      const state: number = cached.value();
      if (state == 2) return false;
      return state == 1;
    }
    this.mutationCache.set(key,2);
    const result: boolean = this.methodMutatesBody(s);
    this.mutationCache.set(key,result ? 1 : 0);
    return result;
  }
  methodMutatesBody(s: rc<BindingSymbol>): boolean {
    let work: number[] = []; for (const declaration of s.declarations) work.push(declaration);
    while (work.length > 0) {
      const nodeId: number = work[work.length-1]; const n: rc<AstNode> = this.node(s.module,nodeId); work.pop();
      let target: number = -1;
      if (n.kind == NodeKind.AssignmentExpression || n.kind == NodeKind.CompoundAssignmentExpression || n.kind == NodeKind.UpdateExpression) target = bindingChild(n,EdgeRole.Target);
      else if (n.kind == NodeKind.MemberCallExpression) {
        const object: number = bindingChild(n,EdgeRole.Object);
        const receiver: rc<AstNode> = this.node(s.module,object);
        const name: string = n.get(AttributeKind.Method);
        if (receiver.kind == NodeKind.IdentifierExpression && receiver.get(AttributeKind.Name) == "this") {
          const sibling: number = this.siblingMethod(s,name);
          if (sibling >= 0 && this.methodMutates(sibling)) return true;
        } else if (receiver.kind == NodeKind.MemberExpression) {
          // Un builtin que muta un campo de `this` cambia su estado observable.
          const base: number = bindingChild(receiver,EdgeRole.Object);
          const baseNode: rc<AstNode> = this.node(s.module,base);
          if (baseNode.kind == NodeKind.IdentifierExpression && baseNode.get(AttributeKind.Name) == "this" && ["push","pop","sort","shift","unshift","reverse","fill","splice","setLength","set","add","delete","clear"].includes(name)) return true;
        }
        for (const edge of n.edges) work.push(edge.node);
        continue;
      }
      else if (n.kind == NodeKind.CallExpression) { const helper: number = this.reference(s.module,nodeId); if (helper >= 0 && this.binding.symbols[helper].name == "move" && (this.binding.symbols[helper].module) < 0) target = bindingChild(n,EdgeRole.Args); }
      while (target >= 0) {
        const receiver: rc<AstNode> = this.node(s.module,target);
        if (receiver.kind == NodeKind.IdentifierExpression && receiver.get(AttributeKind.Name) == "this") return true;
        if (receiver.kind != NodeKind.MemberExpression && receiver.kind != NodeKind.IndexExpression) break;
        target = bindingChild(receiver,EdgeRole.Object);
      }
      for (const edge of n.edges) work.push(edge.node);
    } return false;
  }
  writable(module: number, id: number): void { this.writableTarget(module,id,false); }
  mutableArgument(module: number, id: number, actual: string): void {
    if (borrowedType(actual)) return;
    // #243: el objeto de un rc<T> es mutable aunque la variable sea const (como shared_ptr).
    if (memoryMode(actual) == "rc") return;
    if (![NodeKind.IdentifierExpression,NodeKind.MemberExpression,NodeKind.IndexExpression].includes(this.kindOf(module,id))) { this.report(module,id,"E4208: un préstamo mutable necesita un lvalue"); return; }
    const before: number = this.result.diagnostics.length; this.writableTarget(module,id,false);
    if (this.result.diagnostics.length > before) this.report(module,id,"E4208: el argumento no admite un préstamo mutable");
  }
  compositionFields(sid: number): number[] {
    let fields: number[] = []; const owner = this.binding.symbols[sid];
    for (const edge of this.node(owner.module,owner.node).edges) if (edge.role == EdgeRole.Fields && this.attributeOf(owner.module,edge.node,AttributeKind.IsStatic) != "true") fields.push(this.binding.files[owner.module].declarations[edge.node]);
    return fields;
  }
  // Una clase hija sin constructor en toda la cadena: new B() sin argumentos, con valor en cada campo.
  plainChild(module: number, id: number, valueType: string, sid: number): void {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) { this.report(module,edge.node,"E4506: '" + this.displayType(valueType) + "' no tiene constructor: new va sin argumentos"); return; }
    for (const field of this.compositionFields(sid)) {
      const name: string = this.binding.symbols[field].name; const found: number = this.memberSymbol(valueType,name); if (found < 0) continue; const s = this.binding.symbols[found]; if (this.childOf(s.module,s.node,EdgeRole.DefaultValue) >= 0 || genericBase(this.symbolType(found,module,id)) == "Optional") continue;
      this.report(module,id,"E4506: el campo '" + name + "' de '" + this.displayType(valueType) + "' no tiene valor\nayuda: dale uno en su declaración o en un constructor"); return;
    }
    this.result.files[module].signatures[id] = "()=>" + valueType;
  }
  compositionConstructor(module: number, id: number, valueType: string, sid: number): void {
    if (this.parentClass(valueType) != "") { this.plainChild(module,id,valueType,sid); return; }
    const fields: number[] = this.compositionFields(sid); let defaults: boolean = false; let parameters: string[] = [];
    for (const field of fields) { const s = this.binding.symbols[field]; if (this.childOf(s.module,s.node,EdgeRole.DefaultValue) >= 0) defaults = true; parameters.push(this.instantiateMember(valueType,this.symbolType(field,module,id))); }
    this.result.files[module].constructionFields[id] = fields;
    let seen: number[] = []; let count: number = 0; let named: boolean = false;
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) {
      const argument: rc<AstNode> = this.node(module,edge.node); let position: number = count;
      if (argument.kind == NodeKind.NamedArgumentExpression) {
        named = true; position = -1;
        for (let at: number = 0; at < fields.length; at = at+1) if (this.binding.symbols[fields[at]].name == argument.get(AttributeKind.Name)) position = at;
      } else if (named) this.report(module,edge.node,"Un argumento posicional no puede seguir a uno nombrado");
      if (argument.kind == NodeKind.SpreadElement) this.report(module,edge.node,"El constructor de composición requiere argumentos de campo individuales");
      if (position < 0 || position >= fields.length) this.report(module,edge.node,"Campo de constructor desconocido o argumento sobrante");
      else { if (seen.includes(position)) this.report(module,edge.node,"Argumento de constructor duplicado"); seen.push(position); this.result.files[module].argumentParameters[edge.node] = position; }
      const expected: string = position >= 0 && position < parameters.length ? parameters[position] : "";
      const actual: string = this.expression(module,edge.node,expected); if (expected != "") this.requireType(module,this.argumentValue(module,edge.node),actual,expected);
      count = count+1;
    }
    if ((defaults && count != 0) || (!defaults && seen.length != fields.length)) this.report(module,id,defaults ? "El constructor con inicializadores de campo no admite argumentos" : "Aridad incorrecta del constructor de composición");
    if (defaults) for (let at: number = 0; at < fields.length; at = at+1) {
      const field = this.binding.symbols[fields[at]];
      if (this.transferType(parameters[at]) && this.childOf(field.module,field.node,EdgeRole.DefaultValue) < 0) this.report(module,id,"E4100: un campo con ownership necesita inicialización en el constructor");
    }
    this.result.files[module].signatures[id] = "(" + (defaults ? "" : parameters.join(",")) + ")=>" + valueType;
  }
  constructorInitialization(module: number, id: number, sid: number): boolean {
    const n: rc<AstNode> = this.node(module,id); if (n.kind != NodeKind.MemberExpression) return false;
    const object: number = bindingChild(n,EdgeRole.Object); if (this.kindOf(module,object) != NodeKind.IdentifierExpression || this.attributeOf(module,object,AttributeKind.Name) != "this") return false;
    let scope: number = this.binding.files[module].nodeScopes[id];
    while (scope >= 0) {
      const current = this.binding.scopes[scope];
      if (current.kind == "function" || current.kind == "arrow") return this.kindOf(current.module,current.node) == NodeKind.ClassMethod && this.attributeOf(current.module,current.node,AttributeKind.Name) == "constructor" && current.parent == this.binding.symbols[sid].scope;
      scope = current.parent;
    } return false;
  }
  writableTarget(module: number, id: number, through: boolean): void {
    const n: rc<AstNode> = this.node(module,id);
    // Un valor temporal (new Set().add(1), m.set(a, 1).set(b, 2)) se puede modificar.
    if (through && [NodeKind.NewExpression,NodeKind.CallExpression,NodeKind.MemberCallExpression].includes(n.kind)) return;
    let sid: number = this.reference(module,id);
    if (n.get(AttributeKind.Optional) == "true") this.report(module,id,"El acceso opcional no es un destino asignable");
    if (readonlyType(this.result.files[module].types[id])) this.report(module,id,"E4300: destino readonly: no se puede modificar un readonly T[], ReadonlyMap o ReadonlySet\nayuda: haz una copia si necesitas cambiarlo");
    if (n.kind == NodeKind.MemberExpression) {
      sid = this.result.files[module].members[id];
      const object: number = bindingChild(n,EdgeRole.Object);
      const receiver: string = memoryValue(this.result.files[module].types[object]);
      if (this.hierarchy && sid >= 0 && receiver.startsWith("class:") && this.binding.symbols[sid].kind == "ClassField" && this.binding.symbols[sid].scope >= 0) {
        const holder: number = this.binding.files[this.binding.symbols[sid].module].declarations[this.binding.scopes[this.binding.symbols[sid].scope].node];
        if (holder >= 0 && holder != this.nominalSymbol(receiver.slice(6,receiver.length))) this.report(module,id,"E4506: '" + n.get(AttributeKind.Member) + "' es static en '" + this.displayType(this.nominal(holder)) + "': cambiarlo desde una hija crearía otro en JavaScript\nayuda: escribe " + this.displayType(this.nominal(holder)) + "." + n.get(AttributeKind.Member));
      }
      if (genericBase(receiver) == "Result" && ["kind","ok"].includes(n.get(AttributeKind.Member))) this.report(module,id,"El discriminador de Result es inmutable");
      const owner: number = this.nominalSymbol(receiver);
      if (owner >= 0 && this.binding.symbols[owner].kind == "UnionDeclaration") {
        const declaration = this.binding.symbols[owner];
        if (n.get(AttributeKind.Member) == "kind") this.report(module,id,"El discriminador de una unión es inmutable");
        for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Variants) {
          const discriminator: number = this.childOf(declaration.module,edge.node,EdgeRole.Discriminator);
          if (discriminator >= 0 && this.attributeOf(declaration.module,discriminator,AttributeKind.Field) == n.get(AttributeKind.Member)) this.report(module,id,"El discriminador de una unión es inmutable");
        }
      }
      if (receiver == "Request" && ["method","path","rawQuery","body"].includes(n.get(AttributeKind.Member))) this.report(module,id,"E4300: campo readonly de Request");
      if ((n.get(AttributeKind.Member) == "size" && ["Map","Set"].includes(genericBase(receiver))) || (n.get(AttributeKind.Member) == "length" && (receiver == "string" || receiver.endsWith("[]") || fixedArraySize(receiver) >= 0))) this.report(module,id,"Propiedad de colección readonly");
      if (!this.result.files[module].types[object].startsWith("class:")) this.writableTarget(module,object,true);
    }
    if (n.kind == NodeKind.IndexExpression) {
      const object: number = bindingChild(n,EdgeRole.Object);
      if (this.result.files[module].types[object] == "string") this.report(module,id,"No se puede modificar un string por índice");
      this.writableTarget(module,object,true); return;
    }
    if (sid >= 0) {
      const s: rc<BindingSymbol> = this.binding.symbols[sid];
      if ((s.module) < 0) { this.report(module,id,"E3005: No se puede modificar un builtin"); return; }
      if (s.kind == "receiver" || memoryMode(this.result.files[module].types[id]) == "ref") return;
      const variable: boolean = ["VariableDeclaration","ArrayBinding","ObjectBinding","UsingDeclaration"].includes(s.kind);
      const declaration: rc<AstNode> = this.node(s.module,s.kind == "ArrayBinding" || s.kind == "ObjectBinding" ? this.binding.files[s.module].parents[s.node] : s.node);
      const initialization: boolean = !through && this.constructorInitialization(module,id,sid);
      // #212: como en TypeScript, const y readonly solo impiden reasignar; el
      // contenido (campos, push, set...) se modifica a través de ellos (through).
      // La inmutabilidad en profundidad se pide con el tipo: readonly<T>, constRef<T>.
      if ((variable && declaration.get(AttributeKind.Mutable) != "true" && !through) || (declaration.get(AttributeKind.Readonly) == "true" && !initialization && !through) || (!variable && s.kind != "ClassField" && s.kind != "InterfaceField" && s.kind != "Parameter")) {
        if (variable && declaration.get(AttributeKind.Mutable) != "true") {
          const declFile: string = this.graph.modules[s.module].file;
          const off: number = declaration.start.offset;
          const rel: string = relatedArg(declFile, off, declaration.end.endOffset, "'" + s.name + "' se declaró como 'const' aquí");
          let fix: string = "";
          if (declaration.start.lexeme == "const" && declaration.start.endOffset > off) {
            fix = suggestionArg(declFile, off, declaration.start.endOffset, "let", "cambia 'const' por 'let' en la declaración de '" + s.name + "'");
          }
          this.report(module,id,"E3003: No se puede modificar '" + s.name + "': es inmutable porque se declaró con 'const'\nayuda: declárala con 'let' si tiene que cambiar" + catalogArg("nombre", s.name) + rel + fix);
        } else {
          this.report(module,id,"E3003: No se puede modificar '" + s.name + "': es inmutable (readonly)" + catalogArg("nombre", s.name) + catalogVariant("readonly"));
        }
      }
      for (const r of this.nodeReferences(module,id)) if (this.binding.references[r].symbol >= 0 && this.binding.symbols[this.binding.references[r].symbol].kind == "import") this.report(module,id,"E3006: No se puede reasignar un import\nayuda: copia el valor a una variable local con 'let' si necesitas cambiarlo");
    }
  }
  // #171: a un string solo se le añaden valores primitivos o enums; el resto (Optional, arrays,
  // colecciones, clases) no tiene conversión.
  appendable(module: number, otherId: number, other: string): void {
    const otherSymbol: number = this.nominalSymbol(other);
    if (other != "!error" && (!primitiveType(other) || other == "void" || other == "symbol") && !(otherSymbol >= 0 && this.binding.symbols[otherSymbol].kind == "EnumDeclaration"))
      this.report(module,otherId,"E3001: No se puede concatenar un valor de tipo '" + this.displayType(other) + "' con un string" + (genericBase(other) == "Optional" ? "\nayuda: el valor puede no existir: usa 'valor ?? \"por defecto\"' o comprueba antes que existe" + catalogVariant("concatenacion-opcional") : "\nayuda: conviértelo antes a string (por ejemplo, con un método que devuelva su texto)" + catalogVariant("concatenacion")) + catalogArg("tipo", this.displayType(other)));
  }
  iterableArray(source: string): string {
    const base: string = genericBase(source); const inputs: string[] = genericArguments(source); let element: string = "";
    if (source == "string") element = "string"; else if (base == "Generator" || base == "Set") element = inputs[0]; else if (base == "Map") element = "[" + inputs[0] + "," + inputs[1] + "]";
    return element == "" || this.transferType(element) ? "" : semanticArray(element);
  }
  // ¿Tiene String(x) o Number(x) un resultado claro para un valor de este tipo?
  convertible(text: string, numeric: boolean): boolean {
    const plain: string = memoryValue(text); if (genericBase(plain) == "Optional") return this.convertible(genericArguments(plain)[0],numeric);
    const parts: string[] = splitTypes(plain,"|"); if (parts.length > 1) { for (const part of parts) if (!this.convertible(part,numeric)) return false; return true; }
    if (looseType(plain) || dynamicType(plain)) return true;
    if (literalType(plain) || plain == "string" || plain == "boolean" || plain == "bigint" || numericType(plain)) return true;
    if (plain == "symbol") return !numeric;
    const owner: number = this.nominalSymbol(plain); return owner >= 0 && this.binding.symbols[owner].kind == "EnumDeclaration";
  }
  containerCall(module: number, id: number, helper: string, expected: string): string {
    const n: rc<AstNode> = this.node(module,id); let args: number[] = []; let explicitTypes: string[] = [];
    for (const e of n.edges) if (e.role == EdgeRole.Args) args.push(e.node);
    for (const a of n.attributes) if (a.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,a.value));
    const optional: boolean = helper.startsWith("optional"); const container: string = optional ? "Optional" : "Result";
    const context: string[] = genericBase(expected) == container ? genericArguments(expected) : [];
    let element: string = explicitTypes.length > 0 ? explicitTypes[0] : context.length > 0 ? context[0] : "";
    let errorType: string = explicitTypes.length > 1 ? explicitTypes[1] : context.length > 1 ? context[1] : "string";
    if (explicitTypes.length > (optional ? 1 : 2)) this.report(module,id,"Demasiados argumentos de tipo para helper de contenedor");
    const none: boolean = helper == "optionalNone"; const some: boolean = ["optionalSome","resultOk","ok"].includes(helper); const failure: boolean = ["resultErr","err"].includes(helper);
    const fallback: boolean = ["optionalValueOr","resultValueOr","optionalOrElse"].includes(helper);
    const count: number = none ? 0 : fallback ? 2 : 1;
    if (args.length != count) { this.report(module,id,"Aridad incorrecta para helper de contenedor"); return "!error"; }
    let parameters: string[] = []; let result: string = "!error";
    if (some) {
      const actual: string = this.expression(module,args[0],element); if (element == "") element = actual;
      this.requireType(module,args[0],actual,element); parameters.push(element);
    } else if (failure) {
      this.requireType(module,args[0],this.expression(module,args[0],errorType),errorType); parameters.push(errorType);
      if (element == "") element = "void";
    } else if (!none) {
      const actual: string = this.expression(module,args[0],element == "" ? "" : container + "<" + element + (optional ? "" : "," + errorType) + ">");
      const parts: string[] = genericArguments(actual);
      if (genericBase(actual) != container || parts.length == 0) { this.report(module,args[0],"El helper requiere " + container); return "!error"; }
      if (element != "") this.requireType(module,args[0],parts[0],element); else element = parts[0];
      if (!optional) errorType = parts[1]; parameters.push(actual);
      if (fallback) {
        const target: string = helper == "optionalOrElse" ? actual : element;
        this.requireType(module,args[1],this.expression(module,args[1],target),target); parameters.push(target);
      }
    }
    if (element == "") { this.report(module,id,"No se puede inferir el tipo del contenedor"); return "!error"; }
    if (optional && element == "void") this.report(module,id,"Optional no puede contener void");
    const wrapped: string = container + "<" + element + (optional ? "" : "," + errorType) + ">";
    if (none || some || failure || helper == "optionalOrElse") result = wrapped;
    else if (fallback) result = element; else result = "boolean";
    this.result.files[module].signatures[id] = "(" + parameters.join(",") + ")=>" + result; return result;
  }
  arrayCall(module: number, id: number, method: string, receiver: string, expected: string): string {
    const n: rc<AstNode> = this.node(module,id); const array: string = memoryValue(receiver);
    if (["Map","Set"].includes(genericBase(array)) && method == "forEach") {
      const parts: string[] = genericArguments(array); const parameters: string[] = genericBase(array) == "Map" ? [parts[1],parts[0]] : [parts[0]];
      let count: number = 0; let callbackType: string = "";
      for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
        callbackType = this.expression(module,edge.node,"(" + parameters.join(",") + ")=>void");
        // Como en TypeScript, el callback puede declarar menos parámetros (forEach(v => ...)).
        const declared: number = functionParams(callbackType).length; let accepted: string[] = [];
        for (let at: number = 0; at < declared && at < parameters.length; at = at+1) accepted.push(parameters[at]);
        this.requireType(module,edge.node,callbackType,"(" + accepted.join(",") + ")=>void"); count = count + 1;
      }
      if (count != 1) this.report(module,id,"forEach requiere un callback");
      this.result.files[module].signatures[id] = "(" + callbackType + ")=>void"; return "void";
    }
    if (!array.endsWith("[]")) { this.report(module,id,"El método de array requiere un receptor"); return "!error"; }
    const element: string = semanticElement(array); let args: number[] = []; let explicitTypes: string[] = [];
    if (method == "filter" && this.keptFilter(module,id,element)) return this.expressionInner(module,id,expected);
    for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,attr.value));
    if (explicitTypes.length > 1 || (explicitTypes.length > 0 && !["map","flatMap","reduce","reduceRight"].includes(method))) this.report(module,id,"Argumentos de tipo no admitidos para este método de array");
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (method == "concat") {
      let parameters: string[] = [];
      for (const arg of args) { const actual: string = this.expression(module,arg,array); this.requireType(module,arg,actual,array); parameters.push(array); }
      this.result.files[module].signatures[id] = "(" + parameters.join(",") + ")=>" + array; return array;
    }
    // reduce(callback, inicial?) y reduceRight como en TypeScript.
    const reduce: boolean = method == "reduce" || method == "reduceRight"; const sort: boolean = method == "sort" || method == "toSorted";
    if (sort && args.length == 0) { if (!numericType(element) && element != "string") this.report(module,id,method + " sin comparador requiere números o strings"); this.result.files[module].signatures[id] = "()=>" + array; return array; }
    if (reduce ? (args.length < 1 || args.length > 2) : args.length != 1) {
      for (const arg of args) this.expression(module,arg,""); this.report(module,id,"Aridad incorrecta del método de array"); return "!error";
    }
    const initial: boolean = reduce && args.length == 2;
    let accumulator: string = ""; if (reduce) {
      if (initial) {
        accumulator = this.expression(module,args[1],explicitTypes.length == 0 ? "" : explicitTypes[0]);
        if (explicitTypes.length > 0) { this.requireType(module,args[1],accumulator,explicitTypes[0]); accumulator = explicitTypes[0]; }
      } else {
        // Sin valor inicial el acumulador es el primer elemento.
        accumulator = element;
        if (explicitTypes.length > 0) this.report(module,id,method + " sin valor inicial no admite argumento de tipo");
        if (this.transferType(element)) this.report(module,id,"E4101: " + method + " sin valor inicial copiaría un elemento con ownership");
      }
    }
    const callback: number = args[0];
    // El retorno que se espera del callback: el argumento de tipo, el acumulador o el
    // elemento del array que pide el contexto (const b: Item[] = a.map(...)) (estatic_ts#506).
    let wanted: string = reduce ? accumulator : method == "forEach" ? "void" : "";
    if (method == "map" || method == "flatMap") {
      let target: string = memoryValue(expected); if (genericBase(target) == "Optional") target = genericArguments(target)[0];
      if (explicitTypes.length > 0) wanted = method == "map" ? explicitTypes[0] : semanticArray(explicitTypes[0]);
      else if (target.endsWith("[]") && functionClose(target) < 0) wanted = method == "map" ? semanticElement(target) : target;
    }
    let given: string[] = reduce ? [accumulator,element] : sort ? [element,element] : [element]; if (!sort) given.push("number");
    // Un elemento con dueño se presta: (x) => … lo recibe como constRef<T>.
    for (let at: number = 0; at < given.length; at = at+1) if (this.transferType(given[at]) && !(reduce && at == 0)) given[at] = "constRef<" + given[at] + ">";
    if (given[0] == "[]") given[0] = "";
    const signature: string = this.expression(module,callback,wanted == "" && !this.untypedArrow(module,callback) ? "" : "(" + given.join(",") + ")=>" + (wanted == "" ? "!any" : wanted));
    if (functionClose(signature) < 0) { this.report(module,callback,"El método de array requiere un callback"); return "!error"; }
    const returns: string = functionReturn(signature); let parameters: string[] = [element];
    if (reduce) { parameters = [accumulator,element]; }
    if (sort) parameters = [element,element];
    let expectedReturn: string = returns; if (reduce) expectedReturn = accumulator;
    if (explicitTypes.length > 0 && (method == "map" || method == "flatMap")) expectedReturn = (method == "map" ? explicitTypes[0] : semanticArray(explicitTypes[0]));
    if (["filter","find","findIndex","findLast","findLastIndex","some","every"].includes(method)) expectedReturn = "boolean";
    if (method == "forEach") expectedReturn = "void";
    if (sort) expectedReturn = "number";
    const inputs: string[] = functionParams(signature);
    // Como en TypeScript, el callback puede recibir también el índice.
    if (!sort && inputs.length == parameters.length + 1) parameters.push("number");
    if (inputs.length > parameters.length) this.report(module,callback,"Aridad incorrecta del callback de array");
    for (let at: number = 0; at < inputs.length && at < parameters.length; at = at+1) {
      if (!this.compatible(parameters[at],inputs[at])) this.report(module,callback,"Parámetro de callback incompatible con el elemento de array");
      if (memoryMode(inputs[at]) == "ref" && !(reduce && at == 0)) this.report(module,callback,"E4300: el callback observa elementos readonly");
      if (this.transferType(parameters[at]) && !borrowedType(inputs[at]) && !(reduce && at == 0)) this.report(module,callback,"E4101: el callback debe prestar el elemento con ownership");
    }
    if (!this.compatible(returns,expectedReturn)) this.report(module,callback,"Retorno del callback incompatible con el método de array");
    let adaptedInputs: string[] = [];
    for (let at: number = 0; at < parameters.length; at = at+1) adaptedInputs.push(at < inputs.length && borrowedType(inputs[at]) ? inputs[at] : parameters[at]);
    const adapted: string = "(" + adaptedInputs.join(",") + ")=>" + expectedReturn;
    if (signature != adapted) this.result.files[module].conversions[callback] = adapted;
    if (["filter","find","findLast","sort","toSorted"].includes(method) && this.transferType(array)) {
      const object: number = bindingChild(n,EdgeRole.Object); const call: rc<AstNode> = this.node(module,object); const target: number = this.reference(module,object);
      if (call.kind != NodeKind.CallExpression || target < 0 || this.binding.symbols[target].name != "move" || this.binding.symbols[target].module >= 0) this.report(module,id,"E4101: una operación que copia owners requiere consumir el array con move");
    }
    let result: string = array;
    if (method == "map") { if (returns == "void") this.report(module,callback,"map no admite un resultado void"); result = semanticArray(expectedReturn); }
    if (method == "flatMap") { if (!returns.endsWith("[]") || functionClose(returns) >= 0) this.report(module,callback,"flatMap requiere un callback que devuelva un array"); result = expectedReturn; }
    if (method == "find" || method == "findLast") result = "Optional<" + element + ">";
    if (method == "findIndex" || method == "findLastIndex") result = "number";
    if (method == "some" || method == "every") result = "boolean";
    if (method == "forEach") result = "void";
    if (reduce) result = accumulator;
    this.result.files[module].signatures[id] = "(" + adapted + (initial ? "," + accumulator : "") + ")=>" + result;
    return result;
  }
  optionalCall(module: number, id: number, method: string, receiver: string, expected: string): string {
    const n: rc<AstNode> = this.node(module,id); const element: string = genericArguments(memoryValue(receiver))[0];
    let args: number[] = []; let explicitTypes: string[] = [];
    let position: number = 0;
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) { if (n.kind == NodeKind.MemberCallExpression || position > 0) args.push(edge.node); position = position+1; }
    this.result.files[module].receivers[id] = receiver;
    for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,attr.value));
    if (explicitTypes.length > 1) this.report(module,id,"El método de Optional admite un argumento de tipo");
    if (args.length != 1) { for (const arg of args) this.expression(module,arg,""); this.report(module,id,"El método de Optional requiere un callback"); return "!error"; }
    const callback: number = args[0]; const signature: string = this.expression(module,callback,this.untypedArrow(module,callback) ? "(" + (this.transferType(element) ? "constRef<" + element + ">" : element) + ")=>!any" : "");
    if (functionClose(signature) < 0) { this.report(module,callback,"El método de Optional requiere un callback"); return "!error"; }
    const inputs: string[] = functionParams(signature); const returns: string = functionReturn(signature);
    if (inputs.length != 1) this.report(module,callback,"Aridad incorrecta del callback de Optional");
    if (inputs.length == 1) {
      if (!this.compatible(element,inputs[0])) this.report(module,callback,"Parámetro de callback incompatible con el payload de Optional");
      if (memoryMode(inputs[0]) == "ref") this.report(module,callback,"E4300: el callback observa un payload readonly");
      if (this.transferType(element) && !borrowedType(inputs[0])) this.report(module,callback,"E4101: el callback debe prestar el payload con ownership");
    }
    let output: string = method == "map" ? returns : (genericBase(returns) == "Optional" ? genericArguments(returns)[0] : "!error");
    if (method == "andThen" && genericBase(returns) != "Optional") this.report(module,callback,"andThen requiere un callback que devuelva Optional");
    if (explicitTypes.length > 0) output = explicitTypes[0];
    else if (genericBase(expected) == "Optional") output = genericArguments(expected)[0];
    if (output == "void") this.report(module,callback,"El callback de Optional no admite un resultado void");
    const expectedReturn: string = method == "map" ? output : "Optional<" + output + ">";
    if (!this.compatible(returns,expectedReturn)) this.report(module,callback,"Retorno del callback incompatible con el método de Optional");
    const adapted: string = "(" + inputs.join(",") + ")=>" + expectedReturn;
    if (signature != adapted) this.result.files[module].conversions[callback] = adapted;
    const result: string = "Optional<" + output + ">";
    this.result.files[module].argumentParameters[callback] = (n.kind == NodeKind.MemberCallExpression ? 0 : 1);
    if (n.kind == NodeKind.CallExpression) this.result.files[module].argumentParameters[bindingChild(n,EdgeRole.Args)] = 0;
    this.result.files[module].signatures[id] = "(" + (n.kind == NodeKind.CallExpression ? receiver+"," : "") + adapted + ")=>" + result; return result;
  }
  matchCall(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id); let args: number[] = [];
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    if (args.length != 2 && args.length != 3) { this.report(module,id,"match requiere un subject, discriminador opcional y array de casos"); return "!error"; }
    const subject: string = this.expression(module,args[0],""); let patternType: string = subject;
    if (args.length == 3) {
      const discriminator: rc<AstNode> = this.node(module,args[1]);
      if (discriminator.kind != NodeKind.LiteralExpression || discriminator.get(AttributeKind.LiteralType) != "string") { this.report(module,args[1],"El discriminador de match debe ser un string literal"); return "!error"; }
      this.expression(module,args[1],"string"); patternType = this.member(module,args[1],subject,discriminator.get(AttributeKind.Value));
    }
    const list: number = args[args.length-1]; const cases: rc<AstNode> = this.node(module,list);
    if (cases.kind != NodeKind.ArrayLiteralExpression) { this.report(module,list,"match requiere un array literal de casos"); return "!error"; }
    let results: string[] = []; let patterns: string[] = []; let fallback: boolean = false; let count: number = 0; let consumes: boolean = false; let mode: string = "constRef";
    for (const edge of cases.edges) if (edge.role == EdgeRole.Elements) {
      const item: rc<AstNode> = this.node(module,edge.node); const sid: number = this.reference(module,edge.node); let helper: string = "";
      if (sid >= 0 && (this.binding.symbols[sid].module) < 0) helper = this.binding.symbols[sid].name;
      if (item.kind != NodeKind.CallExpression || !["when","whenType","otherwise"].includes(helper)) { this.report(module,edge.node,"Un caso de match requiere when, whenType u otherwise"); continue; }
      let values: number[] = []; for (const value of item.edges) if (value.role == EdgeRole.Args) values.push(value.node);
      if (values.length != (helper == "when" ? 2 : 1)) { this.report(module,edge.node,"Aridad incorrecta del caso de match"); continue; }
      if (fallback) this.report(module,edge.node,"otherwise debe ser el último caso de match");
      let input: string = subject; let key: string = "";
      if (helper == "when") {
        this.requireType(module,values[0],this.expression(module,values[0],patternType),patternType); key = this.caseKey(module,values[0],[]);
        if (args.length == 3 && key != "" && !this.unionType(subject)) input = this.discriminated(subject,this.attributeOf(module,args[1],AttributeKind.Value),[key],true);
      } else if (helper == "whenType") {
        let types: string[] = []; for (const attr of item.attributes) if (attr.name == AttributeKind.TypeArgument) types.push(this.annotation(module,edge.node,attr.value));
        if (types.length != 1) { this.report(module,edge.node,"whenType requiere exactamente un argumento de tipo"); continue; }
        input = types[0]; key = "type:" + input;
        if (!splitTypes(subject,"|").includes(input)) this.report(module,edge.node,"whenType requiere una alternativa del subject");
      } else {
        fallback = true; if (args.length == 3 && !this.unionType(subject)) input = this.discriminated(subject,this.attributeOf(module,args[1],AttributeKind.Value),patterns,false);
        if (input == "!never") input = subject;
      }
      if (key != "") { if (patterns.includes(key)) this.report(module,edge.node,"Caso de match duplicado"); patterns.push(key); }
      this.result.files[module].caseValues[edge.node] = key;
      const callback: number = values[values.length-1]; const signature: string = this.expression(module,callback,""); const parameters: string[] = functionParams(signature);
      if (functionClose(signature) < 0 || parameters.length > 1) { this.report(module,callback,"El callback de match requiere cero o un parámetro"); continue; }
      if (parameters.length == 1) {
        this.requireType(module,callback,input,parameters[0]);
        if (memoryMode(parameters[0]) == "ref") mode = "ref";
        if (this.transferType(parameters[0])) consumes = true;
        if (borrowedType(subject) && this.transferType(memoryInner(subject)) && this.transferType(parameters[0])) this.report(module,callback,"E4101: un callback no puede copiar ownership desde un subject prestado");
      }
      const result: string = functionReturn(signature); if (!results.includes(result)) results.push(result);
      this.result.files[module].types[edge.node] = "!matchCase"; this.result.files[module].signatures[edge.node] = "(" + signature + ")=>!matchCase"; count = count + 1;
    }
    if (count == 0) this.report(module,list,"match requiere al menos un caso");
    let domain: string[] = [];
    if (patternType == "boolean") domain = ["boolean:true","boolean:false"];
    if (args.length == 2 && splitTypes(subject,"|").length > 1) for (const part of splitTypes(subject,"|")) domain.push("type:"+part);
    if (args.length == 3) {
      const field: string = this.attributeOf(module,args[1],AttributeKind.Value);
      if (genericBase(subject) == "Result") { if (field == "kind") domain = ["string:Ok","string:Err"]; if (field == "ok") domain = ["boolean:true","boolean:false"]; }
      const owner: number = this.nominalSymbol(subject);
      if (owner >= 0 && this.binding.symbols[owner].kind == "UnionDeclaration") {
        const declaration = this.binding.symbols[owner];
        for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Variants) {
          const variant: rc<AstNode> = this.node(declaration.module,edge.node);
          if (field == "kind") domain.push("string:"+variant.get(AttributeKind.Name));
          else { const discriminator: number = bindingChild(variant,EdgeRole.Discriminator); if (discriminator >= 0 && this.attributeOf(declaration.module,discriminator,AttributeKind.Field) == field) domain.push(this.attributeOf(declaration.module,discriminator,AttributeKind.LiteralType)+":"+this.attributeOf(declaration.module,discriminator,AttributeKind.Value)); }
        }
      }
    }
    if (domain.length == 0) domain = this.literalKeys(memoryValue(patternType));
    if (args.length == 2 && domain.length == 0) { const key: string = this.caseKey(module,args[0],[]); if (key != "") domain.push(key); }
    let total: boolean = fallback;
    if (!total && domain.length > 0) { total = true; for (const key of domain) if (!patterns.includes(key)) total = false; }
    this.result.files[module].matchCoverage[id] = (total ? "total" : "traps");
    this.result.files[module].types[list] = "!matchCase[]"; const result: string = results.length == 0 ? "void" : joinTypes(results,"|");
    let formal: string = subject;
    if (this.transferType(subject) && !consumes && [NodeKind.IdentifierExpression,NodeKind.MemberExpression,NodeKind.IndexExpression].includes(this.kindOf(module,args[0]))) {
      formal = mode+"<"+subject+">"; if (mode == "ref") this.mutableArgument(module,args[0],subject);
    }
    this.result.files[module].signatures[id] = "(" + formal + (args.length == 3 ? ",string" : "") + ",!matchCase[])=>" + result; return result;
  }
  unionCall(module: number, id: number, sid: number, receiver: string, expected: string): string {
    const symbol = this.binding.symbols[sid]; const n: rc<AstNode> = this.node(module,id); let args: number[] = [];
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    const declaration: number = this.binding.files[symbol.module].parents[symbol.node]; const owner: number = this.binding.files[symbol.module].declarations[declaration];
    let base: string = receiver.startsWith("class:") ? receiver.slice(6,receiver.length) : "";
    if (this.nominalSymbol(expected) == owner) { if (genericBase(expected) == "variant") base = genericArguments(expected)[0]; else base = expected; }
    const parameters: number[] = this.genericParameters(owner);
    if (base == "" || (parameters.length > 0 && genericBase(base) == "")) {
      let values: string[] = []; for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) values.push(this.annotation(module,id,attr.value));
      if (values.length == 0 && parameters.length > 0 && args.length == 1) {
        const payload: string = this.annotation(symbol.module,symbol.node,this.attributeOf(symbol.module,symbol.node,AttributeKind.Payload));
        for (const parameter of parameters) {
          const token: string = "@" + numberToString(this.binding.files[symbol.module].declarations[parameter]);
          values.push(payload == token ? this.expression(module,args[0],"") : "");
        }
      }
      base = this.instantiateType(module,id,owner,values);
    }
    const signature: string = this.instantiateMember(base,this.symbolType(sid,module,id)); const params: string[] = functionParams(signature);
    if (args.length != params.length) this.report(module,id,"Aridad incorrecta de variante de unión");
    for (let at: number = 0; at < args.length; at = at + 1) {
      const context: string = at < params.length ? params[at] : ""; const actual: string = this.expression(module,args[at],context);
      if (context != "") this.requireType(module,args[at],actual,context);
    }
    this.result.files[module].selected[id] = symbol.node; this.result.files[module].selectedModules[id] = symbol.module; this.result.files[module].signatures[id] = signature;
    return functionReturn(signature);
  }
  unionObject(module: number, id: number, expected: string, owner: number): string {
    const declaration = this.binding.symbols[owner]; const n: rc<AstNode> = this.node(module,id); let selected: number = -1;
    const base: string = genericBase(expected) == "variant" ? genericArguments(expected)[0] : expected;
    for (const edge of this.node(declaration.module,declaration.node).edges) if (edge.role == EdgeRole.Variants) {
      const discriminator: number = this.childOf(declaration.module,edge.node,EdgeRole.Discriminator); if (discriminator < 0) continue;
      const d: rc<AstNode> = this.node(declaration.module,discriminator); const key: string = d.get(AttributeKind.LiteralType) + ":" + d.get(AttributeKind.Value);
      for (const property of n.edges) if (property.role == EdgeRole.Properties && this.attributeOf(module,property.node,AttributeKind.Key) == d.get(AttributeKind.Field) && this.caseKey(module,this.childOf(module,property.node,EdgeRole.Value),[]) == key) selected = edge.node;
    }
    if (selected < 0) { this.report(module,id,"El objeto no selecciona una variante por un discriminador literal válido"); return "!error"; }
    const result: string = "variant<" + base + "," + numberToString(selected) + ">"; let provided: string[] = [];
    for (const edge of n.edges) if (edge.role == EdgeRole.Properties) {
      const p: rc<AstNode> = this.node(module,edge.node); const name: string = p.get(AttributeKind.Key); const value: number = bindingChild(p,EdgeRole.Value);
      if (provided.includes(name)) this.report(module,edge.node,"Campo duplicado '" + name + "'"); provided.push(name);
      const field: string = this.member(module,edge.node,result,name); this.requireType(module,value,this.expression(module,value,field),field);
    }
    for (const field of this.node(declaration.module,selected).edges) if (field.role == EdgeRole.Bindings && !provided.includes(this.attributeOf(declaration.module,field.node,AttributeKind.Name))) this.report(module,id,"Falta el campo requerido '" + this.attributeOf(declaration.module,field.node,AttributeKind.Name) + "'");
    return result;
  }
  taskCollectionCall(module: number, id: number, name: string): string {
    this.suspensionContext(module,id);
    const n: rc<AstNode> = this.node(module,id); let args: number[] = []; let explicitTypes: string[] = [];
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,attr.value));
    if (args.length != 1 || explicitTypes.length > 1) { this.report(module,id,"Un combinador de tareas requiere un array y a lo sumo un tipo explícito"); return "!error"; }
    const context: string = explicitTypes.length == 0 ? "" : "Promise<" + explicitTypes[0] + ">[]";
    const input: string = this.expression(module,args[0],context);
    if (!input.endsWith("[]") || genericBase(semanticElement(input)) != "Promise" || borrowedType(input)) { this.report(module,args[0],"Un combinador requiere Promise<T>[] por transferencia"); return "!error"; }
    const element: string = genericArguments(semanticElement(input))[0];
    if (explicitTypes.length > 0) this.requireType(module,args[0],element,explicitTypes[0]);
    const result: string = name == "all" || name == "promiseAll" ? semanticArray(element) : element;
    this.result.files[module].signatures[id] = "(" + input + ")=>" + result; this.result.files[module].argumentParameters[args[0]] = 0; return result;
  }
  // Contexto de (x) => … cuando el parámetro depende de T o de la sobrecarga: se resuelve con los
  // demás argumentos. En el retorno pueden quedar tipos por deducir, que saldrán de la propia flecha.
  inferredContext(sid: number, receiver: string, n: rc<AstNode>, args: number[], actual: string[], position: number, expected: string, module: number, id: number, callable: string): string {
    // El valor llamado es una función: lo genérico que quede en su firma es de quien llama.
    if (sid < 0 || this.binding.symbols[sid].module < 0 || !callableBinding(this.binding.symbols[sid].kind)) { const inputs: string[] = functionParams(callable); return position >= 0 && position < inputs.length ? inputs[position] : ""; }
    const owner: number = this.binding.symbols[sid].module;
    for (const declaration of this.binding.symbols[sid].declarations) {
      const signature: string = this.instantiateMember(receiver,this.signature(owner,declaration)); let parameters: string[] = functionParams(signature); let returns: string = functionReturn(signature);
      if (position < 0 || position >= parameters.length || (restPosition(signature) < 0 && args.length > parameters.length)) continue;
      let explicitTypes: string[] = []; for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,attr.value));
      let g: number = 0; let fits: boolean = true;
      for (const edge of this.node(owner,declaration).edges) if (edge.role == EdgeRole.TypeParameters) {
        const token: string = "@" + numberToString(this.binding.files[owner].declarations[edge.node]); let value: string = g < explicitTypes.length ? explicitTypes[g] : ""; g = g + 1;
        for (let a: number = 0; a < args.length && value == ""; a = a + 1) {
          if (actual[a] == "") continue; const p: number = this.argumentPosition(owner,declaration,module,args[a],a); if (p < 0 || p >= parameters.length) continue;
          let pattern: string = argumentType(parameters[p],this.kindOf(module,args[a]) == NodeKind.SpreadElement); if (genericBase(pattern) == "Optional" && genericBase(actual[a]) != "Optional") pattern = genericArguments(pattern)[0];
          if (actual[a] == "!error") continue;
          value = pattern == token ? actual[a] : this.inferToken(memoryMode(pattern) == "" ? pattern : memoryInner(pattern),memoryMode(pattern) == "" ? actual[a] : memoryValue(actual[a]),token); if (pattern == token + "[]" && actual[a].endsWith("[]")) value = semanticElement(actual[a]);
        }
        if (value == "" && expected != "") value = this.inferToken(returns,expected,token);
        if (literalType(value) && !this.keyParameter(token) && !this.constTypeParameter(token)) value = literalKind(value);
        if (value != "") { for (let p: number = 0; p < parameters.length; p = p + 1) parameters[p] = replaceType(parameters[p],token,value); returns = replaceType(returns,token,value); }
        else for (let p: number = 0; p < parameters.length; p = p + 1) parameters[p] = replaceType(parameters[p],token,"!open");
      }
      for (let a: number = 0; a < args.length; a = a + 1) {
        const p: number = this.argumentPosition(owner,declaration,module,args[a],a);
        if (actual[a] != "" && p >= 0 && p < parameters.length && !parameters[p].includes("!open")) {
          const paramTarget: string = argumentType(parameters[p],this.kindOf(module,args[a]) == NodeKind.SpreadElement);
          if (!this.compatible(actual[a],paramTarget) && !this.literalMatchesNode(module,this.argumentValue(module,args[a]),actual[a],paramTarget)) fits = false;
        }
      }
      for (let p: number = 0; p < parameters.length; p = p + 1) parameters[p] = this.settleKeys(parameters[p]);
      let target: string = argumentType(parameters[position],false); if (genericBase(target) == "Optional") target = genericArguments(target)[0]; if (borrowedType(target)) target = memoryInner(target);
      if (fits && functionClose(target) >= 0) return target;
    }
    return "";
  }
  // Number(x) con import Number from "estatic:number": la clase es la del runtime, la llamada convierte.
  runtimeNumber(sid: number): boolean {
    const target: number = sid < 0 ? -1 : this.origin(sid); if (target < 0 || this.binding.symbols[target].kind != "ClassDeclaration" || this.binding.symbols[target].module < 0) return false;
    return this.binding.symbols[target].name == "Number" && this.graph.modules[this.binding.symbols[target].module].file.endsWith("runtime/lib/number.ts");
  }
  // ── Metaprogramación en compilación: estatic:meta (#449) ──────────────────
  metaStringArrayType(): string { return this.sharing ? "rc<string[]>" : "string[]"; }
  metaClassType(className: string): string {
    const sid: number = metaClassSymbol(this.graph,this.binding,className);
    if (sid < 0) return "!error";
    return this.sharing ? "rc<" + this.nominal(sid) + ">" : this.nominal(sid);
  }
  // Comprueba si un nodo `id` está dentro del valor por defecto de un parámetro de una función.
  // Devuelve [callableNode, paramNode] o [-1, -1] si no está en un valor por defecto.
  metaDefaultContext(module: number, id: number): number[] {
    let cur: number = id;
    while (cur >= 0) {
      const parent: number = this.binding.files[module].parents[cur];
      if (parent >= 0 && this.kindOf(module,parent) == NodeKind.Parameter && bindingChild(this.node(module,parent),EdgeRole.DefaultValue) == cur) {
        const fnNode: number = this.binding.files[module].parents[parent];
        if (fnNode >= 0 && isCallableNodeKind(this.kindOf(module,fnNode))) return [fnNode, parent];
      }
      cur = parent;
    }
    return [-1, -1];
  }
  // Selecciona una declaración de función/método (con desambiguación explícita por <Firma> si hay sobrecargas).
  selectMetaOverload(module: number, id: number, targetModule: number, declarations: number[], explicitTypes: string[], label: string): number {
    if (declarations.length == 0) return -1;
    if (declarations.length == 1) return declarations[0];
    if (explicitTypes.length == 0) {
      this.report(module,id,"META_AMBIGUOUS_OVERLOAD: '" + label + "' tiene varias sobrecargas; indica la firma como argumento de tipo (ej. funcInfo<(a: string) => void>(" + label + "))");
      return -1;
    }
    const wanted: string = this.annotation(module,id,explicitTypes[0]);
    if (wanted == "!error" || functionClose(wanted) < 0) {
      this.report(module,id,"META_AMBIGUOUS_OVERLOAD: el argumento de tipo para desambiguar '" + label + "' debe ser una firma de función");
      return -1;
    }
    const wantedParams: string[] = functionParams(wanted);
    const wantedReturn: string = functionReturn(wanted);
    let exact: number[] = [];
    let compat: number[] = [];
    for (const decl of declarations) {
      const sig: string = this.signature(targetModule,decl);
      const candParams: string[] = functionParams(sig);
      const candReturn: string = functionReturn(sig);
      if (candParams.length == wantedParams.length) {
        let sameParams: boolean = true;
        for (let i: number = 0; i < candParams.length; i = i + 1) if (memoryValue(candParams[i]) != memoryValue(wantedParams[i])) sameParams = false;
        if (sameParams && memoryValue(candReturn) == memoryValue(wantedReturn)) { exact.push(decl); continue; }
      }
      if (this.compatible(sig,wanted) && this.compatible(wanted,sig)) compat.push(decl);
    }
    if (exact.length == 1) return exact[0];
    if (exact.length == 0 && compat.length == 1) return compat[0];
    this.report(module,id,"META_AMBIGUOUS_OVERLOAD: ninguna sobrecarga única de '" + label + "' coincide con '" + this.displayType(wanted) + "'");
    return -1;
  }
  // Clona el cuerpo de la arrow de forEachField sustituyendo `name` por literal string y `value` por `__meta_obj.campo`.
  cloneMetaBody(
    module: number,
    id: number,
    nameParamSid: number,
    valueParamSid: number,
    fieldName: string,
    objSym: number,
    remapOld: ref<number[]>,
    remapNew: ref<number[]>
  ): number {
    if (id < 0) return -1;
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.IdentifierExpression) {
      const refSid: number = this.reference(module,id);
      if (nameParamSid >= 0 && refSid == nameParamSid) {
        return this.addNode(module,NodeKind.LiteralExpression,id,[new AstAttribute(AttributeKind.LiteralType,"string"),new AstAttribute(AttributeKind.Value,fieldName)],[]);
      }
      if (valueParamSid >= 0 && refSid == valueParamSid) {
        const objRead: number = this.addNode(module,NodeKind.IdentifierExpression,id,[new AstAttribute(AttributeKind.Name,"__meta_obj")],[]);
        this.binding.files[module].valueTargets[objRead] = objSym;
        return this.addNode(module,NodeKind.MemberExpression,id,[new AstAttribute(AttributeKind.Optional,"false"),new AstAttribute(AttributeKind.Member,fieldName)],[new AstEdge(EdgeRole.Object,objRead)]);
      }
    }
    // Pre-registrar cualquier símbolo local declarado por este nodo antes de clonar sus hijos.
    const oldDeclSid: number = this.binding.files[module].declarations[id];
    let newDeclSid: number = -1;
    let declScope: number = this.binding.files[module].nodeScopes[id];
    if (oldDeclSid >= 0 && oldDeclSid < this.binding.symbols.length) {
      const oldSym: rc<BindingSymbol> = this.binding.symbols[oldDeclSid];
      if (["VariableDeclaration","UsingDeclaration","ArrayBinding","ObjectBinding","Parameter"].includes(oldSym.kind)) {
        this.binding.symbols.push(new BindingSymbol(oldSym.name,oldSym.kind,oldSym.scope,module,-1,oldSym.values,oldSym.types));
        newDeclSid = this.binding.symbols.length - 1;
        this.binding.scopes[oldSym.scope].symbols.push(newDeclSid);
        this.result.symbolTypes.push("");
        this.symbolStates.push(0);
        remapOld.push(oldDeclSid);
        remapNew.push(newDeclSid);
      }
    }
    let edges: AstEdge[] = [];
    for (const edge of n.edges) {
      edges.push(new AstEdge(edge.role,this.cloneMetaBody(module,edge.node,nameParamSid,valueParamSid,fieldName,objSym,remapOld,remapNew)));
    }
    let attributes: AstAttribute[] = [];
    for (const a of n.attributes) attributes.push(a);
    const made: number = this.addNode(module,n.kind,id,attributes,edges);
    this.binding.files[module].nodeScopes[made] = declScope;
    if (newDeclSid >= 0) {
      this.binding.symbols[newDeclSid].node = made;
      this.binding.symbols[newDeclSid].declarations = [made];
      this.binding.files[module].declarations[made] = newDeclSid;
    }
    let targetSid: number = this.binding.files[module].valueTargets[id];
    if (targetSid >= 0) {
      for (let i: number = remapOld.length - 1; i >= 0; i = i - 1) if (remapOld[i] == targetSid) { targetSid = remapNew[i]; break; }
      this.binding.files[module].valueTargets[made] = targetSid;
    }
    let names: number[] = [];
    for (const r of this.nodeReferences(module,id)) {
      const old: rc<BoundReference> = this.binding.references[r];
      let mappedSym: number = old.symbol;
      let mappedTarget: number = old.target;
      for (let i: number = remapOld.length - 1; i >= 0; i = i - 1) {
        if (remapOld[i] == mappedSym) mappedSym = remapNew[i];
        if (remapOld[i] == mappedTarget) mappedTarget = remapNew[i];
      }
      this.binding.references.push(new BoundReference(module,made,old.scope,old.name,old.space,mappedSym,mappedTarget,old.deferred));
      names.push(this.binding.references.length - 1);
    }
    if (names.length > 0) this.extraReferences.set(numberToString(module) + ":" + numberToString(made),names);
    return made;
  }
  checkMetaCall(module: number, id: number, name: string, expected: string): string {
    const n: rc<AstNode> = this.node(module,id);
    let args: number[] = [];
    let explicitTypes: string[] = [];
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(attr.value);

    // 1. nameof
    if (name == "nameof") {
      if (args.length == 0 && explicitTypes.length == 1) {
        const typeText: string = this.annotation(module,id,explicitTypes[0]);
        if (typeText == "!error") return "!error";
        if (typeText.indexOf("@",0) >= 0) {
          let meta = new MetaNode("nameofType"); meta.typeExpr = typeText;
          setMetaNode(this.result.files[module],id,meta);
          return "string";
        }
        let meta = new MetaNode("string");
        meta.text = formatMetaType(this.graph,this.binding,this.result,typeText);
        setMetaNode(this.result.files[module],id,meta);
        return "string";
      }
      if (args.length == 0 && explicitTypes.length == 0) {
        this.report(module,id,"META_TYPE_REQUIRED: nameof requiere un argumento o un parámetro de tipo <T>");
        return "!error";
      }
      if (args.length != 1 || explicitTypes.length > 0) {
        this.report(module,id,"META_NAMEOF_INVALID: nameof admite un único identificador, acceso a campo o parámetro de tipo <T>");
        return "!error";
      }
      const arg: number = args[0];
      const argNode: rc<AstNode> = this.node(module,arg);
      if (argNode.kind == NodeKind.IdentifierExpression) {
        const argSid: number = this.reference(module,arg);
        if (argSid < 0) {
          this.report(module,arg,"META_NAMEOF_INVALID: identificador desconocido '" + argNode.get(AttributeKind.Name) + "'");
          return "!error";
        }
        let meta = new MetaNode("string");
        meta.text = argNode.get(AttributeKind.Name);
        setMetaNode(this.result.files[module],id,meta);
        return "string";
      }
      if (argNode.kind == NodeKind.MemberExpression) {
        const memberName: string = argNode.get(AttributeKind.Member);
        const obj: number = bindingChild(argNode,EdgeRole.Object);
        const objNode: rc<AstNode> = this.node(module,obj);
        // Admitir Clase.prototype.metodo y Clase.constructor también en nameof.
        let specialOk: boolean = false;
        if (objNode.kind == NodeKind.IdentifierExpression) {
          const clsSid: number = this.origin(this.reference(module,obj));
          if (clsSid >= 0 && this.binding.symbols[clsSid].kind == "ClassDeclaration" && memberName == "constructor") specialOk = true;
        } else if (objNode.kind == NodeKind.MemberExpression && objNode.get(AttributeKind.Member) == "prototype") {
          const protoObj: number = bindingChild(objNode,EdgeRole.Object);
          if (protoObj >= 0 && this.kindOf(module,protoObj) == NodeKind.IdentifierExpression) {
            const clsSid: number = this.origin(this.reference(module,protoObj));
            if (clsSid >= 0 && this.binding.symbols[clsSid].kind == "ClassDeclaration" && this.memberSymbol(this.nominal(clsSid),memberName) >= 0) specialOk = true;
          }
        }
        if (!specialOk) {
          const bound: number = this.reference(module,arg);
          if (bound < 0) {
            const recv: string = this.expression(module,obj,"");
            if (recv == "!error") return "!error";
            if (this.member(module,arg,recv,memberName) == "!error") return "!error";
          }
        }
        let meta = new MetaNode("string");
        meta.text = memberName;
        setMetaNode(this.result.files[module],id,meta);
        return "string";
      }
      this.report(module,arg,"META_NAMEOF_INVALID: nameof solo admite variables, funciones, campos o tipos, no expresiones arbitrarias");
      return "!error";
    }

    // 2. typeName
    if (name == "typeName") {
      if (args.length == 0 && explicitTypes.length == 1) {
        const typeText: string = this.annotation(module,id,explicitTypes[0]);
        if (typeText == "!error") return "!error";
        let meta = new MetaNode("typeName");
        meta.typeExpr = typeText;
        if (typeText.indexOf("@",0) < 0) meta.text = formatMetaType(this.graph,this.binding,this.result,typeText);
        setMetaNode(this.result.files[module],id,meta);
        return "string";
      }
      if (args.length == 1 && explicitTypes.length == 0) {
        const exprType: string = this.expression(module,args[0],"");
        if (exprType == "!error") return "!error";
        let meta = new MetaNode("typeName");
        meta.typeExpr = exprType;
        if (exprType.indexOf("@",0) < 0) meta.text = formatMetaType(this.graph,this.binding,this.result,exprType);
        setMetaNode(this.result.files[module],id,meta);
        return "string";
      }
      this.report(module,id,"META_TYPE_REQUIRED: typeName requiere una expresión o un parámetro de tipo <T>");
      return "!error";
    }

    // 3. funcInfo & paramNames
    if (name == "funcInfo" || name == "paramNames") {
      if (args.length != 1 || explicitTypes.length > 1) {
        this.report(module,id,"META_FUNCTION_NOT_STATIC: " + name + " requiere una función, método o constructor estático");
        return "!error";
      }
      const arg: number = args[0];
      const argNode: rc<AstNode> = this.node(module,arg);
      let targetMod: number = -1;
      let targetNode: number = -1;
      let fnName: string = "";
      let overrideReturn: string = "";
      let implicitCtorLine: number = 0;

      if (argNode.kind == NodeKind.IdentifierExpression) {
        const rawSid: number = this.reference(module,arg);
        const symId: number = rawSid >= 0 ? this.origin(rawSid) : -1;
        if (symId < 0) {
          this.report(module,arg,"META_FUNCTION_NOT_STATIC: '" + argNode.get(AttributeKind.Name) + "' no es una función conocida");
          return "!error";
        }
        const sym: rc<BindingSymbol> = this.binding.symbols[symId];
        if (sym.kind == "FunctionDeclaration" && sym.module >= 0) {
          const picked: number = this.selectMetaOverload(module,id,sym.module,sym.declarations,explicitTypes,sym.name);
          if (picked < 0) return "!error";
          targetMod = sym.module;
          targetNode = picked;
          fnName = sym.name;
          // Garantizar que el retorno deducido esté calculado.
          this.symbolType(symId,sym.module,picked);
        } else if (sym.kind == "VariableDeclaration" && sym.module >= 0 && this.attributeOf(sym.module,sym.node,AttributeKind.Mutable) != "true") {
          const init: number = bindingChild(this.node(sym.module,sym.node),EdgeRole.Initializer);
          if (init >= 0 && this.kindOf(sym.module,init) == NodeKind.ArrowFunctionExpression) {
            targetMod = sym.module;
            targetNode = init;
            fnName = sym.name;
            this.symbolType(symId,sym.module,sym.node);
          } else {
            this.report(module,arg,"META_FUNCTION_NOT_STATIC: '" + sym.name + "' no es una función conocida en tiempo de compilación");
            return "!error";
          }
        } else {
          this.report(module,arg,"META_FUNCTION_NOT_STATIC: '" + sym.name + "' es un valor dinámico o parámetro, no una función conocida");
          return "!error";
        }
      } else if (argNode.kind == NodeKind.MemberExpression) {
        const memberName: string = argNode.get(AttributeKind.Member);
        const obj: number = bindingChild(argNode,EdgeRole.Object);
        const objNode: rc<AstNode> = this.node(module,obj);
        const bound: number = this.reference(module,arg);
        if (bound >= 0) {
          const symId: number = this.origin(bound);
          const sym: rc<BindingSymbol> = this.binding.symbols[symId];
          if (sym.kind == "FunctionDeclaration" && sym.module >= 0) {
            const picked: number = this.selectMetaOverload(module,id,sym.module,sym.declarations,explicitTypes,sym.name);
            if (picked < 0) return "!error";
            targetMod = sym.module; targetNode = picked; fnName = sym.name;
            this.symbolType(symId,sym.module,picked);
          } else {
            this.report(module,arg,"META_FUNCTION_NOT_STATIC: '" + memberName + "' no es una función conocida");
            return "!error";
          }
        } else if (objNode.kind == NodeKind.MemberExpression && objNode.get(AttributeKind.Member) == "prototype") {
          // Clase.prototype.metodo
          const clsExpr: number = bindingChild(objNode,EdgeRole.Object);
          const clsSid: number = clsExpr >= 0 && this.kindOf(module,clsExpr) == NodeKind.IdentifierExpression ? this.origin(this.reference(module,clsExpr)) : -1;
          if (clsSid < 0 || this.binding.symbols[clsSid].kind != "ClassDeclaration") {
            this.report(module,arg,"META_FUNCTION_NOT_STATIC: '" + memberName + "' requiere una clase conocida antes de '.prototype'");
            return "!error";
          }
          const mSid: number = this.memberSymbol(this.nominal(clsSid),memberName);
          if (mSid < 0 || this.binding.symbols[mSid].kind != "ClassMethod") {
            this.report(module,arg,"META_FUNCTION_NOT_STATIC: la clase '" + this.binding.symbols[clsSid].name + "' no declara el método '" + memberName + "'");
            return "!error";
          }
          const mSym: rc<BindingSymbol> = this.binding.symbols[mSid];
          const picked: number = this.selectMetaOverload(module,id,mSym.module,mSym.declarations,explicitTypes,this.binding.symbols[clsSid].name + ".prototype." + memberName);
          if (picked < 0) return "!error";
          targetMod = mSym.module; targetNode = picked; fnName = memberName;
          this.symbolType(mSid,mSym.module,picked);
        } else if (objNode.kind == NodeKind.IdentifierExpression) {
          const clsSid: number = this.origin(this.reference(module,obj));
          if (clsSid < 0 || this.binding.symbols[clsSid].kind != "ClassDeclaration") {
            this.report(module,arg,"META_FUNCTION_NOT_STATIC: solo se admite una función, Clase.prototype.metodo o Clase.constructor");
            return "!error";
          }
          const clsSym: rc<BindingSymbol> = this.binding.symbols[clsSid];
          if (memberName == "constructor") {
            let ctors: number[] = [];
            for (const edge of this.node(clsSym.module,clsSym.node).edges) {
              if (edge.role == EdgeRole.Methods && this.attributeOf(clsSym.module,edge.node,AttributeKind.Name) == "constructor") ctors.push(edge.node);
            }
            if (ctors.length == 0) {
              targetMod = clsSym.module; targetNode = -1; fnName = "constructor";
              overrideReturn = clsSym.name; implicitCtorLine = this.node(clsSym.module,clsSym.node).start.line;
            } else {
              const picked: number = this.selectMetaOverload(module,id,clsSym.module,ctors,explicitTypes,clsSym.name + ".constructor");
              if (picked < 0) return "!error";
              targetMod = clsSym.module; targetNode = picked; fnName = "constructor"; overrideReturn = clsSym.name;
            }
          } else {
            const mSid: number = this.memberSymbol("class:" + this.nominal(clsSid),memberName);
            if (mSid < 0 || this.binding.symbols[mSid].kind != "ClassMethod") {
              this.report(module,arg,"META_FUNCTION_NOT_STATIC: '" + clsSym.name + "." + memberName + "' no es un método estático conocido");
              return "!error";
            }
            const mSym: rc<BindingSymbol> = this.binding.symbols[mSid];
            const picked: number = this.selectMetaOverload(module,id,mSym.module,mSym.declarations,explicitTypes,clsSym.name + "." + memberName);
            if (picked < 0) return "!error";
            targetMod = mSym.module; targetNode = picked; fnName = memberName;
            this.symbolType(mSid,mSym.module,picked);
          }
        } else {
          this.report(module,arg,"META_FUNCTION_NOT_STATIC: la función no se puede determinar estáticamente en compilación");
          return "!error";
        }
      } else {
        this.report(module,arg,"META_FUNCTION_NOT_STATIC: la función no se puede determinar estáticamente en compilación");
        return "!error";
      }

      let paramEntries: MetaParamEntry[] = [];
      let pNames: string[] = [];
      if (targetNode >= 0) {
        const declNode: rc<AstNode> = this.node(targetMod,targetNode);
        let idx: number = 0;
        for (const edge of declNode.edges) if (edge.role == EdgeRole.Params) {
          const pNode: rc<AstNode> = this.node(targetMod,edge.node);
          const pName: string = pNode.get(AttributeKind.Name);
          const pSid: number = this.binding.files[targetMod].declarations[edge.node];
          const pTypeRaw: string = pSid >= 0 ? this.symbolType(pSid,targetMod,edge.node) : this.parameterType(targetMod,edge.node);
          const pHasDefault: boolean = bindingChild(pNode,EdgeRole.DefaultValue) >= 0;
          const pIsRest: boolean = pNode.get(AttributeKind.Variadic) == "true";
          const cleanType: string = pTypeRaw.startsWith("...") ? pTypeRaw.slice(3,pTypeRaw.length) : pTypeRaw;
          paramEntries.push(new MetaParamEntry(pName,formatMetaType(this.graph,this.binding,this.result,cleanType),idx,pHasDefault,pIsRest));
          pNames.push(pName);
          idx = idx + 1;
        }
      }
      if (name == "paramNames") {
        let meta = new MetaNode("stringArray");
        meta.items = pNames;
        setMetaNode(this.result.files[module],id,meta);
        return this.metaStringArrayType();
      }
      let meta = new MetaNode("funcInfo");
      meta.text = fnName;
      meta.targetModule = targetMod;
      meta.targetNode = targetNode;
      meta.params = paramEntries;
      meta.isAsync = targetNode >= 0 ? this.asynchronous(targetMod,targetNode) : false;
      meta.moduleName = formatMetaModuleName(this.graph,targetMod);
      meta.line = targetNode >= 0 ? this.node(targetMod,targetNode).start.line : implicitCtorLine;
      if (overrideReturn != "") meta.returnType = overrideReturn;
      else {
        const sig: string = this.signature(targetMod,targetNode);
        meta.returnType = formatMetaType(this.graph,this.binding,this.result,functionReturn(sig));
      }
      setMetaNode(this.result.files[module],id,meta);
      return this.metaClassType("FuncInfo");
    }

    // 4. currentFunction & currentParams
    if (name == "currentFunction" || name == "currentParams") {
      if (args.length != 0 || explicitTypes.length != 0) {
        this.report(module,id,name + " no recibe argumentos");
        return "!error";
      }
      const enc = enclosingCallableInfo(this.graph,this.binding,module,id);
      if (name == "currentFunction") {
        let meta = new MetaNode("string"); meta.text = enc.name;
        setMetaNode(this.result.files[module],id,meta);
        return "string";
      }
      let meta = new MetaNode("stringArray"); meta.items = enc.params;
      setMetaNode(this.result.files[module],id,meta);
      return this.metaStringArrayType();
    }

    // 5. callerName, callerLine & argText (solo como valor por defecto de un parámetro)
    if (name == "callerName" || name == "callerLine" || name == "argText") {
      const ctx: number[] = this.metaDefaultContext(module,id);
      const fnNode: number = ctx[0];
      const paramNode: number = ctx[1];
      if (fnNode < 0 || paramNode < 0) {
        const code: string = name == "argText" ? "META_ARGTEXT_INVALID" : "META_CALLER_DEFAULT_ONLY";
        this.report(module,id,code + ": " + name + "() solo puede usarse como valor por defecto de un parámetro");
        return "!error";
      }
      if (name == "callerName") {
        if (args.length != 0 || explicitTypes.length != 0) { this.report(module,id,"callerName() no recibe argumentos"); return "!error"; }
        setMetaNode(this.result.files[module],id,new MetaNode("callerName"));
        return "string";
      }
      if (name == "callerLine") {
        if (args.length != 0 || explicitTypes.length != 0) { this.report(module,id,"callerLine() no recibe argumentos"); return "!error"; }
        setMetaNode(this.result.files[module],id,new MetaNode("callerLine"));
        return "number";
      }
      if (args.length != 1 || explicitTypes.length != 0 || this.kindOf(module,args[0]) != NodeKind.IdentifierExpression) {
        this.report(module,id,"META_ARGTEXT_INVALID: argText requiere el nombre de un parámetro de la misma función");
        return "!error";
      }
      const targetSid: number = this.reference(module,args[0]);
      let foundIdx: number = -1;
      let idx: number = 0;
      for (const edge of this.node(module,fnNode).edges) if (edge.role == EdgeRole.Params) {
        if (edge.node != paramNode && this.binding.files[module].declarations[edge.node] == targetSid) foundIdx = idx;
        idx = idx + 1;
      }
      if (foundIdx < 0) {
        this.report(module,args[0],"META_ARGTEXT_INVALID: '" + this.attributeOf(module,args[0],AttributeKind.Name) + "' no es otro parámetro de esta función");
        return "!error";
      }
      let meta = new MetaNode("argText");
      meta.paramIndex = foundIdx;
      setMetaNode(this.result.files[module],id,meta);
      return "string";
    }

    // 6. fieldNames<T>()
    if (name == "fieldNames") {
      if (explicitTypes.length != 1 || args.length != 0) {
        this.report(module,id,"META_TYPE_REQUIRED: fieldNames<T>() requiere exactamente un argumento de tipo <T>");
        return "!error";
      }
      const typeText: string = this.annotation(module,id,explicitTypes[0]);
      if (typeText == "!error") return "!error";
      if (typeText.indexOf("@",0) >= 0) {
        let meta = new MetaNode("fieldNames");
        meta.typeExpr = typeText;
        meta.targetModule = module;
        meta.targetNode = id;
        setMetaNode(this.result.files[module],id,meta);
        return this.metaStringArrayType();
      }
      const plain: string = memoryValue(typeText);
      const ownerSid: number = this.nominalSymbol(plain);
      if (ownerSid < 0 || !["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[ownerSid].kind)) {
        this.report(module,id,"META_FIELD_TARGET_INVALID: fieldNames<T>() requiere una clase o interfaz, no '" + this.displayType(typeText) + "'");
        return "!error";
      }
      const fields = collectVisibleFields(this.graph,this.binding,this.result,module,id,typeText);
      let names: string[] = [];
      for (const f of fields) names.push(f.name);
      let meta = new MetaNode("stringArray");
      meta.items = names;
      setMetaNode(this.result.files[module],id,meta);
      return this.metaStringArrayType();
    }

    // 7. forEachField(obj, (name, value) => ...)
    if (name == "forEachField") {
      if (args.length != 2) {
        this.report(module,id,"META_FIELD_TARGET_INVALID: forEachField requiere (objeto, (nombre, valor) => ...)");
        return "!error";
      }
      const objArg: number = args[0];
      const visitArg: number = args[1];
      const objType: string = this.expression(module,objArg,"");
      if (objType == "!error") return "!error";
      const objPlain: string = memoryValue(objType);
      const ownerSid: number = this.nominalSymbol(objPlain);
      if (ownerSid < 0 || !["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[ownerSid].kind)) {
        this.report(module,objArg,"META_FIELD_TARGET_INVALID: forEachField requiere un objeto de clase o interfaz, no '" + this.displayType(objType) + "'");
        return "!error";
      }
      const visitNode: rc<AstNode> = this.node(module,visitArg);
      if (visitNode.kind != NodeKind.ArrowFunctionExpression) {
        this.report(module,visitArg,"META_FIELD_TARGET_INVALID: el segundo argumento de forEachField debe ser una arrow function literal '(name, value) => ...'");
        return "!error";
      }
      let nameParamSid: number = -1;
      let valueParamSid: number = -1;
      let paramCount: number = 0;
      for (const edge of visitNode.edges) if (edge.role == EdgeRole.Params) {
        const pSid: number = this.binding.files[module].declarations[edge.node];
        if (paramCount == 0) nameParamSid = pSid;
        else if (paramCount == 1) valueParamSid = pSid;
        paramCount = paramCount + 1;
      }
      if (paramCount > 2) {
        this.report(module,visitArg,"META_FIELD_TARGET_INVALID: el callback de forEachField admite como máximo 2 parámetros (nombre, valor)");
        return "!error";
      }
      const visitBody: number = bindingChild(visitNode,EdgeRole.Body);
      // Marcar la arrow original y sus parámetros como comprobados: cada campo tiene su propia copia tipada.
      this.result.files[module].types[visitArg] = "!meta-unrolled";
      this.result.files[module].states[visitArg] = 2;
      if (nameParamSid >= 0) { this.result.symbolTypes[nameParamSid] = "string"; this.symbolStates[nameParamSid] = 2; }
      if (valueParamSid >= 0) { this.result.symbolTypes[valueParamSid] = "void"; this.symbolStates[valueParamSid] = 2; }

      const fields = collectVisibleFields(this.graph,this.binding,this.result,module,id,objType);
      const objDecl: number = this.addNode(module,NodeKind.VariableDeclaration,id,[new AstAttribute(AttributeKind.Name,"__meta_obj_" + numberToString(id)),new AstAttribute(AttributeKind.Mutable,"false")],[]);
      const objSymType: string = this.sharing ? objType : (borrowedType(objType) ? objType : "constRef<" + objPlain + ">");
      const objSym: number = this.addSymbol("__meta_obj_" + numberToString(id),"VariableDeclaration",this.binding.files[module].nodeScopes[id],module,objDecl,objSymType);
      this.result.files[module].types[objDecl] = objSymType;
      this.result.files[module].states[objDecl] = 2;

      let meta = new MetaNode("forEachField");
      meta.objSym = objSym;
      meta.objArg = objArg;
      for (const f of fields) {
        let remapOld: number[] = [];
        let remapNew: number[] = [];
        const cloned: number = this.cloneMetaBody(module,visitBody,nameParamSid,valueParamSid,f.name,objSym,remapOld,remapNew);
        if (this.kindOf(module,cloned) == NodeKind.BlockStatement) this.statement(module,cloned,"void",0);
        else this.expression(module,cloned,"");
        meta.stepNodes.push(cloned);
      }
      setMetaNode(this.result.files[module],id,meta);
      return "void";
    }

    if (name == "hasField" || name == "staticAssert" || name == "compileError" || name == "compileWarning" || name == "embedText" || name == "embedBytes" || name == "buildEnv") {
      for (const argId of args) this.expression(module,argId,"");
    }
    if (name == "fieldsOf" || name == "methodsOf" || name == "enumValues" || name == "hasField" || name == "isSameType") {
      return this.checkMetaIntrospection(module,id,name,args,explicitTypes);
    }
    if (name == "staticAssert" || name == "compileError" || name == "compileWarning") {
      return this.checkMetaAssertOrDiag(module,id,name,args);
    }
    if (name == "embedText" || name == "embedBytes" || name == "buildEnv") {
      return this.checkMetaResource(module,id,name,args);
    }
    return "!error";
  }
  checkMetaIntrospection(module: number, id: number, name: string, args: number[], explicitTypes: string[]): string {
    if (name == "fieldsOf") return this.checkMetaFieldsOf(module,id,args,explicitTypes);
    if (name == "methodsOf") return this.checkMetaMethodsOf(module,id,args,explicitTypes);
    if (name == "enumValues") return this.checkMetaEnumValues(module,id,args,explicitTypes);
    if (name == "hasField") return this.checkMetaHasField(module,id,args,explicitTypes);
    return this.checkMetaIsSameType(module,id,args,explicitTypes);
  }
  checkMetaFieldsOf(module: number, id: number, args: number[], explicitTypes: string[]): string {
    if (explicitTypes.length != 1 || args.length != 0) {
      this.report(module,id,"META_FIELD_TARGET_INVALID: fieldsOf<T>() requiere exactamente un argumento de tipo y sin argumentos de valor");
      return "!error";
    }
    const typeText: string = this.annotation(module,id,explicitTypes[0]);
    if (typeText == "!error") return "!error";
    const ownerSid: number = this.nominalSymbol(memoryValue(typeText));
    if (ownerSid < 0 || !["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[ownerSid].kind)) {
      this.report(module,id,"META_FIELD_TARGET_INVALID: fieldsOf<T>() requiere una clase o interfaz, no '" + this.displayType(typeText) + "'");
      return "!error";
    }
    const fields = collectVisibleFields(this.graph,this.binding,this.result,module,id,typeText);
    let meta = new MetaNode("fieldsOf");
    for (const f of fields) {
      meta.fieldInfos.push(new MetaFieldEntry(f.name,formatMetaType(this.graph,this.binding,this.result,f.fieldType),f.optional,f.isReadonly,f.visibility,f.hasDefault));
    }
    setMetaNode(this.result.files[module],id,meta);
    const clsType: string = this.metaClassType("FieldInfo");
    return clsType != "" ? (this.sharing ? "rc<" + clsType + "[]>" : clsType + "[]") : "!error";
  }
  checkMetaMethodsOf(module: number, id: number, args: number[], explicitTypes: string[]): string {
    if (explicitTypes.length != 1 || args.length != 0) {
      this.report(module,id,"META_FIELD_TARGET_INVALID: methodsOf<T>() requiere exactamente un argumento de tipo y sin argumentos de valor");
      return "!error";
    }
    const typeText: string = this.annotation(module,id,explicitTypes[0]);
    if (typeText == "!error") return "!error";
    const ownerSid: number = this.nominalSymbol(memoryValue(typeText));
    if (ownerSid < 0 || !["ClassDeclaration","InterfaceDeclaration"].includes(this.binding.symbols[ownerSid].kind)) {
      this.report(module,id,"META_FIELD_TARGET_INVALID: methodsOf<T>() requiere una clase o interfaz, no '" + this.displayType(typeText) + "'");
      return "!error";
    }
    const methods = collectVisibleMethods(this.graph,this.binding,this.result,module,id,typeText);
    let meta = new MetaNode("methodsOf");
    for (const m of methods) {
      meta.methodInfos.push(new MetaMethodEntry(m.name,m.returnType,m.paramCount,m.isAsync,m.isStatic,m.visibility));
    }
    setMetaNode(this.result.files[module],id,meta);
    const clsType: string = this.metaClassType("MethodInfo");
    return clsType != "" ? (this.sharing ? "rc<" + clsType + "[]>" : clsType + "[]") : "!error";
  }
  checkMetaEnumValues(module: number, id: number, args: number[], explicitTypes: string[]): string {
    if (explicitTypes.length != 1 || args.length != 0) {
      this.report(module,id,"META_ENUM_TARGET_INVALID: enumValues<E>() requiere exactamente un argumento de tipo y sin argumentos de valor");
      return "!error";
    }
    const typeText: string = this.annotation(module,id,explicitTypes[0]);
    if (typeText == "!error") return "!error";
    const ownerSid: number = this.nominalSymbol(memoryValue(typeText));
    if (ownerSid < 0 || !["EnumDeclaration","UnionDeclaration"].includes(this.binding.symbols[ownerSid].kind)) {
      this.report(module,id,"META_ENUM_TARGET_INVALID: enumValues<E>() requiere un enum o una union discriminada, no '" + this.displayType(typeText) + "'");
      return "!error";
    }
    let meta = new MetaNode("stringArray");
    meta.items = collectEnumOrUnionValues(this.graph,this.binding,typeText);
    setMetaNode(this.result.files[module],id,meta);
    return this.metaStringArrayType();
  }
  checkMetaHasField(module: number, id: number, args: number[], explicitTypes: string[]): string {
    if (explicitTypes.length != 1 || args.length != 1) {
      this.report(module,id,"META_FIELD_TARGET_INVALID: hasField<T>(nombre) requiere un argumento de tipo y un nombre literal string");
      return "!error";
    }
    const typeText: string = this.annotation(module,id,explicitTypes[0]);
    if (typeText == "!error") return "!error";
    const fieldName: string = evalMetaStaticString(this.graph,this.binding,this.result.files[module],module,args[0]);
    if (fieldName == "!meta:nonconst") {
      this.report(module,args[0],"META_FIELD_TARGET_INVALID: hasField<T>(nombre) requiere un literal string en compilación");
      return "!error";
    }
    let found: boolean = false;
    const fields = collectVisibleFields(this.graph,this.binding,this.result,module,id,typeText);
    for (const f of fields) if (f.name == fieldName) { found = true; break; }
    let meta = new MetaNode("bool");
    meta.boolValue = found;
    setMetaNode(this.result.files[module],id,meta);
    return "boolean";
  }
  checkMetaIsSameType(module: number, id: number, args: number[], explicitTypes: string[]): string {
    if (explicitTypes.length != 2 || args.length != 0) {
      this.report(module,id,"META_TYPE_REQUIRED: isSameType<A, B>() requiere exactamente 2 argumentos de tipo");
      return "!error";
    }
    const typeA: string = this.annotation(module,id,explicitTypes[0]);
    const typeB: string = this.annotation(module,id,explicitTypes[1]);
    if (typeA == "!error" || typeB == "!error") return "!error";
    const plainA: string = memoryValue(typeA);
    const plainB: string = memoryValue(typeB);
    let meta = new MetaNode("isSameType");
    meta.typeExpr = plainA;
    meta.typeExprB = plainB;
    meta.boolValue = plainA == plainB;
    setMetaNode(this.result.files[module],id,meta);
    return "boolean";
  }
  checkMetaAssertOrDiag(module: number, id: number, name: string, args: number[]): string {
    if (name == "staticAssert") {
      if (args.length < 1 || args.length > 2) {
        this.report(module,id,"META_STATIC_ASSERT: staticAssert requiere (condicion, mensaje?)");
        return "!error";
      }
      if (this.result.files[module].types[args[0]] == "!error") return "!error";
      let meta = new MetaNode("staticAssert");
      meta.targetModule = module;
      meta.targetNode = id;
      meta.paramIndex = args[0];
      meta.objArg = args.length == 2 ? args[1] : -1;
      setMetaNode(this.result.files[module],id,meta);
      return "void";
    }
    if (args.length != 1) {
      const code: string = name == "compileError" ? "META_COMPILE_ERROR" : "META_COMPILE_WARNING";
      this.report(module,id,code + ": " + name + " requiere un mensaje literal string");
      return "!error";
    }
    let meta = new MetaNode(name);
    meta.targetModule = module;
    meta.targetNode = id;
    meta.objArg = args[0];
    setMetaNode(this.result.files[module],id,meta);
    return "void";
  }
  checkMetaResource(module: number, id: number, name: string, args: number[]): string {
    if (name == "embedText" || name == "embedBytes") {
      if (args.length != 1) {
        this.report(module,id,"META_EMBED_INVALID: " + name + " requiere una ruta literal string");
        return "!error";
      }
      const relPath: string = evalMetaStaticString(this.graph,this.binding,this.result.files[module],module,args[0]);
      if (relPath == "!meta:nonconst" || relPath == "") {
        this.report(module,args[0],"META_EMBED_INVALID: " + name + " requiere una ruta literal string no vacía");
        return "!error";
      }
      if (relPath.startsWith("/")) {
        this.report(module,args[0],"META_EMBED_INVALID: " + name + " no admite rutas absolutas: '" + relPath + "'");
        return "!error";
      }
      const modFile: string = this.graph.modules[module].file;
      const slash: number = modFile.lastIndexOf("/");
      const dir: string = slash >= 0 ? modFile.slice(0,slash) : ".";
      const resolved: string = dir + "/" + relPath;
      let meta = new MetaNode(name);
      meta.text = resolved;
      meta.moduleName = relPath;
      meta.targetModule = module;
      meta.targetNode = args[0];
      setMetaNode(this.result.files[module],id,meta);
      return name == "embedBytes" ? (this.sharing ? "rc<number[]>" : "number[]") : "string";
    }
    if (args.length < 1 || args.length > 2) {
      this.report(module,id,"META_BUILD_ENV_INVALID: buildEnv requiere (nombre, respaldo?)");
      return "!error";
    }
    const varName: string = evalMetaStaticString(this.graph,this.binding,this.result.files[module],module,args[0]);
    if (varName == "!meta:nonconst" || varName == "") {
      this.report(module,args[0],"META_BUILD_ENV_INVALID: el nombre de variable de buildEnv debe ser un literal string");
      return "!error";
    }
    let fallback: string = "";
    if (args.length == 2) {
      const fb: string = evalMetaStaticString(this.graph,this.binding,this.result.files[module],module,args[1]);
      if (fb == "!meta:nonconst") {
        this.report(module,args[1],"META_BUILD_ENV_INVALID: el respaldo de buildEnv debe ser un literal string");
        return "!error";
      }
      fallback = fb;
    }
    let meta = new MetaNode("buildEnv");
    meta.text = varName;
    meta.moduleName = fallback;
    setMetaNode(this.result.files[module],id,meta);
    return "string";
  }
  call(module: number, id: number, callable: string, sid: number, receiver: string = "", expected: string = ""): string {
    if (callable.startsWith("!dyn.")) return this.dynamicCall(module,id,callable.slice(5,callable.length),receiver);
    if (this.dynamics && looseType(memoryValue(callable))) return memoryValue(callable) == "any" ? this.dynamicCall(module,id,"","any") : this.unknownUse(module,id,callable);
    if (callable.startsWith("!cast:")) {
      const target: string = callable.slice(6,callable.length); const n: rc<AstNode> = this.node(module,id); let args: number[] = [];
      for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
      if (args.length != 1) { this.report(module,id,"Un cast numérico requiere un argumento"); return "!error"; }
      const operand: rc<AstNode> = this.node(module,args[0]); let context: string = "";
      if (operand.kind == NodeKind.NamedArgumentExpression || operand.kind == NodeKind.SpreadElement) this.report(module,args[0],"Un cast numérico requiere un argumento posicional simple");
      for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) this.report(module,id,"Un cast numérico no admite argumentos de tipo");
      if (target == "i64" || target == "u64") {
        const literal: rc<AstNode> = operand.kind == NodeKind.UnaryExpression ? this.node(module,bindingChild(operand,EdgeRole.Operand)) : operand;
        if (literal.kind == NodeKind.LiteralExpression && nativeIntegerText(literal.get(AttributeKind.Raw)) != "") context = target;
      }
      const actual: string = this.expression(module,args[0],context);
      if (!numericType(memoryValue(actual))) this.report(module,args[0],"Un cast numérico requiere un valor numérico");
      this.result.files[module].argumentParameters[args[0]] = 0; this.result.files[module].signatures[id] = "(" + actual + ")=>" + target; this.result.files[module].conversions[id] = target; return target;
    }
    if (callable == "!comptime") {
      const n: rc<AstNode> = this.node(module,id); let args: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
      if (args.length != 1) { this.report(module,id,"comptime requiere un único callback sin parámetros"); return "!error"; }
      const callback: string = this.expression(module,args[0],"");
      if (functionClose(callback) < 0 || functionParams(callback).length != 0) { this.report(module,args[0],"comptime requiere un callback invocable sin parámetros"); return "!error"; }
      const result: string = functionReturn(callback); if (result == "void" || this.transferType(result) || containsMemory(result)) this.report(module,id,"COMPTIME_NON_LITERAL: resultado void o contrato de memoria no materializable");
      this.result.files[module].argumentParameters[args[0]] = 0; this.result.files[module].signatures[id] = "(" + callback + ")=>" + result; return result;
    }
    if (callable.startsWith("!tasks:")) return this.taskCollectionCall(module,id,callable.slice(7,callable.length));
    if (callable == "!match") return this.matchCall(module,id);
    if (callable == "!matchCase") { this.report(module,id,"Un caso sólo puede aparecer en el array literal de match"); return "!error"; }
    if (sid >= 0 && this.binding.symbols[sid].kind == "UnionVariant") return this.unionCall(module,id,sid,receiver,expected);
    if (callable.startsWith("!optionalGlobal:")) {
      const object: number = this.childOf(module,id,EdgeRole.Args);
      if (object < 0) { this.report(module,id,"El helper de Optional requiere un receptor y un callback"); return "!error"; }
      const value: string = this.expression(module,object,"");
      if (genericBase(value) != "Optional") { this.report(module,id,"El helper requiere Optional<T>"); return "!error"; }
      return this.optionalCall(module,id,callable.slice(16,callable.length),value,expected);
    }
    if (callable.startsWith("!optional.")) return this.optionalCall(module,id,callable.slice(10,callable.length),receiver,expected);
    if (callable.startsWith("!array.")) return this.arrayCall(module,id,callable.slice(7,callable.length),receiver,expected);
    if (callable.startsWith("!arrayStatic.")) return this.arrayStaticCall(module,id,callable.slice(13,callable.length),expected);
    if (callable.startsWith("!objectStatic.")) return this.objectStaticCall(module,id,callable.slice(14,callable.length));
    if (callable.startsWith("!promise.")) return this.promiseCall(module,id,callable.slice(9,callable.length),receiver);
    if (callable.startsWith("!promiseStatic.")) return this.promiseStaticCall(module,id,callable.slice(15,callable.length),expected);
    if (callable.startsWith("!container:")) return this.containerCall(module,id,callable.slice(11,callable.length),expected);
    const n: rc<AstNode> = this.node(module,id); let args: number[] = []; let actual: string[] = [];
    let contexts: string[] = functionParams(callable);
    if (callable.startsWith("!builtin:")) { const signatures: string[] = nativeBuiltinSignatures(callable.slice(9,callable.length)); if (signatures.length == 1) contexts = functionParams(signatures[0]); }
    if (sid >= 0 && (this.binding.symbols[sid].module) >= 0 && this.binding.symbols[sid].declarations.length > 1) {
      for (const declaration of this.binding.symbols[sid].declarations) {
        const other: string[] = functionParams(this.signature(this.binding.symbols[sid].module,declaration));
        for (let p: number = 0; p < contexts.length; p = p + 1) if (p >= other.length || contexts[p] != other[p]) contexts[p] = "";
      }
    }
    // #272: con argumentos de tipo explícitos, los parámetros genéricos ya se
    // conocen y dan contexto a los argumentos (f<number | string>([1, "x"])).
    if (sid >= 0 && (this.binding.symbols[sid].module) >= 0 && callableBinding(this.binding.symbols[sid].kind) && this.binding.symbols[sid].declarations.length == 1) {
      const owner: number = this.binding.symbols[sid].module; const declarationNode: rc<AstNode> = this.node(owner,this.binding.symbols[sid].declarations[0]);
      let explicitTypes: string[] = []; for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,attr.value));
      let g: number = 0;
      for (const edge of declarationNode.edges) if (edge.role == EdgeRole.TypeParameters) {
        if (g < explicitTypes.length) for (let p: number = 0; p < contexts.length; p = p + 1) contexts[p] = replaceType(contexts[p],"@" + numberToString(this.binding.files[owner].declarations[edge.node]),explicitTypes[g]);
        g = g + 1;
      }
    }
    let named: boolean = false; let deferred: number[] = []; let positionsOf: number[] = [];
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
      const argument: rc<AstNode> = this.node(module,edge.node);
      if (argument.kind == NodeKind.NamedArgumentExpression) named = true;
      else if (named) this.report(module,edge.node,"Un argumento posicional no puede seguir a uno nombrado");
      let position: number = args.length;
      if (sid >= 0 && this.binding.symbols[sid].module >= 0 && callableBinding(this.binding.symbols[sid].kind)) position = this.argumentPosition(this.binding.symbols[sid].module,this.binding.symbols[sid].node,module,edge.node,args.length);
      else if (argument.kind == NodeKind.NamedArgumentExpression) this.report(module,edge.node,"Un argumento nombrado requiere una declaración con nombres de parámetros");
      if (sid < 0 || (this.binding.symbols[sid].module) < 0 || !callableBinding(this.binding.symbols[sid].kind)) { const rest: number = restPosition(callable); if (rest >= 0 && position >= rest) position = rest; }
      let context: string = position >= 0 && position < contexts.length && (contexts[position].indexOf("@",0) < 0 || sid < 0) ? contexts[position] : "";
      // #235: un parámetro de tipo <const T> deduce el literal exacto del argumento.
      if (position >= 0 && position < contexts.length && (this.constTypeParameter(contexts[position]) || this.keyParameter(contexts[position]))) { const exact: string = this.exactLiteralType(module,edge.node); if (exact != "") context = exact; }
      context = argumentType(context,argument.kind == NodeKind.SpreadElement);
      if (sid >= 0 && this.binding.symbols[sid].module >= 0 && callableBinding(this.binding.symbols[sid].kind) && genericBase(context) == "Optional") {
        const source = this.binding.symbols[sid]; let allOptional: boolean = true; for (const declaration of source.declarations) if (!this.optionalParameter(source.module,declaration,position)) allOptional = false;
        if (allOptional) context = genericArguments(context)[0];
      }
      if (context == "" && argument.kind == NodeKind.ObjectLiteralExpression && sid >= 0 && this.binding.symbols[sid].module >= 0 && callableBinding(this.binding.symbols[sid].kind) && this.binding.symbols[sid].declarations.length > 1) context = this.overloadLiteral(sid,receiver,module,edge.node,position,n);
      args.push(edge.node);
      if (position >= 0 && position < contexts.length && (this.keyParameter(contexts[position]) || (this.constTypeParameter(contexts[position]) && this.nodeLiteralKind(module,edge.node) != "")) && this.exactLiteralType(module,edge.node) != "") { this.expression(module,edge.node,""); actual.push(this.exactLiteralType(module,edge.node)); continue; }
      // emit("cambio", { clave, valor }): con K ya conocida, el contexto es E["cambio"].
      if (context == "" && this.result.keyed && position >= 0 && position < contexts.length && contexts[position].startsWith("$at<")) {
        let known: string = contexts[position]; for (let at: number = 0; at < args.length && at < contexts.length; at = at + 1) if (this.keyParameter(contexts[at]) && literalType(actual[at])) known = replaceType(known,contexts[at],actual[at]);
        known = this.settleKeys(known); if (!known.includes("@") && !known.startsWith("!")) context = known;
      }
      if (context == "" && this.untypedArrow(module,edge.node)) { deferred.push(args.length - 1); positionsOf.push(position); actual.push(""); }
      else {
        actual.push(this.expression(module,edge.node,context));
        if (argument.kind == NodeKind.ArrowFunctionExpression && context != "") { const waits: string = this.asyncArrow(module,edge.node,actual[actual.length - 1],context); if (waits != "") actual[actual.length - 1] = waits; }
      }
    }
    for (let d: number = 0; d < deferred.length; d = d + 1) actual[deferred[d]] = this.expression(module,args[deferred[d]],this.inferredContext(sid,receiver,n,args,actual,positionsOf[d],expected,module,id,callable));
    if (callable == "!move" || callable == "!ref" || callable == "!constRef") {
      if (args.length != 1) { this.report(module,id,"El helper de memoria necesita un argumento"); return "!error"; }
      const arg: rc<AstNode> = this.node(module,args[0]);
      if (callable == "!move") {
        const owner: boolean = this.transferType(actual[0]) || actual[0].startsWith("@") || genericBase(actual[0]) == "pack";
        if (![NodeKind.IdentifierExpression,NodeKind.MemberExpression,NodeKind.IndexExpression].includes(arg.kind)) { this.report(module,id,"E4100: move requiere un lvalue con ownership"); return actual[0]; }
        if (!owner) {
          // #153: move() de valores sin ownership (string, arrays, Map, Set,
          // clases): evita la copia y deja la variable movida (E4102/E4103).
          const value: string = memoryValue(actual[0]);
          if (actual[0] == "!error") return actual[0];
          if (borrowedType(actual[0])) { this.report(module,id,"E4100: move() no puede sacar el valor de un préstamo (T& / const T&)\nayuda: mueve la variable dueña del valor, no la referencia"); return actual[0]; }
          if (numericType(value) || ["boolean","void","null","undefined"].includes(value)) { this.report(module,id,"E4100: move() no se aplica a '" + value + "': los valores escalares se copian sin coste\nayuda: quita el move()"); return actual[0]; }
          if (arg.kind != NodeKind.IdentifierExpression) { this.report(module,id,"E4100: move() de un valor sin ownership solo admite una variable local o un parámetro\nayuda: guarda el valor en una variable con 'let' y muévela"); return actual[0]; }
          const sid: number = this.reference(module,args[0]);
          if (sid >= 0 && this.binding.symbols[sid].kind == "VariableDeclaration" && this.attributeOf(this.binding.symbols[sid].module,this.binding.symbols[sid].node,AttributeKind.Mutable) != "true") { this.report(module,id,"E4100: move() necesita una variable declarada con 'let': '" + this.binding.symbols[sid].name + "' es 'const'\nayuda: declárala con 'let' para poder transferirla"); return actual[0]; }
          this.writable(module,args[0]);
          return actual[0];
        }
        if (arg.kind != NodeKind.IdentifierExpression) this.writable(module,args[0]);
        return actual[0];
      }
      if (arg.kind != NodeKind.IdentifierExpression && arg.kind != NodeKind.MemberExpression && arg.kind != NodeKind.IndexExpression) this.report(module,id,"E4208: un préstamo necesita un lvalue");
      if (callable == "!ref") this.writable(module,args[0]);
      return callable.slice(1,callable.length) + "<" + memoryValue(actual[0]) + ">";
    }
    if (callable == "!print" || callable == "!consoleLog") {

      for (const valueType of actual) if (valueType == "void") this.report(module,id,"No se puede imprimir void");
      // null y undefined escritos aquí se imprimen con su nombre.
      for (let at: number = 0; at < actual.length; at = at + 1) if (actual[at] == "undefined") {
        if (callable == "!consoleLog" && at < args.length && this.undefinedLiteral(module,args[at])) { actual[at] = "string"; this.result.files[module].types[args[at]] = "string"; }
        else this.report(module,id,"No se puede imprimir undefined ni null: no son un valor\nayuda: imprime un T | undefined con 'x ?? valorPorDefecto'");
      }
      this.result.files[module].signatures[id] = "(" + actual.join(",") + ")=>void"; return "void";
    }
    if (callable == "!error") return callable;
    if (callable == "!BigInt") {
      // #237: BigInt(x) desde un number entero, un string o otro bigint.
      if (args.length != 1) { this.report(module,id,"BigInt recibe un argumento"); return "!error"; }
      const input: string = memoryValue(actual[0]);
      if (input != "string" && input != "bigint" && !numericType(input)) { this.report(module,args[0],"BigInt(x) acepta number, string o bigint, no '" + this.displayType(input) + "'"); return "!error"; }
      this.result.files[module].signatures[id] = "(" + (numericType(input) ? "number" : input) + ")=>bigint"; return "bigint";
    }
    if (callable == "!Symbol") {
      // Symbol() / Symbol(descripción): un valor único en cada llamada (#221).
      if (args.length > 1) { this.report(module,id,"Symbol acepta como mucho una descripción"); return "!error"; }
      if (args.length == 1) { this.requireType(module,args[0],memoryValue(actual[0]),"string"); this.result.files[module].signatures[id] = "(string)=>symbol"; }
      else this.result.files[module].signatures[id] = "()=>symbol";
      return "symbol";
    }
    if (callable == "!String" || callable == "!Number") {
      // String(x) y Number(x): de un valor primitivo, un enum, una unión de ellos o algo que puede faltar, como en JavaScript.
      const name: string = callable.slice(1,callable.length); const result: string = name.toLowerCase();
      if (args.length != 1 || this.kindOf(module,args[0]) == NodeKind.SpreadElement) { this.report(module,id,name + " requiere un argumento"); return "!error"; }
      const value: string = memoryValue(actual[0]); const input: string = literalType(value) ? literalKind(value) : value;
      if (value == "!never") return result; // rama a la que no se llega: no se baja
      if (input == "!error") return "!error";
      if (input != "undefined" && !this.convertible(input,name == "Number")) { this.report(module,id,name + "(x) acepta string, number o boolean, no " + this.displayType(actual[0])); return "!error"; }
      this.result.files[module].signatures[id] = "(" + input + ")=>" + result; return result;
    }
    if (callable == "!Boolean") {
      // Boolean(x) es !!x: vale para lo mismo que una condición.
      if (args.length != 1 || this.kindOf(module,args[0]) == NodeKind.SpreadElement) { this.report(module,id,"Boolean requiere un argumento"); return "!error"; }
      if (actual[0] != "undefined") this.truth(module,args[0]);
      this.result.files[module].signatures[id] = "(" + actual[0] + ")=>boolean"; return "boolean";
    }
    if (callable.startsWith("!builtin:")) {
      const signatures: string[] = nativeBuiltinSignatures(callable.slice(9,callable.length)); let selected: string = ""; let score: number = -1; let ambiguous: boolean = false;
      for (const signature of signatures) {
        const params: string[] = functionParams(signature); if (params.length != actual.length) continue;
        let matches: boolean = true; let rank: number = 0;
        for (let a: number = 0; a < actual.length; a = a+1) { if (!this.compatible(actual[a],params[a])) matches = false; if (actual[a] == params[a] || actual[a] == memoryInner(params[a])) rank = rank+1; }
        if (matches && rank > score) { selected = signature; score = rank; ambiguous = false; }
        else if (matches && rank == score) ambiguous = true;
      }
      if (selected == "" || ambiguous) { this.report(module,id,ambiguous ? "Llamada ambigua al builtin" : "Ninguna firma del builtin compatible con los argumentos"); return "!error"; }
      const params: string[] = functionParams(selected);
      for (let a: number = 0; a < args.length; a = a+1) {
        const value: number = this.argumentValue(module,args[a]); this.result.files[module].argumentParameters[args[a]] = a;
        if (memoryMode(params[a]) == "ref") { if (this.kindOf(module,value) != NodeKind.IdentifierExpression) this.report(module,value,"Un argumento ref de builtin debe ser una variable mutable"); this.writableTarget(module,value,false); }
        this.requireType(module,value,actual[a],params[a]);
      }
      this.result.files[module].signatures[id] = selected; return functionReturn(selected);
    }
    let candidates: number[] = [];
    if (sid >= 0 && (this.binding.symbols[sid].module) >= 0 && callableBinding(this.binding.symbols[sid].kind)) candidates = this.binding.symbols[sid].declarations;
    // #411: sobrecargas al estilo TypeScript: las firmas sin cuerpo son la cara pública y la única con cuerpo, la implementación.
    let implementation: number = -1;
    if (candidates.length > 1 && sid >= 0) {
      let bodiless: number[] = []; let bodied: number[] = []; const owner: number = this.binding.symbols[sid].module;
      for (const candidate of candidates) {
        const declaration: rc<AstNode> = this.node(owner,candidate); let native: boolean = false;
        for (const edge of declaration.edges) if (edge.role == EdgeRole.Decorators && ["cpp_native","cpp_name","cppgen"].includes(this.attributeOf(owner,edge.node,AttributeKind.Name))) native = true;
        const body: number = bindingChild(declaration,EdgeRole.Body);
        if (declaration.kind == NodeKind.FunctionDeclaration && (body < 0 || this.attributeOf(owner,body,AttributeKind.Form) == "signature") && !native) bodiless.push(candidate); else bodied.push(candidate);
      }
      if (bodiless.length > 0 && bodied.length == 1) { implementation = bodied[0]; candidates = bodiless; }
      else if (bodiless.length > 0 && bodied.length > 1) { this.report(module,id,"Unas firmas de sobrecarga sin cuerpo necesitan una sola implementación"); return "!error"; }
    }
    if (candidates.length == 0) {
      for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) this.report(module,id,"Los argumentos de tipo requieren una función genérica declarada");
      if (functionClose(callable) < 0) { this.report(module,id,"El valor no es invocable: " + callable); return "!error"; }
      const parameters: string[] = functionParams(callable);
      const rest: number = restPosition(callable);
      // f(a) con f: (a: A, b?: B) => …: lo que falta es undefined.
      if (rest < 0 && args.length < parameters.length && !named) {
        let missing: boolean = true; for (let at: number = args.length; at < parameters.length; at = at + 1) if (genericBase(parameters[at]) != "Optional") missing = false; const empty: number = this.lookup(this.binding.files[module].nodeScopes[id],"undefined",false);
        if (missing && empty >= 0) {
          const own: rc<AstNode> = this.node(module,id); let edges: AstEdge[] = []; for (const edge of own.edges) edges.push(edge);
          for (let at: number = args.length; at < parameters.length; at = at + 1) { const none: number = this.addNode(module,NodeKind.IdentifierExpression,id,[new AstAttribute(AttributeKind.Name,"undefined")],[]); this.binding.files[module].valueTargets[none] = empty; edges.push(new AstEdge(EdgeRole.Args,none)); args.push(none); actual.push(this.expression(module,none,parameters[at])); }
          this.setNode(module,id,own.kind,own.attributes,edges);
        }
      }
      // (x: any, y?: any) => …: en el tipo no queda qué era opcional, y un any admite undefined.
      let least: number = parameters.length; if (this.dynamics) while (least > 0 && looseType(parameters[least-1])) least = least - 1;
      if ((rest < 0 && (args.length > parameters.length || args.length < least)) || (rest >= 0 && (args.length) < rest)) this.report(module,id,"Aridad incorrecta: esperaba " + numberToString(parameters.length));
      for (let i: number = 0; i < args.length; i = i + 1) {
        const p: number = rest >= 0 && i >= rest ? rest : i; if (p >= parameters.length) continue;
        const spread: boolean = this.kindOf(module,args[i]) == NodeKind.SpreadElement;
        if (spread && p != rest) this.report(module,args[i],"El spread dinámico requiere un parámetro rest");
        this.result.files[module].argumentParameters[args[i]] = p;
        if (memoryMode(argumentType(parameters[p],spread)) == "ref") this.mutableArgument(module,this.argumentValue(module,args[i]),actual[i]);
        this.requireType(module,this.argumentValue(module,args[i]),actual[i],argumentType(parameters[p],spread));
      }
      this.result.files[module].signatures[id] = callable; return functionReturn(callable);
    }
    const ownerModule: number = this.binding.symbols[sid].module; let selected: number = -1; let selectedType: string = "!error"; let selectedPositions: number[] = []; let selectedScore: number = -100000; let ambiguous: boolean = false;
    for (const candidate of candidates) {
      const declaration: rc<AstNode> = this.node(ownerModule,candidate); const signature: string = this.returnsReceiver(ownerModule,candidate,this.instantiateMember(receiver,this.signature(ownerModule,candidate)),n.kind == NodeKind.MemberCallExpression && n.get(AttributeKind.Method).startsWith("$super.") ? this.result.files[module].types[bindingChild(n,EdgeRole.Object)] : receiver);
      let parameters: string[] = functionParams(signature); let returns: string = functionReturn(signature);
      let positions: number[] = [];
      for (let at: number = 0; at < args.length; at = at + 1) positions.push(this.argumentPosition(ownerModule,candidate,module,args[at],at));
      let pack: boolean = false; for (const edge of declaration.edges) if (edge.role == EdgeRole.TypeParameters && this.attributeOf(ownerModule,edge.node,AttributeKind.Variadic) == "true") pack = true;
      if (pack) {
        const instantiated: string = this.packSignature(module,id,ownerModule,candidate,args,actual,positions,expected);
        if (instantiated != "") {
          let score: number = -1; const patterns: string[] = functionParams(signature); const rest: number = restPosition(signature); let tokens: string[] = [];
          for (const edge of declaration.edges) if (edge.role == EdgeRole.TypeParameters) tokens.push("@"+numberToString(this.binding.files[ownerModule].declarations[edge.node]));
          for (let a: number = 0; a < args.length; a = a+1) { const p: number = positions[a]; score = score+(p == rest ? 1 : tokens.includes(patterns[p]) ? 2 : 4); }
          if (score > selectedScore) { selected = candidate; selectedScore = score; ambiguous = false; selectedType = functionReturn(instantiated); selectedPositions = positions; this.result.files[module].signatures[id] = instantiated; }
          else if (score == selectedScore) ambiguous = true;
        }
        continue;
      }
      let genericNames: string[] = []; let genericValues: string[] = []; let genericNodes: number[] = [];
      for (const edge of declaration.edges) if (edge.role == EdgeRole.TypeParameters) { genericNames.push("@" + numberToString(this.binding.files[ownerModule].declarations[edge.node])); genericValues.push(""); genericNodes.push(edge.node); }
      let explicitTypes: string[] = []; for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) explicitTypes.push(this.annotation(module,id,attr.value));
      let matches: boolean = explicitTypes.length <= genericNames.length;
      for (let g: number = 0; g < genericNames.length; g = g + 1) {
        if (g < explicitTypes.length) genericValues[g] = explicitTypes[g];
        else for (let a: number = 0; a < actual.length; a = a + 1) {
          const p: number = positions[a]; if (p < 0 || p >= parameters.length) continue;
          const pattern: string = argumentType(parameters[p],this.kindOf(module,args[a]) == NodeKind.SpreadElement);
          let inferred: string = this.inferToken(pattern,actual[a],genericNames[g]);
          if (memoryMode(pattern) == "ref" && memoryMode(actual[a]) != "ref") {
            inferred = this.inferToken(memoryInner(pattern),memoryValue(actual[a]),genericNames[g]);
          }
          if (pattern == genericNames[g]) inferred = actual[a];
          else if (pattern == genericNames[g] + "[]" && actual[a].endsWith("[]")) inferred = semanticElement(actual[a]);
          else if (genericBase(pattern) == "Optional" && genericArguments(pattern)[0] == genericNames[g]) {
            if (genericBase(actual[a]) == "Optional") inferred = genericArguments(actual[a])[0]; else if (this.optionalParameter(ownerModule,candidate,p)) inferred = actual[a];
          }
          if (inferred != "") { if (genericValues[g] != "" && genericValues[g] != inferred) matches = false; genericValues[g] = inferred; }
        }
        if (genericValues[g] == "" && expected != "") genericValues[g] = this.inferToken(returns,expected,genericNames[g]);
        const parameter: rc<AstNode> = this.node(ownerModule,genericNodes[g]);
        if (genericValues[g] == "" && parameter.get(AttributeKind.Default) == "JsonValue" && this.graph.modules[module].anyValues) genericValues[g] = "any";
        if (genericValues[g] == "" && parameter.get(AttributeKind.Default) != "") {
          genericValues[g] = replaceTypesSimultaneous(this.annotation(ownerModule,genericNodes[g],parameter.get(AttributeKind.Default)), genericNames.slice(0, g), genericValues.slice(0, g));
        }
        // JSON.parse(texto) sin un tipo que lo diga.
        if (genericValues[g] == "" && this.graph.modules[module].anyValues && signature.indexOf(genericNames[g],0) >= 0 && functionParams(signature).join(",").indexOf(genericNames[g],0) < 0) genericValues[g] = "any";
        if (genericValues[g] == "") matches = false;
        if (parameter.get(AttributeKind.Constraint) != "" && genericValues[g] != "") {
          const constraint: string = replaceTypesSimultaneous(this.instantiateMember(receiver,this.annotation(ownerModule,genericNodes[g],parameter.get(AttributeKind.Constraint))), genericNames.slice(0, g + 1), genericValues.slice(0, g + 1));
          if (!this.compatible(genericValues[g],this.settleKeys(constraint))) matches = false;
        }
      }
      if (genericNames.length > 0) {
        for (let p: number = 0; p < parameters.length; p = p + 1) parameters[p] = replaceTypesSimultaneous(parameters[p],genericNames,genericValues);
        returns = replaceTypesSimultaneous(returns,genericNames,genericValues);
      }
      for (let p: number = 0; p < parameters.length; p = p + 1) parameters[p] = this.settleKeys(parameters[p]); returns = this.settleKeys(returns);
      let required: number = 0; let count: number = 0;
      for (const edge of declaration.edges) if (edge.role == EdgeRole.Params) {
        const param: rc<AstNode> = this.node(ownerModule,edge.node);
        if (param.get(AttributeKind.Variadic) != "true" && param.get(AttributeKind.Optional) != "true" && bindingChild(param,EdgeRole.DefaultValue) < 0 && !positions.includes(count)) matches = false;

        count = count + 1;
      }
      const rest: number = restPosition(signature);
      if (rest < 0 && args.length > parameters.length) matches = false;
      let used: number[] = [];
      // f(x) con x: T | undefined y un parámetro con valor por defecto: si falta, vale el de por defecto (lo decide el código generado).
      let given: string[] = []; for (const item of actual) given.push(item);
      if (this.sharing) { let nodes: number[] = []; for (const edge of declaration.edges) if (edge.role == EdgeRole.Params) nodes.push(edge.node); for (let a: number = 0; a < given.length; a = a + 1) { const p: number = positions[a]; if (p >= 0 && p < nodes.length && p < parameters.length && genericBase(given[a]) == "Optional" && genericBase(parameters[p]) != "Optional" && this.childOf(ownerModule,nodes[p],EdgeRole.DefaultValue) >= 0) given[a] = genericArguments(given[a])[0]; } }
      for (let a: number = 0; a < actual.length; a = a + 1) {
        const p: number = positions[a]; if (p < 0 || p >= parameters.length || (used.includes(p) && p != rest)) { matches = false; continue; } used.push(p);
        const spread: boolean = this.kindOf(module,args[a]) == NodeKind.SpreadElement;
        if ((spread && p != rest) || (p == rest && this.kindOf(module,args[a]) == NodeKind.NamedArgumentExpression)) matches = false;
        const parameter: string = argumentType(parameters[p],spread);
        const target: string = this.optionalParameter(ownerModule,candidate,p) && genericBase(parameter) == "Optional" && genericBase(actual[a]) != "Optional" && actual[a] != "undefined" ? genericArguments(parameter)[0] : parameter;
        const argNode: number = this.argumentValue(module,args[a]);
        if (candidates.length > 1 && (this.otherLiteral(module,argNode,target) || this.unknownField(module,argNode,target))) matches = false;
        const literalArgOk: boolean = candidates.length > 1 ? this.literalMatchesNode(module,argNode,given[a],target) : this.literalKindMatchesNode(module,argNode,given[a],target);
        if (!this.compatible(given[a],target) && !literalArgOk && !((ownedType(target) || sharedType(target)) && actual[a] == memoryInner(target) && this.kindOf(module,argNode) == NodeKind.NewExpression) && !this.freshShared(module,argNode,actual[a],target) && !(memoryMode(target) == "constRef" && actual[a] == "number" && numericType(memoryInner(target)) && this.numberLiteral(module,argNode))) matches = false;
      }
      if (matches) {
        let score: number = rest >= 0 ? -1 : 0; const patterns: string[] = functionParams(signature);
        for (let a: number = 0; a < args.length; a = a+1) { const p: number = positions[a]; const pattern: string = argumentType(patterns[p],this.kindOf(module,args[a]) == NodeKind.SpreadElement); score = score+(genericNames.includes(pattern) ? 2 : 4); }
        if (score > selectedScore) { selected = candidate; selectedScore = score; ambiguous = false; selectedType = returns; selectedPositions = positions; this.result.files[module].signatures[id] = "(" + parameters.join(",") + ")=>" + returns; if (genericValues.length > 0) this.result.files[module].typeArgs.set(id,genericValues); }
        else if (score == selectedScore) { let loose: boolean = false; if (this.dynamics) for (const value of actual) if (dynamicType(memoryValue(value))) loose = true; ambiguous = !loose; }
      }
    }
    if (ambiguous) { this.report(module,id,"Llamada ambigua entre sobrecargas"); return "!error"; }
    if (selected < 0 && !(candidates.length == 1 && this.explainCall(module,id,ownerModule,candidates[0],args,actual))) this.report(module,id,"Ninguna firma compatible con los argumentos" + this.signatureList(ownerModule,candidates));
    // La llamada va a la implementación con su firma (los argumentos y el retorno se convierten).
    if (implementation >= 0 && selected >= 0) { selected = implementation; this.result.files[module].signatures[id] = this.instantiateMember(receiver,this.signature(ownerModule,implementation)); }
    this.result.files[module].selected[id] = selected;
    if (selected >= 0 && borrowedType(selectedType)) this.report(module,id,"E4203: una instancia genérica no puede retornar un préstamo sin contrato de lifetime");
    if (selected >= 0) {
      this.result.files[module].selectedModules[id] = ownerModule;
      const parameters: string[] = functionParams(this.result.files[module].signatures[id]);
      for (let a: number = 0; a < args.length; a = a + 1) {
        const p: number = selectedPositions[a]; this.result.files[module].argumentParameters[args[a]] = p;
        const value: number = this.argumentValue(module,args[a]);
        const wrap: boolean = this.optionalParameter(ownerModule,selected,p) && genericBase(parameters[p]) == "Optional" && genericBase(actual[a]) != "Optional" && actual[a] != "undefined";
        const rest: number = restPosition(this.result.files[module].signatures[id]);
        if (p == rest && genericBase(parameters[p].slice(3,parameters[p].length)) == "pack") {
          const wanted: string[] = genericArguments(parameters[p].slice(3,parameters[p].length)); let offset: number = 0;
          for (let previous: number = 0; previous < a; previous = previous + 1) if (selectedPositions[previous] == rest) offset = offset + (genericBase(actual[previous]) == "pack" ? genericArguments(actual[previous]).length : semanticTuple(actual[previous]) && this.kindOf(module,args[previous]) == NodeKind.SpreadElement ? splitTypes(actual[previous].slice(1,actual[previous].length-1),",").length : 1);
          this.result.files[module].argumentElements[args[a]] = offset;
          if (genericBase(actual[a]) != "pack" && this.kindOf(module,args[a]) != NodeKind.SpreadElement && offset < wanted.length) this.requireType(module,value,actual[a],wanted[offset]);
        } else {
          const target: string = wrap ? genericArguments(parameters[p])[0] : argumentType(parameters[p],this.kindOf(module,args[a]) == NodeKind.SpreadElement);
          if (memoryMode(target) == "ref") this.mutableArgument(module,value,actual[a]);
          if (this.sharing && genericBase(actual[a]) == "Optional" && genericBase(target) != "Optional" && this.defaulted(ownerModule,selected,p) && this.compatible(genericArguments(actual[a])[0],target)) continue;
          this.requireType(module,value,memoryMode(target) == "constRef" ? this.lentLiteral(module,value,actual[a],memoryInner(target)) : actual[a],target);
        }
        if (wrap) this.result.files[module].conversions[value] = parameters[p];
      }
    }
    if (selected >= 0) for (const edge of this.node(ownerModule,selected).edges) if (edge.role == EdgeRole.Decorators && this.attributeOf(ownerModule,edge.node,AttributeKind.Name) == "cppgen") {
      const parent: number = this.binding.files[module].parents[id];
      if (parent < 0 || this.kindOf(module,parent) != NodeKind.ExpressionStatement) this.report(module,id,"Un escape @cppgen requiere una sentencia opaca; no declara un valor runtime");
      const parameters: string[] = functionParams(this.result.files[module].signatures[id]); this.result.files[module].signatures[id] = "("+parameters.join(",")+")=>void"; return "void";
    }
    return selectedType;
  }
  integerLiteral(module: number, id: number): boolean {
    if (id < 0) return false; let n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.UnaryExpression && ["-","+"].includes(n.get(AttributeKind.Operator))) n = this.node(module,bindingChild(n,EdgeRole.Operand));
    return n.kind == NodeKind.LiteralExpression && n.get(AttributeKind.LiteralType) == "number" && nativeIntegerText(n.get(AttributeKind.Raw)) != "";
  }
  numberLiteral(module: number, id: number): boolean {
    if (id < 0) return false; let n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.UnaryExpression && ["-","+"].includes(n.get(AttributeKind.Operator))) n = this.node(module,bindingChild(n,EdgeRole.Operand));
    return n.kind == NodeKind.LiteralExpression && n.get(AttributeKind.LiteralType) == "number";
  }
  // Un constRef<u8> presta un u8: un literal pasado directamente se construye ya con ese
  // tipo, porque un préstamo no convierte (estatic_ts#507). i64/u64 ya lo hacen solos.
  lentLiteral(module: number, id: number, actual: string, lent: string): string {
    if (lent == "" || lent == actual || actual != "number" || !numericType(lent) || !this.numberLiteral(module,id)) return actual;
    this.literalRange(module,id,lent);
    if (lent != "f32" && lent != "f64" && this.integerLiteral(module,id)) {
      const n: rc<AstNode> = this.node(module,id); const unary: boolean = n.kind == NodeKind.UnaryExpression;
      const raw: string = unary ? this.attributeOf(module,bindingChild(n,EdgeRole.Operand),AttributeKind.Raw) : n.get(AttributeKind.Raw);
      const exact: string = nativeInteger64(raw,unary && n.get(AttributeKind.Operator) == "-","i64"); if (exact != "") this.result.files[module].exactIntegers[id] = exact;
    }
    if (this.kindOf(module,id) == NodeKind.UnaryExpression) this.result.files[module].types[bindingChild(this.node(module,id),EdgeRole.Operand)] = lent;
    this.result.files[module].types[id] = lent; return lent;
  }
  // c.valor con `get valor()` es la llamada a ese método, y c.valor = v la de `set valor(v)`. El IR repite el cambio.
  // r[k] de un Record, que se lee como V | undefined.
  absentEntry(module: number, target: number, valueType: string): boolean {
    if (genericBase(valueType) == "Optional" && this.kindOf(module,target) == NodeKind.MemberExpression && this.definite.has(this.attributeOf(module,target,AttributeKind.Member))) return true;
    if (this.kindOf(module,target) != NodeKind.IndexExpression || genericBase(valueType) != "Optional") return false; const holder: string = memoryValue(this.expression(module,this.childOf(module,target,EdgeRole.Object),""));
    if (genericBase(holder) == "Map") return genericBase(genericArguments(holder)[1]) != "Optional"; return this.nominalSymbol(holder) >= 0 && this.memberSymbol(holder,"#resto") >= 0;
  }
  // Una variable o un campo T | undefined del que ya se sabe que tiene valor.
  storedOptional(module: number, target: number): boolean {
    let sid: number = -1; if (this.kindOf(module,target) == NodeKind.IdentifierExpression) sid = this.reference(module,target); else if (this.kindOf(module,target) == NodeKind.MemberExpression) sid = this.result.files[module].members[target];
    return sid >= 0 && genericBase(memoryValue(this.symbolType(sid,module,target))) == "Optional" && genericBase(memoryValue(this.result.files[module].types[target])) != "Optional";
  }
  accessor(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const reads: boolean = n.kind == NodeKind.MemberExpression;
    const target: number = reads ? id : bindingChild(n,EdgeRole.Target); if (target < 0 || this.kindOf(module,target) != NodeKind.MemberExpression) return;
    const name: string = this.attributeOf(module,target,AttributeKind.Member); if (!this.accessors.has(name)) return;
    const object: number = this.childOf(module,target,EdgeRole.Object); const owner: string = this.expression(module,object,"");
    const wanted: string = (reads ? "get " : "set ") + name; const found: number = this.memberSymbol(owner,wanted);
    if (reads) { if (found >= 0) { if (n.get(AttributeKind.Optional) == "true") this.report(module,id,"'" + name + "' es un get: compruébalo antes en vez de usar ?."); rewriteOperatorCall(this.graph,module,id,wanted,object,[]); } return; }
    if (found < 0) { if (this.memberSymbol(owner,"get " + name) >= 0) this.report(module,id,"'" + name + "' solo se puede leer: la clase tiene get " + name + "() pero no set " + name + "(valor)"); return; }
    if (n.kind != NodeKind.AssignmentExpression && this.memberSymbol(owner,"get " + name) >= 0 && this.expand(module,id,false)) { if (this.kindOf(module,id) == NodeKind.AssignmentExpression) this.accessor(module,id); return; }
    if (n.kind != NodeKind.AssignmentExpression) { this.report(module,id,"'" + name + "' tiene get y set: escribe la asignación entera\nayuda: objeto." + name + " = objeto." + name + " + …"); return; }
    rewriteOperatorCall(this.graph,module,id,wanted,object,[bindingChild(n,EdgeRole.Value)]);
  }
  expression(module: number, id: number, expected: string): string {
    if (id < 0) return "void";
    if (this.depth < 16 && this.result.files[module].states[id] == 0) {
      let spine: number[] = [];
      let cur: number = id;
      while (cur >= 0 && this.result.files[module].states[cur] == 0 && spine.length < 4096) {
        const k: NodeKind = this.kindOf(module, cur);
        if (k == NodeKind.BinaryExpression) { spine.push(cur); cur = this.childOf(module, cur, EdgeRole.Left); }
        else if (k == NodeKind.MemberCallExpression || k == NodeKind.MemberExpression) { spine.push(cur); cur = this.childOf(module, cur, EdgeRole.Object); }
        else if (k == NodeKind.CallExpression && this.childOf(module, cur, EdgeRole.Expression) >= 0) { spine.push(cur); cur = this.childOf(module, cur, EdgeRole.Expression); }
        else break;
      }
      if (spine.length > 32) {
        const intHint: string = expected == "i64" || expected == "u64" ? expected : "";
        for (let i: number = spine.length - 1; i >= 1; i = i - 1) {
          const nid: number = spine[i];
          if (this.result.files[module].states[nid] == 0) {
            this.expression(module, nid, this.kindOf(module, nid) == NodeKind.BinaryExpression ? intHint : "");
          }
        }
      }
    }
    if ((this.depth) > 128) { this.report(module,id,"Límite de inferencia excedido"); return "!error"; }
    const lent: string = memoryMode(expected) == "constRef" ? memoryInner(expected) : ""; expected = this.literalContext(module,id,expected);
    if (this.result.files[module].states[id] == 2) {
      if ((expected == "i64" || expected == "u64") && this.integerLiteral(module,id)) { this.literalRange(module,id,expected); this.result.files[module].types[id] = expected; }
      if (lent != "") return this.lentLiteral(module,id,this.result.files[module].types[id],lent);
      return this.result.files[module].types[id];
    }
    if (this.result.files[module].states[id] == 1) { this.report(module,id,"Inferencia circular; añade una anotación de tipo"); return "!error"; }
    this.result.files[module].states[id] = 1; this.depth = this.depth + 1; const outerSharing: boolean = this.sharing; const outerNodeVariance: boolean = this.nodeVariance; this.sharing = this.graph.modules[module].refObjects; this.nodeVariance = this.graph.modules[module].nodeMode;
    if (this.accessors.size > 0 && [NodeKind.MemberExpression,NodeKind.AssignmentExpression,NodeKind.CompoundAssignmentExpression,NodeKind.UpdateExpression].includes(this.kindOf(module,id))) this.accessor(module,id);
    if (this.definite.size > 0) this.definiteField(module,id); if (this.iterates) this.iteratedParts(module,id); if (this.converts) this.convertedParts(module,id); if (this.kindOf(module,id) == NodeKind.TemplateLiteralExpression) this.writtenUnions(module,id); if ([NodeKind.MemberCallExpression,NodeKind.MemberExpression].includes(this.kindOf(module,id))) this.objectHelper(module,id);
    let valueType: string = this.dispatchExpression(module,id,this.throwers.length() > 0 && genericBase(expected) == "Result" && this.settles(module,id) ? "" : expected);
    if (this.throwers.length() > 0 && this.settles(module,id)) valueType = this.settle(module,id,valueType); if (lent != "") valueType = this.lentLiteral(module,id,valueType,lent);
    if (this.dynamics && dynamicType(valueType)) valueType = this.plainDynamic(module,id,valueType);
    if (this.dynamics && this.kindOf(module,id) == NodeKind.IndexExpression && dynamicType(valueType)) { const narrowed: string = this.narrowedPath(module,id); if (narrowed != "") valueType = narrowed; }
    if (this.kindOf(module,id) == NodeKind.MemberExpression && ((this.dynamics && dynamicType(valueType)) || genericBase(memoryValue(valueType)) == "Optional" || splitTypes(memoryValue(valueType),"|").length > 1 || this.unionType(valueType))) { const narrowed: string = this.narrowedPath(module,id); if (narrowed != "") valueType = narrowed; }
    const last: NodeKind = this.kindOf(module,id);
    if (last == NodeKind.CallExpression || last == NodeKind.MemberCallExpression || last == NodeKind.NewExpression) this.forgetCalled(module,id);
    this.sharing = outerSharing; this.nodeVariance = outerNodeVariance; this.depth = this.depth - 1; this.result.files[module].types[id] = valueType; this.result.files[module].states[id] = 2;
    if (this.deducing.length > 0) { this.journalModules.push(module); this.journalNodes.push(id); } return valueType;
  }
  // Frontera entre modos (#533): lo que puede lanzar llega como Result<T, Error> al código sin excepciones.
  settles(module: number, id: number): boolean {
    const kind: NodeKind = this.kindOf(module,id); if (this.graph.modules[module].exceptions || ![NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression].includes(kind)) return false;
    return this.throwers.reaches(module,id,this.result.files[module].selectedModules[id],this.result.files[module].selected[id]);
  }
  settle(module: number, id: number, valueType: string): string {
    if (valueType.startsWith("!") || valueType == "never") return valueType;
    if (borrowedType(valueType)) { this.report(module,id,"E4503: Esta función puede lanzar y devuelve una referencia: no cabe en un Result<T, Error>"); return "!error"; }
    this.result.files[module].settled.set(id,valueType); const waits: boolean = genericBase(valueType) == "Promise"; const value: string = waits ? genericArguments(valueType)[0] : valueType;
    const result: string = "Result<" + (value == "void" ? "boolean" : value) + "," + this.annotation(module,id,"Error") + ">"; return waits ? "Promise<" + result + ">" : result;
  }
  // Identificadores y literales son la mayoría: no pasan por expressionInner, cuyo
  // marco es enorme.
  dispatchExpression(module: number, id: number, expected: string): string {
    const kind: NodeKind = this.kindOf(module,id);
    if (kind == NodeKind.IdentifierExpression) return this.identifierExpression(module,id,expected);
    if (kind == NodeKind.LiteralExpression) return this.attributeOf(module,id,AttributeKind.Form) == "caught" ? this.annotation(module,id,"Error") : this.literalExpression(module,id,expected);
    return this.expressionInner(module,id,expected);
  }
  literalExpression(module: number, id: number, expected: string): string {
    const n: rc<AstNode> = this.node(module,id);
    if (n.get(AttributeKind.LiteralType) == "number") {
      const context: string = expected == "i64" || expected == "u64" ? expected : "number";
      this.literalRange(module,id,context); return context;
    } return n.get(AttributeKind.LiteralType);
  }
  identifierExpression(module: number, id: number, expected: string): string {
    const sid: number = this.reference(module,id);
    if (sid >= 0) {
      const s: rc<BindingSymbol> = this.binding.symbols[sid];
      if (s.module >= 0 && s.kind == "FunctionDeclaration" && s.declarations.length == 1 && this.genericParameters(sid).length > 0) { this.report(module,id,"Una función genérica requiere una llamada; usa un arrow para fijar sus argumentos de tipo"); return "!error"; }
      if (s.module >= 0 && s.kind == "FunctionDeclaration") for (const edge of this.node(s.module,s.node).edges) if (edge.role == EdgeRole.Decorators && this.attributeOf(s.module,edge.node,AttributeKind.Name) == "cppgen") this.report(module,id,"Un escape @cppgen requiere una llamada directa como sentencia opaca");
      if ((s.module) < 0 && numericType(s.name)) { this.report(module,id,"Un cast numérico requiere una llamada directa"); return "!error"; }
      if (s.declarations.length > 1) {
        if (functionClose(expected) < 0) { this.report(module,id,"Una sobrecarga como valor requiere una firma contextual"); return "!error"; }
        let selected: number = -1; let score: number = 0; let valueType: string = "!error"; let ambiguous: boolean = false;
        for (const candidate of s.declarations) {
          const signature: string = this.signature(s.module,candidate); const candidateScore: number = signature == expected ? 2 : this.compatible(signature,expected) ? 1 : 0;
          if (candidateScore > score) { selected = candidate; score = candidateScore; valueType = signature; ambiguous = false; }
          else if (candidateScore > 0 && candidateScore == score) ambiguous = true;
        }
        if (selected < 0 || ambiguous) { this.report(module,id,ambiguous ? "Sobrecarga como valor ambigua" : "Ninguna sobrecarga compatible con la firma contextual"); return "!error"; }
        this.result.files[module].selected[id] = selected; this.result.files[module].selectedModules[id] = s.module; this.result.files[module].signatures[id] = valueType;
        return valueType;
      }
      if (s.kind == "ClassDeclaration") {
        const parent: number = this.binding.files[module].parents[id]; let staticReceiver: boolean = false;
        if (parent >= 0) { const p: rc<AstNode> = this.node(module,parent); staticReceiver = (p.kind == NodeKind.MemberExpression || p.kind == NodeKind.MemberCallExpression) && bindingChild(p,EdgeRole.Object) == id; }
        if (!staticReceiver) this.report(module,id,"Una clase requiere new o un miembro estático");
      }
    }
    let valueType: string = this.flowType(sid,module,id);
    // A un ref<A | B> se le presta la variable entera, aunque aquí se sepa que tiene un A.
    if (memoryMode(expected) == "ref" && valueType != memoryInner(expected) && this.symbolType(sid,module,id) == memoryInner(expected)) valueType = memoryInner(expected);
    if (genericBase(valueType) == "pack") {
      let parent: number = this.binding.files[module].parents[id];
      if (parent >= 0 && this.kindOf(module,parent) == NodeKind.SpreadElement) parent = this.binding.files[module].parents[parent];
      if (parent < 0 || ![NodeKind.CallExpression,NodeKind.MemberCallExpression].includes(this.kindOf(module,parent))) this.report(module,id,"Un pack sólo puede expandirse como argumento de llamada");
    }
    return valueType;
  }
  expressionInner(module: number, id: number, expected: string): string {
    const n: rc<AstNode> = this.node(module,id); const kind: NodeKind = n.kind;
    if (this.dynamics) { const found: string = this.dynamicExpression(module,id,expected); if (found != "") return found; }
    // El contexto de un literal o un new es el objeto, no cómo se guarda.
    // Donde se espera T | Record<string, V>, un literal que no es un T es el Record; y una lista, la alternativa que es una lista.
    if (this.sharing && [NodeKind.ObjectLiteralExpression,NodeKind.ArrayLiteralExpression].includes(kind) && functionClose(expected) < 0) {
      const wide: string = genericBase(memoryValue(expected)) == "Optional" ? genericArguments(memoryValue(expected))[0] : memoryValue(expected); const sides: string[] = splitTypes(wide,"|"); let fitting: string[] = []; let objects: number = 0;
      if (sides.length > 1) { for (const side of sides) { const value: string = memoryValue(side); if (kind == NodeKind.ArrayLiteralExpression ? value.endsWith("[]") || semanticTuple(value) : genericBase(value) == "Map") fitting.push(side); else if (this.nominalSymbol(value) >= 0) objects = objects + 1; } if (fitting.length == 1 && (objects == 0 || kind == NodeKind.ArrayLiteralExpression)) expected = fitting[0]; }
    }
    if ([NodeKind.ArrayLiteralExpression,NodeKind.ObjectLiteralExpression,NodeKind.NewExpression].includes(kind)) {
      if (genericBase(expected) == "Optional" && sharedType(genericArguments(expected)[0])) expected = genericArguments(expected)[0];
      if (sharedType(expected)) expected = memoryInner(expected);
    }
    if (kind == NodeKind.AwaitExpression) {
      this.awaitContext(module,id);
      const value: number = bindingChild(n,EdgeRole.Operand); const input: string = this.expression(module,value,"");
      if (genericBase(input) != "Promise") { this.report(module,value,"await requiere Promise<T>"); return "!error"; }
      this.forgetCalled(module,-1);
      return genericArguments(input)[0];
    }
    if (kind == NodeKind.NamedArgumentExpression) return this.expression(module,bindingChild(n,EdgeRole.Value),expected);
    // ...x con x un generador, un Set, un Map o un string: el array de sus valores.
    if (kind == NodeKind.SpreadElement) { const spread: string = this.expression(module,bindingChild(n,EdgeRole.Expression),expected); const listed: string = this.iterableArray(memoryValue(spread)); return listed == "" ? spread : listed; }
    // #410: llamada al valor de una expresión (f()(), lista[0]()).
    if (kind == NodeKind.CallExpression && n.get(AttributeKind.Callee) == "") {
      const callee: number = bindingChild(n,EdgeRole.Expression); let callable: string = memoryValue(this.expression(module,callee,"")); const optional: boolean = n.get(AttributeKind.Optional) == "true";
      if (genericBase(callable) == "Optional") {
        if (!optional) { this.report(module,callee,"La función puede no estar: es de tipo '" + this.displayType(callable) + "'\nayuda: comprueba antes que existe o llama con ?.(…)"); return "!error"; }
        callable = genericArguments(callable)[0]; const returned: string = this.call(module,id,callable,-1,"",expected); return returned == "void" || returned == "!error" ? returned : this.optionalOf(returned);
      }
      if (callable == "!error") return callable;
      if (functionClose(callable) < 0) { this.report(module,callee,"No se puede llamar a un valor de tipo '" + this.displayType(callable) + "': no es una función"); return "!error"; }
      return this.call(module,id,callable,-1,"",expected);
    }
    if (kind == NodeKind.CallExpression) {
      const sid: number = this.reference(module,id);
      const metaName: string = metaIntrinsicName(this.graph,this.binding,sid);
      if (metaName != "") return this.checkMetaCall(module,id,metaName,expected);
      const called: string = this.runtimeNumber(sid) ? this.call(module,id,"!Number",-1,"",expected) : this.call(module,id,this.flowType(sid,module,id),sid,"",expected);
      this.jsonConstant(module,id,this.result.files[module].selectedModules[id]); return called;
    }
    if (kind == NodeKind.GenericIdentifierExpression) {
      let args: string[] = []; for (const a of n.attributes) if (a.name == AttributeKind.TypeArgument) args.push(a.value);
      const text: string = this.annotation(module,id,n.get(AttributeKind.Name) + "<" + args.join(",") + ">");
      const sid: number = this.nominalSymbol(text);
      if (sid < 0 || !["ClassDeclaration","UnionDeclaration"].includes(this.binding.symbols[sid].kind)) { this.report(module,id,"El identificador genérico requiere una clase o unión"); return "!error"; }
      return "class:" + text;
    }
    if (kind == NodeKind.MemberCallExpression && this.hierarchy && n.get(AttributeKind.Method).startsWith("$super.")) return this.superCall(module,id,expected);
    if (kind == NodeKind.MemberExpression || kind == NodeKind.MemberCallExpression) {
      const object: number = bindingChild(n,EdgeRole.Object); const bound: number = this.reference(module,id);
      if (kind == NodeKind.MemberCallExpression && bound >= 0) {
        const metaName: string = metaIntrinsicName(this.graph,this.binding,bound);
        if (metaName != "") {
          this.result.files[module].types[object] = "namespace";
          this.result.files[module].states[object] = 2;
          return this.checkMetaCall(module,id,metaName,expected);
        }
      }
      // Alias estilo TypeScript: fn.name para funciones conocidas en compilación (#449).
      if (kind == NodeKind.MemberExpression && bound < 0 && n.get(AttributeKind.Member) == "name" && this.kindOf(module,object) == NodeKind.IdentifierExpression) {
        const fnSid: number = this.origin(this.reference(module,object));
        if (fnSid >= 0 && this.binding.symbols[fnSid].kind == "FunctionDeclaration" && this.binding.symbols[fnSid].module >= 0) {
          let meta = new MetaNode("string"); meta.text = this.binding.symbols[fnSid].name;
          setMetaNode(this.result.files[module],id,meta);
          return "string";
        }
      }
      let receiver: string = "namespace";
      if (bound < 0) receiver = this.expression(module,object,"");
      else { this.result.files[module].types[object] = "namespace"; this.result.files[module].states[object] = 2; }
      const called: string = n.get(AttributeKind.Method);
      if (bound < 0 && (n.get(AttributeKind.Optional) == "true" || (["isPresent","value","valueOr","take","orElse"].includes(called) && this.memberSymbol(receiver,called) < 0))) receiver = this.optionalOperand(module,object,receiver);
      if (n.get(AttributeKind.Optional) == "true") {
        const parts: string[] = genericArguments(receiver); const loose: boolean = this.dynamics && looseType(memoryValue(receiver)); if (loose) parts.push(memoryValue(receiver));
        if ((genericBase(receiver) != "Optional" && !loose) || parts.length != 1) { this.report(module,id,"El acceso opcional requiere Optional<T>"); return "!error"; }
        receiver = parts[0];
      }
      this.result.files[module].receivers[id] = receiver;
      let valueType: string = this.member(module,id,receiver,kind == NodeKind.MemberExpression ? n.get(AttributeKind.Member) : n.get(AttributeKind.Method));
      // o.cb(x) con cb opcional: hace falta haberlo comprobado antes.
      if (kind == NodeKind.MemberCallExpression && genericBase(valueType) == "Optional" && functionClose(genericArguments(valueType)[0]) >= 0) {
        const route: string = this.accessPath(module,object); let present: boolean = false;
        if (route != "") { const sid: number = this.pathSymbol(route + "." + n.get(AttributeKind.Method),this.ownedRoot(module,object)); for (let at: number = 0; at < this.narrowedSymbols.length; at = at + 1) if (this.narrowedSymbols[at] == sid) present = true; }
        if (!present) { this.report(module,id,"'" + n.get(AttributeKind.Method) + "' puede no estar\nayuda: comprueba antes que existe o llama con ?.(…)"); return "!error"; }
        valueType = genericArguments(valueType)[0];
      }
      if (!this.sharing && this.generatorMethod(module,id)) this.generatorReceiver(module,id,kind == NodeKind.MemberCallExpression);
      else if (!this.sharing && this.asyncInstanceMethod(module,id)) {
        // #297: la tarea guarda `this` prestado, así que solo puede vivir mientras quien llama espera.
        const parent: number = this.binding.files[module].parents[id];
        const returned: boolean = parent >= 0 && this.childOf(module,parent,EdgeRole.Operand) >= 0 && (this.childOf(module,parent,EdgeRole.Value) == id || this.childOf(module,parent,EdgeRole.Body) == id);
        if (kind == NodeKind.MemberExpression || parent < 0 || (this.kindOf(module,parent) != NodeKind.AwaitExpression && !returned)) this.report(module,id,"E4204: un método async de instancia guarda 'this' prestado y hay que esperarlo en la misma expresión\nayuda: escribe 'await objeto." + (kind == NodeKind.MemberExpression ? n.get(AttributeKind.Member) : n.get(AttributeKind.Method)) + "(...)', o usa un método 'static async' que reciba lo que necesita");
      }
      if (kind == NodeKind.MemberExpression) {
        if (n.get(AttributeKind.Optional) == "true") {
          if (this.transferType(valueType)) this.report(module,id,"E4101: el acceso opcional no puede copiar un campo con ownership");
          this.result.files[module].signatures[id] = "()=>" + valueType;
          return this.optionalOf(valueType);
        }
        return valueType;
      }
      if (["Optional","Result","Map"].includes(genericBase(memoryValue(receiver))) && ["value","valueOr","get"].includes(n.get(AttributeKind.Method)) && this.transferType(functionReturn(valueType))) {
        const receiverNode: rc<AstNode> = this.node(module,object); let consumed: boolean = receiverNode.kind == NodeKind.NewExpression || receiverNode.kind == NodeKind.ArrayLiteralExpression;
        if (receiverNode.kind == NodeKind.CallExpression) { const target: number = this.reference(module,object); consumed = target >= 0 && this.binding.symbols[target].name == "move" && (this.binding.symbols[target].module) < 0; }
        if (!consumed) this.report(module,id,"E4101: extraer un payload con ownership requiere consumir el contenedor con move");
      }
      if (memoryValue(receiver).endsWith("[]") && this.transferType(memoryValue(receiver)) && ["slice","concat","filter","find","sort"].includes(n.get(AttributeKind.Method))) {
        const receiverNode: rc<AstNode> = this.node(module,object);
        if (borrowedType(receiver) || ![NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression,NodeKind.ArrayLiteralExpression,NodeKind.TernaryExpression].includes(receiverNode.kind)) this.report(module,id,"E4101: una operación que copia owners requiere consumir el array con move");
      }
      const memberId: number = this.result.files[module].members[id];
      if ((memberId >= 0 && this.methodMutates(memberId)) || bytesMutates(memoryValue(receiver),n.get(AttributeKind.Method)) || (genericBase(memoryValue(receiver)) == "Optional" && n.get(AttributeKind.Method) == "take") || (memoryValue(receiver).endsWith("[]") && ["push","pop","sort","shift","unshift","reverse","fill","splice","setLength"].includes(n.get(AttributeKind.Method))) || (["Map","Set"].includes(genericBase(memoryValue(receiver))) && ["set","add","delete","clear"].includes(n.get(AttributeKind.Method)))) this.writableTarget(module,object,true);
      const optional: boolean = n.get(AttributeKind.Optional) == "true";
      const context: string = optional && genericBase(expected) == "Optional" ? genericArguments(expected)[0] : expected;
      const result: string = this.call(module,id,valueType,this.result.files[module].members[id],receiver,context);
      if (this.result.files[module].members[id] >= 0) this.jsonConstant(module,id,this.binding.symbols[this.result.files[module].members[id]].module);
      return optional && result != "void" && result != "!error" ? this.optionalOf(result) : result;
    }
    if (kind == NodeKind.NewExpression) {
      if (n.get(AttributeKind.ClassName) == "Map") this.markPairs(module,bindingChild(n,EdgeRole.Args));
      const raw: string = this.constructorName(module,id,n.get(AttributeKind.ClassName)); const rawSymbol: number = raw.indexOf("<",0) < 0 ? this.qualifiedType(module,id,raw) : -1;
      if (raw == "Promise" || raw.startsWith("Promise<")) return this.promiseConstruct(module,id,raw,expected);
      let valueType: string = "";
      if (rawSymbol >= 0 && this.binding.symbols[rawSymbol].kind == "ClassDeclaration" && this.genericParameters(rawSymbol).length > 0) {
        if (this.nominalSymbol(memoryValue(expected)) == rawSymbol) valueType = memoryValue(expected);
        else {
          const owner = this.binding.symbols[rawSymbol]; const generic: number[] = this.genericParameters(rawSymbol); let values: string[] = []; for (const p of generic) values.push("");
          const constructor: number = this.memberSymbol(this.nominal(rawSymbol),"constructor");
          let patterns: string[] = []; let names: string[] = [];
          if (constructor >= 0) patterns = functionParams(this.instantiateMember(this.openClass(rawSymbol),this.symbolType(constructor,module,id)));
          else for (const field of this.compositionFields(rawSymbol)) { patterns.push(this.symbolType(field,module,id)); names.push(this.binding.symbols[field].name); }
          {
            let at: number = 0;
            for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
              const actual: string = this.expression(module,edge.node,"");
              if (constructor < 0 && this.kindOf(module,edge.node) == NodeKind.NamedArgumentExpression) { at = -1; for (let p: number = 0; p < names.length; p = p+1) if (names[p] == this.attributeOf(module,edge.node,AttributeKind.Name)) at = p; }
              if (at >= 0 && at < patterns.length) for (let g: number = 0; g < generic.length; g = g + 1) {
                const token: string = "@" + numberToString(this.binding.files[owner.module].declarations[generic[g]]); let inferred: string = "";
                if (patterns[at] == token) inferred = actual; else if (patterns[at] == token + "[]" && actual.endsWith("[]")) inferred = semanticElement(actual);
                if (inferred != "") { if (values[g] != "" && values[g] != inferred) this.report(module,id,"Inferencia de clase genérica incompatible"); values[g] = inferred; }
              }
              at = at + 1;
            }
          }
          valueType = this.instantiateType(module,id,rawSymbol,values);
        }
      } else if (rawSymbol >= 0 && this.binding.symbols[rawSymbol].kind == "builtin-type" && ["Map","Set","WeakMap","WeakSet"].includes(raw) && genericBase(expected) == raw) valueType = expected;
      else if (raw == "Map" && rawSymbol >= 0 && this.binding.symbols[rawSymbol].kind == "builtin-type" && bindingChild(n,EdgeRole.Args) >= 0) { valueType = this.entriesType(module,id,bindingChild(n,EdgeRole.Args)); if (valueType == "!error") return valueType; }
      else if (raw == "Set" && rawSymbol >= 0 && this.binding.symbols[rawSymbol].kind == "builtin-type" && bindingChild(n,EdgeRole.Args) >= 0) {
        // new Set([1, 2]): el tipo sale de la lista.
        let list: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Args),"")); if (list == "!error") return list; const listed: string = this.iterableArray(list); if (listed != "" && list != "string") list = listed;
        if (!list.endsWith("[]")) { this.report(module,id,"new Set(…) necesita un array\nayuda: escribe new Set<Tipo>()"); return "!error"; }
        valueType = "Set<" + (literalType(semanticElement(list)) ? literalKind(semanticElement(list)) : semanticElement(list)) + ">";
      }
      else if (raw == "WeakRef" || raw.startsWith("WeakRef<")) return this.weakRefConstruct(module,id);
      else valueType = this.annotation(module,id,raw);
      if (bytesType(valueType)) return this.bytesConstruct(module,id,valueType);
      if (["WeakMap","WeakSet"].includes(genericBase(valueType))) {
        for (const edge of n.edges) if (edge.role == EdgeRole.Args) { this.report(module,edge.node,"new " + genericBase(valueType) + "() no acepta entradas iniciales"); return "!error"; }
        if (!this.weakKeyAllowed(module,genericArguments(valueType)[0])) { this.report(module,id,this.graph.modules[module].refObjects ? "La clave de " + genericBase(valueType) + " tiene que ser un objeto o clase" : "La clave de " + genericBase(valueType) + " tiene que ser una clase (se guarda como rc<K>)"); return "!error"; }
        this.result.files[module].signatures[id] = "()=>" + valueType; return valueType;
      }
      if (["Map","Set"].includes(genericBase(valueType))) {
        const collectionArgs: string[] = genericArguments(valueType);
        // new Map(entradas) y new Set(valores), como en JavaScript.
        const source: string = genericBase(valueType) == "Map" ? "[" + collectionArgs[0] + "," + collectionArgs[1] + "][]" : collectionArgs[0] + "[]";
        let sourceCount: number = 0;
        for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
          sourceCount = sourceCount + 1; const actual: string = this.expression(module,edge.node,source);
          if (sourceCount > 1) this.report(module,edge.node,"El constructor de colección acepta como mucho un argumento"); else {
            // new Map(otro), new Set(otro): se recorre, como con ...x.
            const listed: string = ["Map","Set","Generator"].includes(genericBase(memoryValue(actual))) ? this.iterableArray(memoryValue(actual)) : ""; if (listed == "" || !this.compatible(listed,source)) this.requireType(module,edge.node,memoryValue(actual),source);
          }
        }
        const key: string = genericArguments(valueType)[0]; const keySymbol: number = this.nominalSymbol(key);
        if (!dynamicType(key) && (!primitiveType(key) || key == "void") && !sharedType(key) && !key.startsWith("@") && !(this.sharing && (this.sharedObject(key) || key.startsWith("@"))) && !(keySymbol >= 0 && this.binding.symbols[keySymbol].kind == "EnumDeclaration")) this.report(module,id,"Una clave de colección requiere un tipo primitivo comparable o enum");
        this.result.files[module].signatures[id] = (sourceCount > 0 ? "(" + source + ")=>" : "()=>") + valueType; return valueType;
      }
      const sid: number = this.nominalSymbol(valueType);
      if (sid < 0 || this.binding.symbols[sid].kind != "ClassDeclaration") {
        const className: string = n.get(AttributeKind.ClassName);
        const isArr: boolean = className == "Array" || className.startsWith("Array<");
        this.report(
          module,
          id,
          "E3014: 'new' requiere una clase, pero '" + className + "' no es una clase"
            + catalogArg("nombre", className)
            + (isArr ? catalogVariant("array") : "")
        );
        return "!error";
      }
      if (this.hierarchy && this.attributeOf(this.binding.symbols[sid].module,this.binding.symbols[sid].node,AttributeKind.Abstract) == "true") { this.report(module,id,"E4507: no se puede crear un '" + this.displayType(valueType) + "': es una clase abstract\nayuda: crea una clase que la extienda"); return "!error"; }
      const constructorId: number = this.memberSymbol(valueType,"constructor");
      if (constructorId >= 0) this.call(module,id,this.instantiateMember(valueType,this.symbolType(constructorId,module,id)),constructorId,valueType);
      else this.compositionConstructor(module,id,valueType,sid);
      return valueType;
    }
    if (kind == NodeKind.BinaryExpression) {
      const leftId: number = bindingChild(n,EdgeRole.Left); const rightId: number = bindingChild(n,EdgeRole.Right);
      // k in r: la clave está en el Record (Map).
      if (n.get(AttributeKind.Operator) == "in") {
        const container: string = memoryValue(this.expression(module,rightId,""));
        if (genericBase(container) != "Map") { if (container != "!error") this.report(module,id,"'in' solo se admite sobre un Record<K, V> abierto (Map)"); return "boolean"; }
        const keyType: string = genericArguments(container)[0]; const leftType: string = this.expression(module,leftId,keyType);
        const wideKey: string = literalType(keyType) ? literalKind(keyType) : keyType;
        if (wideKey != keyType && this.compatible(memoryValue(leftType),wideKey)) this.result.files[module].conversions[leftId] = keyType;
        else this.requireType(module,leftId,leftType,keyType);
        return "boolean";
      }
      if (n.get(AttributeKind.Operator) == "instanceof") {
        this.expression(module,leftId,""); let name: string = this.attributeOf(module,rightId,AttributeKind.Name); let types: string[] = [];
        for (const attr of this.node(module,rightId).attributes) if (attr.name == AttributeKind.TypeArgument) types.push(attr.value);
        if (types.length > 0) name = name+"<"+types.join(",")+">";
        const target: string = this.annotation(module,rightId,name); const sid: number = this.nominalSymbol(target); const left: string = memoryValue(this.result.files[module].types[leftId]);
        // e instanceof Error: Error es una interfaz; se sabe sin mirar el valor si su tipo ya la cumple.
        if (this.dynamicInterface(target) && left != "" && (left == "!never" || (splitTypes(left,"|").length == 1 && genericBase(left) != "Optional" && this.compatible(left,target)))) { this.result.files[module].types[rightId] = "class:" + target; this.result.files[module].states[rightId] = 2; return "boolean"; }
        if (this.interfaceType(left) && !this.remembersClass(left)) this.report(module,leftId,"Una interfaz sin métodos no recuerda la clase de su valor: instanceof necesita una clase, una unión o una interfaz con métodos");
        if ((!primitiveType(target) || target == "void") && (sid < 0 || this.binding.symbols[sid].kind != "ClassDeclaration")) this.report(module,rightId,"instanceof requiere una clase o un tipo primitivo como destino");
        this.result.files[module].types[rightId] = "class:" + target; this.result.files[module].states[rightId] = 2; return "boolean";
      }
      if (n.get(AttributeKind.Operator) == "??") {
        // x ??= y deja en x un valor presente, aunque x admita undefined.
        if (n.get(AttributeKind.Form) == "assigned" && genericBase(expected) == "Optional") expected = genericArguments(expected)[0];
        const left: string = this.optionalOperand(module,leftId,this.expression(module,leftId,expected == "" ? "" : "Optional<" + expected + ">")); const parts: string[] = genericArguments(left);
        // x ?? y con x que siempre está vale x (req.url ?? "/"). No con lista[i], que en JavaScript puede faltar.
        if (genericBase(left) != "Optional" && !left.startsWith("!") && left != "undefined" && left != "void" && !this.transferType(left) && this.kindOf(module,leftId) != NodeKind.IndexExpression) { const value: string = memoryValue(left); this.requireType(module,rightId,this.expression(module,rightId,value),value); this.result.files[module].signatures[id] = "!present"; return value; }
        if (genericBase(left) != "Optional" || parts.length != 1) { this.report(module,leftId,"El operador ?? requiere Optional<T>"); this.expression(module,rightId,""); return "!error"; }
        // x ?? null, x ?? y con y también vacío: sigue siendo un T | undefined.
        // for (const x of mapa.get(k) ?? []): con un Set o un Map a la izquierda, [] es uno vacío.
        if (["Set","Map"].includes(genericBase(memoryValue(parts[0]))) && this.kindOf(module,rightId) == NodeKind.ArrayLiteralExpression && bindingChild(this.node(module,rightId),EdgeRole.Elements) < 0) { this.result.files[module].types[rightId] = memoryValue(parts[0]); return parts[0]; }
        const wide: string = "Optional<" + parts[0] + ">"; const other: string = this.expression(module,rightId,this.undefinedLiteral(module,rightId) ? wide : parts[0]);
        if (!this.transferType(parts[0]) && (other == "undefined" || (genericBase(memoryValue(other)) == "Optional" && this.compatible(memoryValue(other),wide)))) { this.requireType(module,rightId,memoryValue(other),wide); return wide; }
        // n ?? "nada", sin un tipo que lo pida: la unión de los dos, como en TypeScript.
        if (expected == "" && other != parts[0] && (primitiveType(parts[0]) || literalType(parts[0])) && (primitiveType(other) || literalType(other)) && other != "void" && !this.compatible(other,parts[0]) && !(numericType(parts[0]) && numericType(other))) { const either: string = this.eitherType(parts[0],literalType(other) ? literalKind(other) : other); this.requireType(module,rightId,other,either); return either; }
        this.requireType(module,rightId,other,parts[0]); return parts[0];
      }
      if (n.get(AttributeKind.Operator) == "&&" || n.get(AttributeKind.Operator) == "||") {
        const logical: string = n.get(AttributeKind.Operator); const asked: boolean = this.truthNodes.has(numberToString(module) + ":" + numberToString(id)); const left: string = this.truth(module,leftId,!asked);
        const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
        this.narrowCondition(module,leftId,n.get(AttributeKind.Operator) == "&&");
        const right: string = asked ? this.truth(module,rightId,false) : this.expression(module,rightId,expected);
        this.narrowedSymbols = symbols; this.narrowedTypes = types;
        this.invalidate(module,rightId);
        if (asked) return "boolean"; if (left == "!error" || right == "!error") return "!error"; if (right == "void") return "void";
        const wide: string = memoryValue(right); if ((memoryValue(left) == "boolean" || literalKind(memoryValue(left)) == "boolean") && (wide == "boolean" || literalKind(wide) == "boolean")) return "boolean";
        if (this.transferType(memoryValue(left)) || this.transferType(wide)) { this.report(module,id,"E4101: '" + logical + "' copiaría un valor con ownership"); return "!error"; }
        if (wide == "never" || wide == "!never") return logical == "||" ? this.truthyType(left) : this.falsyType(left);
        // a && b vale a cuando a es falso, y b si no; a || b, al revés.
        const either: string = this.eitherType(logical == "&&" ? this.falsyType(left) : this.truthyType(left),right); if (right == "undefined") this.requireType(module,rightId,right,either); return either;
      }
      let left: string = memoryValue(this.expression(module,leftId,expected == "i64" || expected == "u64" ? expected : ""));
      if (["==","!=","===","!=="].includes(n.get(AttributeKind.Operator)) && sharedType(this.presentType(this.result.files[module].types[leftId])) && !this.undefinedLiteral(module,rightId) && !this.operatorMethod(left,"==")) return this.sharedComparison(module,id,leftId,rightId);
      if (this.operatorMethod(left,n.get(AttributeKind.Operator))) return this.operatorCall(module,id,n.get(AttributeKind.Operator),leftId,[rightId],expected);
      if (n.get(AttributeKind.Operator) == "!=" && this.operatorMethod(left,"==")) { this.report(module,id,"La clase define '==' pero no '!='\nayuda: añade el método \"!=\"(o): boolean, o escribe !(a == b)"); return "!error"; }
      let right: string = memoryValue(this.expression(module,rightId,(left == "i64" || left == "u64") && this.integerLiteral(module,rightId) ? left : "")); const op: string = n.get(AttributeKind.Operator);
      if ((right == "i64" || right == "u64") && this.integerLiteral(module,leftId)) left = this.expression(module,leftId,right);
      // #234: un tipo literal ("dev", 2) opera como su tipo base.
      if (literalType(left)) left = literalKind(left); if (literalType(right)) right = literalKind(right);
      if (op == "+" && (left == "string" || right == "string")) {
        // #171: solo se concatenan a un string valores primitivos o enums; el
        // resto (Optional, arrays, colecciones, clases) no tiene conversión.
        this.appendable(module,left == "string" ? rightId : leftId,left == "string" ? right : left);
        return "string";
      }
      if (["==","!=","===","!=="].includes(op) && (left == "undefined" || right == "undefined")) {
        const other: string = memoryValue(left == "undefined" ? this.optionalOperand(module,rightId,right) : this.optionalOperand(module,leftId,left));
        if (genericBase(other) != "Optional" && other != "!error") this.report(module,id,"Solo un T | undefined (o T | null) se puede comparar con undefined o null: '" + this.displayType(other) + "' siempre tiene valor");
        return "boolean";
      }
      // #237: bigint solo opera con bigint (como en TypeScript); se concatena a un string.
      if ((left == "bigint" || right == "bigint") && left != "!error" && right != "!error") {
        if (left != right) { this.report(module,id,"No se mezclan bigint y " + this.displayType(left == "bigint" ? right : left) + "\nayuda: convierte con BigInt(x) o con Number(b.toString())"); return "!error"; }
        if (["==","!=","===","!==","<",">","<=",">="].includes(op)) return "boolean";
        if (["+","-","*","/","%","**"].includes(op)) return "bigint";
        this.report(module,id,"El operador '" + op + "' todavía no está soportado sobre bigint"); return "!error";
      }
      if (["==","!=","===","!==","<",">","<=",">="].includes(op)) {
        if ((left == "symbol" || right == "symbol") && ["<",">","<=",">="].includes(op)) { this.report(module,id,"Los symbols solo se comparan con == y !="); return "boolean"; }
        if (numericType(left) && numericType(right)) {
          const promoted: string = nativeBinaryPromotion(left,right,op);
          this.requireType(module,leftId,left,promoted); this.requireType(module,rightId,right,promoted);
        // x === "a" con x: string | undefined: el valor se compara como T | undefined.
        } else if (["==","!=","===","!=="].includes(op) && this.presentComparison(module,left,rightId,this.result.files[module].types[rightId])) this.requireType(module,rightId,this.result.files[module].types[rightId],left);
        else if (["==","!=","===","!=="].includes(op) && this.presentComparison(module,right,leftId,this.result.files[module].types[leftId])) this.requireType(module,leftId,this.result.files[module].types[leftId],right);
        else if (!this.compatible(left,right) && !(this.sharing && this.compatible(right,left))) this.report(module,id,"Tipos incompatibles en la comparación");
        return "boolean";
      }
      if (op == "&&" || op == "||") { this.requireType(module,id,left,"boolean"); this.requireType(module,id,right,"boolean"); return "boolean"; }
      const leftOwner: number = this.nominalSymbol(left);
      if (leftOwner >= 0 && this.binding.symbols[leftOwner].kind == "ClassDeclaration" && operatorMethodNames().includes(op)) {
        this.report(module,id,"La clase '" + this.displayType(left) + "' no define el operador '" + op + "'");
        return "!error";
      }
      if (!numericType(left) && left != "!error") this.report(module,id,"Operador numérico sobre '" + this.displayType(left) + "'");
      if (!numericType(right) && right != "!error") this.report(module,id,"Operador numérico sobre '" + this.displayType(right) + "'");
      if (op == "??" || op == "instanceof") return this.unsupported(module,id,op);
      // #412: a >>> b es ToUint32(a) desplazado sin signo; el resultado es un number (0..2^32-1).
      if (op == ">>>") return "number";
      if (["&","|","^","<<",">>"].includes(op) && (["f32","f64"].includes(left) || ["f32","f64"].includes(right))) this.report(module,id,"Los operadores bitwise requieren operandos enteros");
      return nativeBinaryPromotion(left,right,op);
    }
    if (kind == NodeKind.UnaryExpression && n.get(AttributeKind.Operator) == "yield*") {
      const yielded: string = this.yieldTypes.length > 0 ? this.yieldTypes[this.yieldTypes.length-1] : "";
      const operand: number = bindingChild(n,EdgeRole.Operand); const source: string = memoryValue(this.expression(module,operand,""));
      if (yielded == "") { this.report(module,id,"yield* solo puede ir en el cuerpo de un function*"); return "void"; }
      let element: string = "";
      if (genericBase(source) == "Generator" || (genericBase(source) == "AsyncGenerator" && this.asynchronous(module,this.callableOwner(module,id)))) element = genericArguments(source)[0]; else if (source.endsWith("[]")) element = semanticElement(source);
      if (element == "" && source == "!error" && yielded == "!collect") { this.collectedTypes.push("!error"); this.collectedTaints.push(true); return "void"; }
      if (element == "") { if (source != "!error") this.report(module,operand,"yield* necesita un Generator<T> o un array, no '" + this.displayType(source) + "'"); return "void"; }
      if (yielded == "!collect") { this.collectedTypes.push(element); this.collectedTaints.push(false); this.collectedYields.push(operand); this.collectedElements.push(element); return "void"; }
      // La conversión es de cada elemento, no de la lista.
      this.requireType(module,operand,element,yielded); this.result.files[module].conversions[operand] = ""; return "void";
    }
    if (kind == NodeKind.UnaryExpression && n.get(AttributeKind.Operator) == "yield") {
      const yielded: string = this.yieldTypes.length > 0 ? this.yieldTypes[this.yieldTypes.length-1] : "";
      if (yielded == "") { this.report(module,id,"yield solo puede ir en el cuerpo de un function*"); this.expression(module,bindingChild(n,EdgeRole.Operand),""); return "void"; }
      const operand: number = bindingChild(n,EdgeRole.Operand); if (yielded == "!collect") { this.collectReturn(module,operand); this.collectedYields.push(operand); this.collectedElements.push(""); return "void"; }
      this.requireType(module,operand,this.expression(module,operand,yielded),yielded);
      // #240: con Generator<T, void, N>, yield vale el N de next(v) (undefined si next() no pasó nada).
      const sent: string = this.sentTypes.length > 0 ? this.sentTypes[this.sentTypes.length-1] : "";
      return sent == "" ? "void" : "Optional<" + sent + ">";
    }
    if (kind == NodeKind.UnaryExpression) {
      if ((expected == "i64" || expected == "u64") && this.integerLiteral(module,id)) {
        this.expression(module,bindingChild(n,EdgeRole.Operand),""); this.literalRange(module,id,expected); return expected;
      }
      const op: string = n.get(AttributeKind.Operator); const operandId: number = bindingChild(n,EdgeRole.Operand);
      if (op == "value!") {
        const found: string = this.expression(module,operandId,expected == "" || genericBase(expected) == "Optional" ? "" : "Optional<" + expected + ">");
        if (genericBase(memoryValue(found)) != "Optional") return found;
        if (this.transferType(memoryValue(found)) && this.kindOf(module,operandId) != NodeKind.CallExpression && this.kindOf(module,operandId) != NodeKind.MemberCallExpression && !this.receiverPosition(module,id)) this.report(module,id,"E4101: '!' copiaría un valor con ownership\nayuda: usa el valor sin sacarlo (x!.campo) o muévelo con move");
        return genericArguments(memoryValue(found))[0];
      }
      if (op == "void") { this.expression(module,operandId,""); return "void"; }
      const operand: string = memoryValue(op == "!" && !this.operatorMethod(memoryValue(this.expression(module,operandId,"")),"!") ? this.truth(module,operandId) : this.expression(module,operandId,""));
      if ((op == "-" || op == "!") && this.operatorMethod(operand,op)) return this.operatorCall(module,id,op,bindingChild(n,EdgeRole.Operand),[],expected);
      if (operand == "bigint" && op == "-") return "bigint";
      if (operand == "bigint" && op == "+") { this.report(module,id,"+x no se aplica a un bigint (en JavaScript lanza TypeError)"); return "!error"; }
      if (op == "typeof") return "string";
      if (op == "!") {
        return "boolean";
      }
      const operandOwner: number = this.nominalSymbol(operand);
      if (op == "-" && operandOwner >= 0 && this.binding.symbols[operandOwner].kind == "ClassDeclaration") {
        this.report(module,id,"La clase '" + this.displayType(operand) + "' no define el operador '-'");
        return "!error";
      }
      if (!numericType(operand) && operand != "!error") this.report(module,id,"Operador numérico sobre '" + this.displayType(operand) + "'");
      if (op == "~" && ["f32","f64"].includes(operand)) this.report(module,id,"Los operadores bitwise requieren operandos enteros");
      return nativeUnaryPromotion(operand);
    }
    if (kind == NodeKind.UpdateExpression) {
      const target: number = bindingChild(n,EdgeRole.Target);
      const actual: string = this.expression(module,target,""); let valueType: string = memoryValue(actual);
      // r[k]++ en un Record y x++ con x: number | undefined ya comprobado: T = T + 1.
      if ((this.absentEntry(module,target,valueType) || (numericType(valueType) && this.storedOptional(module,target))) && this.expand(module,id,this.absentEntry(module,target,valueType))) return this.expressionInner(module,id,expected);
      this.writable(module,target);
      if (!numericType(valueType) && valueType != "!error") this.report(module,id,"El operador '"+n.get(AttributeKind.Operator)+"' requiere un destino numérico, no '"+this.displayType(actual)+"'");
      return valueType;
    }
    if (kind == NodeKind.AssignmentExpression && this.shortened(module,id)) return this.expressionInner(module,id,expected);
    if (kind == NodeKind.AssignmentExpression || kind == NodeKind.CompoundAssignmentExpression) {
      const target: number = bindingChild(n,EdgeRole.Target);
      if (kind == NodeKind.CompoundAssignmentExpression) {
        const present: string = memoryValue(this.expression(module,target,"")); const absent: boolean = this.absentEntry(module,target,present);
        if ((absent || (genericBase(present) != "Optional" && !present.startsWith("!") && this.storedOptional(module,target))) && this.expand(module,id,absent)) return this.expressionInner(module,id,expected);
      }
      if (this.kindOf(module,target) == NodeKind.IndexExpression) {
        // #200: o[i] = v con "[]=" en la clase de o es la llamada o."[]="(i, v).
        const holder: number = this.childOf(module,target,EdgeRole.Object); const owner: string = memoryValue(this.expression(module,holder,""));
        if (this.operatorMethod(owner,"[]=")) {
          if (kind == NodeKind.CompoundAssignmentExpression) { this.report(module,id,"Una asignación compuesta sobre \"[]=\" no se deriva\nayuda: escribe o[i] = o[i] " + n.get(AttributeKind.Operator).slice(0,n.get(AttributeKind.Operator).length-1) + " v"); return "!error"; }
          return this.operatorCall(module,id,"[]=",holder,[this.childOf(module,target,EdgeRole.Index),bindingChild(n,EdgeRole.Value)],expected);
        }
        if (this.operatorMethod(owner,"[]")) { this.report(module,id,"La clase define \"[]\" pero no \"[]=\": no se puede asignar por índice"); return "!error"; }
      }
      // Lo estrechado sigue valiendo hasta que se guarda: cur = cur.next, t.next.n = 5. Solo el propio
      // destino tiene su tipo declarado.
      const route: string = this.kindOf(module,target) == NodeKind.MemberExpression ? this.accessPath(module,target) : ""; const own: number = route.indexOf(".",0) >= 0 ? this.pathSymbol(route,this.ownedRoot(module,target)) : -1;
      const before: number[] = this.narrowedSymbols; const beforeTypes: string[] = this.narrowedTypes; if (own < -1) this.forgetSymbol(own);
      const kept: number = this.narrowedSymbols.length; let valueType: string = this.expression(module,target,"");
      if (this.narrowedSymbols.length == kept) { this.narrowedSymbols = before; this.narrowedTypes = beforeTypes; }
      if (kind == NodeKind.CompoundAssignmentExpression && this.operatorMethod(memoryValue(valueType),n.get(AttributeKind.Operator).slice(0,n.get(AttributeKind.Operator).length-1))) {
        const op: string = n.get(AttributeKind.Operator); const base: string = op.slice(0,op.length-1);
        this.report(module,id,"'" + op + "' no se deriva de \"" + base + "\"\nayuda: escribe a = a " + base + " b"); return "!error";
      }
      if (this.kindOf(module,target) == NodeKind.IdentifierExpression) { valueType = this.symbolType(this.reference(module,target),module,target); this.result.files[module].types[target] = valueType; }
      // Asignar a un ref<T> escribe un T a través de la referencia.
      let assigned: string = memoryMode(valueType) == "ref" ? memoryInner(valueType) : valueType;
      // r[k] = v en un Record (Map) guarda un V; r[k] += 1 no (r[k] es V | undefined).
      if (this.kindOf(module,target) == NodeKind.IndexExpression && genericBase(memoryValue(this.result.files[module].types[this.childOf(module,target,EdgeRole.Object)])) == "Map") {
        if (kind == NodeKind.CompoundAssignmentExpression) { this.report(module,id,"r[k] es V | undefined en un Record: usa r[k] = (r[k] ?? 0) + 1"); return "!error"; }
        assigned = genericArguments(memoryValue(this.result.files[module].types[this.childOf(module,target,EdgeRole.Object)]))[1];
      }
      // #232: o[k] = v en el diccionario #resto de una interfaz también guarda un V.
      if (this.kindOf(module,target) == NodeKind.IndexExpression && genericBase(valueType) == "Optional") {
        const holder: string = memoryValue(this.result.files[module].types[this.childOf(module,target,EdgeRole.Object)]);
        const index: rc<AstNode> = this.node(module,this.childOf(module,target,EdgeRole.Index));
        const fixed: boolean = index.kind == NodeKind.LiteralExpression && index.get(AttributeKind.LiteralType) == "string" && this.memberSymbol(holder,index.get(AttributeKind.Value)) >= 0;
        if (this.nominalSymbol(holder) >= 0 && this.memberSymbol(holder,"#resto") >= 0 && !fixed) {
          if (kind == NodeKind.CompoundAssignmentExpression) { this.report(module,id,"o[k] es V | undefined en el diccionario: usa o[k] = (o[k] ?? 0) + 1"); return "!error"; }
          assigned = genericArguments(valueType)[0];
        }
      }
      // s += 3: como s = s + 3, se le añade el texto de un valor primitivo.
      const appended: boolean = kind == NodeKind.CompoundAssignmentExpression && n.get(AttributeKind.Operator) == "+=" && memoryValue(assigned) == "string"; const valueId: number = bindingChild(n,EdgeRole.Value);
      const value: string = this.expression(module,valueId,assigned); if (appended && !this.compatible(value,"string")) this.appendable(module,valueId,literalType(memoryValue(value)) ? literalKind(memoryValue(value)) : memoryValue(value)); else this.requireType(module,valueId,value,assigned); this.writable(module,target); this.forgetAssigned(module,target);
      if (this.kindOf(module,target) == NodeKind.IdentifierExpression) { this.narrowedSymbols.push(this.reference(module,target)); this.narrowedTypes.push(kind == NodeKind.AssignmentExpression ? this.assignedType(valueType,value) : valueType); if (this.assumed.length > 0 && kind == NodeKind.AssignmentExpression && this.assumed.includes(this.reference(module,target)) && this.assignedType(valueType,value) == valueType) this.broken.push(this.reference(module,target)); }
      // Tras x ??= y, x tiene valor.
      if (kind == NodeKind.AssignmentExpression && this.attributeOf(module,valueId,AttributeKind.Form) == "assigned" && genericBase(memoryValue(valueType)) == "Optional" && genericBase(memoryValue(value)) != "Optional" && value != "undefined") this.narrowPresent(module,target);
      else if (this.sharing && own < -1 && this.assignedType(valueType,value) != valueType) { this.narrowedSymbols.push(own); this.narrowedTypes.push(this.assignedType(valueType,value)); }
      if (kind == NodeKind.CompoundAssignmentExpression && !numericType(memoryValue(valueType)) && !(memoryValue(valueType) == "string" && n.get(AttributeKind.Operator) == "+=")) this.report(module,id,"Asignación compuesta inválida"); return valueType;
    }
    if (kind == NodeKind.ArrayLiteralExpression && n.get(AttributeKind.Form) == "pair" && !semanticTuple(expected)) {
      let pair: string[] = []; for (const edge of n.edges) { let part: string = memoryValue(this.expression(module,edge.node,"")); if (literalType(part)) part = literalKind(part); pair.push(part); } expected = "[" + pair.join(",") + "]";
    }
    if (kind == NodeKind.ArrayLiteralExpression && tupleRest(expected) != "") {
      // #233: [a, b, x, y, ...] para [A, B, ...T[]]: los primeros son los fijos, el resto va a la cola.
      const parts: string[] = splitTypes(expected.slice(1,expected.length-1),","); const fixedCount: number = parts.length - 1; const rest: string = tupleRest(expected); let count: number = 0;
      for (const edge of n.edges) if (edge.role == EdgeRole.Elements) {
        if (this.kindOf(module,edge.node) == NodeKind.SpreadElement) { this.report(module,edge.node,"Un spread en una tupla con resto todavía no está soportado"); this.expression(module,edge.node,""); continue; }
        const context: string = count < fixedCount ? parts[count].trim() : rest;
        this.requireType(module,edge.node,this.expression(module,edge.node,context),context); count = count + 1;
      }
      if (count < fixedCount) this.report(module,id,"Tamaño de tupla incorrecto: faltan elementos fijos");
      return expected;
    }
    if (kind == NodeKind.ArrayLiteralExpression) {
      const fixed: number = fixedArraySize(expected);
      const element: string = expected.endsWith("[]") ? semanticElement(expected) : fixed >= 0 ? fixedArrayElement(expected) : "";
      const tuple: string[] = semanticTuple(expected) ? splitTypes(expected.slice(1,expected.length-1),",") : [];
      let items: string[] = []; let length: number = 0; let knownLength: boolean = true;
      for (const edge of n.edges) if (edge.role == EdgeRole.Elements) {
        const spread: boolean = this.kindOf(module,edge.node) == NodeKind.SpreadElement;
        if (spread) {
          const origin: string = this.expression(module,edge.node,element == "" ? "" : semanticArray(element)); const source: string = memoryValue(origin); const inner: string = this.result.files[module].types[bindingChild(this.node(module,edge.node),EdgeRole.Expression)];
          // [...xs] con xs: constRef<T[]> copia los elementos (#503).
          if (borrowedType(origin) || borrowedType(inner)) {
            if (this.transferType(source)) this.report(module,edge.node,"E4101: el spread copiaría elementos con ownership de un array prestado");
            this.result.files[module].conversions[bindingChild(this.node(module,edge.node),EdgeRole.Expression)] = memoryValue(inner);
          }
          let additions: string[] = []; let extent: number = 1;
          if (source.endsWith("[]")) { additions.push(semanticElement(source)); knownLength = false; }
          else if (fixedArraySize(source) >= 0) {
            extent = fixedArraySize(source);
            if (extent > 65536) { this.report(module,edge.node,"La expansión de posiciones supera el límite de 65536 elementos"); continue; }
            for (let position: number = 0; position < extent; position = position + 1) additions.push(fixedArrayElement(source));
          } else if (semanticTuple(source)) additions = splitTypes(source.slice(1,source.length-1),",");
          else { this.report(module,edge.node,"Spread de array requiere un array o tupla"); continue; }
          if (!knownLength && tuple.length > 0) this.report(module,edge.node,"Spread de tupla requiere una longitud conocida");
          for (const item of additions) {
            if (element != "") this.requireType(module,edge.node,item,element);
            if (tuple.length > 0 && length < tuple.length) this.requireType(module,edge.node,item,tuple[length]);
            items.push(item); length = length + 1;
          }
        } else {
          const context: string = element != "" ? element : length < tuple.length ? tuple[length] : "";
          const actual: string = this.expression(module,edge.node,context); if (context != "") this.requireType(module,edge.node,actual,context); items.push(actual); length = length + 1;
        }
      }
      if (element != "") { if (fixed >= 0 && (!knownLength || fixed != length)) this.report(module,id,"Tamaño de array fijo incorrecto o no demostrable"); return expected; }
      if (tuple.length > 0) {
        // #233: pueden faltar los elementos opcionales del final ([string, number?]).
        let required: number = tuple.length; while (required > 0 && genericBase(tuple[required-1].trim()) == "Optional") required = required - 1;
        if (!knownLength || length > tuple.length || length < required) this.report(module,id,"Tamaño de tupla incorrecto"); return expected;
      }
      if (items.length == 0) { this.report(module,id,"Un array vacío requiere anotación"); return "!error"; }
      let same: boolean = true; for (const item of items) if (item != items[0]) same = false;
      // [{ a: 1 }, { b: 2 }] con --any: objetos de formas distintas, cada uno el suyo.
      if (!same && this.graph.modules[module].anyValues) { let objects: boolean = true; for (const item of items) if (!this.interfaceType(item)) objects = false; if (objects) { for (const edge of n.edges) if (edge.role == EdgeRole.Elements) { if (this.kindOf(module,edge.node) == NodeKind.ObjectLiteralExpression) this.unchecked(module,edge.node); this.requireDynamic(module,edge.node,this.expression(module,edge.node,"any")); } return "any[]"; } }
      if (same) return semanticArray(items[0]);
      const shared: string = this.hierarchy ? this.commonClass(module,id,items) : ""; if (shared != "") return semanticArray(shared);
      // [p.sku, p.price].join(";"): al llamar a un método es un (string | number)[], no una tupla.
      const user: number = this.binding.files[module].parents[id];
      if (knownLength && user >= 0 && this.kindOf(module,user) == NodeKind.MemberCallExpression && bindingChild(this.node(module,user),EdgeRole.Object) == id) {
        let kinds: string[] = []; for (const item of items) for (const part of splitTypes(memoryValue(item),"|")) { const one: string = literalType(part) ? literalKind(part) : part; if (!kinds.includes(one)) kinds.push(one); }
        const mixed: string = kinds.length == 1 ? semanticArray(kinds[0]) : semanticArray(joinTypes(kinds,"|")); if (!mixed.includes("undefined") && !mixed.includes("Optional<")) return mixed;
      }
      if (!knownLength) { this.report(module,id,"Un spread heterogéneo requiere anotación del array"); return "!error"; }
      return "[" + items.join(",") + "]";
    }
    if (kind == NodeKind.IndexExpression) {
      const object: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Object),""));
      const indexId: number = bindingChild(n,EdgeRole.Index);
      if (this.operatorMethod(object,"[]")) return this.operatorCall(module,id,"[]",bindingChild(n,EdgeRole.Object),[indexId],expected);
      // #232: interfaz con campos fijos e index signature: o["campo"] es el campo, o[k] lee el diccionario.
      const rest: number = this.nominalSymbol(object) >= 0 ? this.memberSymbol(object,"#resto") : -1;
      if (rest >= 0) {
        const parts: string[] = genericArguments(this.symbolType(rest,module,id)); const index: rc<AstNode> = this.node(module,indexId);
        if (index.kind == NodeKind.LiteralExpression && index.get(AttributeKind.LiteralType) == "string") { const fixed: number = this.memberSymbol(object,index.get(AttributeKind.Value)); if (fixed >= 0 && fixed != rest) { this.expression(module,indexId,""); return this.symbolType(fixed,module,id); } }
        this.requireType(module,indexId,this.expression(module,indexId,parts[0]),parts[0]); return "Optional<" + parts[1] + ">";
      }
      // Record<K, V> (un Map ordenado): r[k] es V | undefined.
      if (genericBase(object) == "Map" && this.presentEntry(module,id,expected,genericArguments(object)[1])) { const parts: string[] = genericArguments(object); this.requireType(module,indexId,this.expression(module,indexId,parts[0]),parts[0]); return parts[1]; }
      if (genericBase(object) == "Map") { const parts: string[] = genericArguments(object); this.requireType(module,indexId,this.expression(module,indexId,parts[0]),parts[0]); return "Optional<" + parts[1] + ">"; }
      // #457: un índice entero se queda como entero; convertirlo a number lo hacía
      // pasar por double antes de llegar a size_t (más del doble de lento en bucles).
      // const t: T | undefined = xs[i], xs[i] ?? d: fuera de la lista es undefined, como en JavaScript.
      if (this.sharing && object.endsWith("[]") && functionClose(object) < 0 && genericBase(semanticElement(object)) != "Optional" && this.absentItem(module,id,expected,semanticElement(object))) { this.setNode(module,id,NodeKind.MemberCallExpression,[new AstAttribute(AttributeKind.Method,"at"),new AstAttribute(AttributeKind.Optional,"false"),new AstAttribute(AttributeKind.Form,"index")],[new AstEdge(EdgeRole.Object,bindingChild(n,EdgeRole.Object)),new AstEdge(EdgeRole.Args,indexId)]); return this.expressionInner(module,id,expected); }
      const indexType: string = this.expression(module,indexId,"");
      if (object.startsWith("@") && (indexType.startsWith("@") || genericBase(indexType) == "keyof")) return this.indexedType(module,id,object,indexType);
      if (this.nominalSymbol(object) >= 0) { const chosen: string = this.keyedField(module,id,object,indexType); if (chosen != "") return chosen; }
      if (!(numericType(indexType) && indexType != "number" && !indexType.startsWith("f"))) this.requireType(module,indexId,indexType,"number");
      if (object == "string") return "string";
      if (typedArrayElement(object) != "") return typedArrayElement(object);
      if (object.endsWith("[]")) return semanticElement(object);
      if (fixedArraySize(object) >= 0) {
        let index: rc<AstNode> = this.node(module,indexId); let sign: number = 1;
        if (index.kind == NodeKind.UnaryExpression && ["-","+"].includes(index.get(AttributeKind.Operator))) { if (index.get(AttributeKind.Operator) == "-") sign = -1; index = this.node(module,bindingChild(index,EdgeRole.Operand)); }
        if (index.kind == NodeKind.LiteralExpression && index.get(AttributeKind.LiteralType) == "number") {
          const value = nativeNumericLiteral(index.get(AttributeKind.Raw));
          if (value.valid && (value.value % 1 != 0 || value.value * sign < 0 || value.value * sign >= fixedArraySize(object))) this.report(module,indexId,"Índice de array fijo fuera de rango");
        } return fixedArrayElement(object);
      }
      if (tupleRest(object) != "") {
        // #233: t[i] con i constante: el elemento fijo o uno de la cola.
        const parts: string[] = splitTypes(object.slice(1,object.length-1),","); const index: rc<AstNode> = this.node(module,indexId);
        if (index.kind == NodeKind.LiteralExpression && index.get(AttributeKind.LiteralType) == "number") { const at: number = nativeNumericLiteral(index.get(AttributeKind.Raw)).value; if (at >= 0 && at % 1 == 0) return at < parts.length - 1 ? parts[at].trim() : tupleRest(object); }
        this.report(module,indexId,"Una tupla con resto se indexa con un número constante"); return "!error";
      }
      if (semanticTuple(object)) {
        const index: rc<AstNode> = this.node(module,indexId); const items: string[] = splitTypes(object.slice(1,object.length-1),",");
        for (let i: number = 0; i < items.length; i = i + 1) if (index.kind == NodeKind.LiteralExpression && index.get(AttributeKind.Raw) == numberToString(i)) return items[i];
        this.report(module,id,"Índice de tupla fuera de rango o no constante"); return "!error";
      }
      if (object != "!error") this.report(module,id,"El tipo no admite índices: " + this.displayType(object)); return "!error";
    }
    // { … } donde se espera T | undefined: el literal es un T (opciones opcionales).
    if (kind == NodeKind.ObjectLiteralExpression && n.get(AttributeKind.Form) == "rest") return this.restLiteral(module,id);
    if (kind == NodeKind.ObjectLiteralExpression && genericBase(memoryValue(expected)) == "Map") this.resolveKeys(module,id);
    else if (kind == NodeKind.ObjectLiteralExpression && this.childKey(module,id)) {
      const fixed: boolean = this.resolveKeys(module,id); const wanted: string = genericBase(memoryValue(expected)) == "Optional" ? genericArguments(memoryValue(expected))[0] : memoryValue(expected);
      // { [clave]: v } sin contexto es un Record<string, V>, como { [x: string]: V } en TypeScript.
      if (!fixed && genericBase(wanted) != "Map") {
        let element: string = ""; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Properties && element == "") {
          if (this.kindOf(module,edge.node) == NodeKind.SpreadElement) { const from: string = memoryValue(this.expression(module,this.childOf(module,edge.node,EdgeRole.Expression),"")); if (genericBase(from) == "Map") element = genericArguments(from)[1]; }
          else { element = memoryValue(this.expression(module,this.childOf(module,edge.node,EdgeRole.Value),"")); if (literalType(element)) element = literalKind(element); }
        }
        expected = "Map<string," + element + ">";
      }
      return this.expressionInner(module,id,expected);
    }
    // { ...cuentas } con un Record sigue siendo un Record.
    if (kind == NodeKind.ObjectLiteralExpression && n.get(AttributeKind.DeclaredType) == "" && genericBase(memoryValue(expected)) != "Map" && bindingChild(n,EdgeRole.Properties) >= 0 && this.kindOf(module,bindingChild(n,EdgeRole.Properties)) == NodeKind.SpreadElement) { const from: string = memoryValue(this.expression(module,this.childOf(module,bindingChild(n,EdgeRole.Properties),EdgeRole.Expression),"")); if (genericBase(from) == "Map") expected = from; }
    if (kind == NodeKind.ObjectLiteralExpression && genericBase(memoryValue(expected)) == "Optional") {
      const inner: string = genericArguments(memoryValue(expected))[0];
      const innerOwner: number = this.nominalSymbol(inner);
      if (genericBase(inner) == "Map" || (innerOwner >= 0 && this.binding.symbols[innerOwner].kind == "InterfaceDeclaration") || splitTypes(inner,"|").length > 1) expected = inner;
    }
    if (kind == NodeKind.ObjectLiteralExpression && splitTypes(memoryValue(expected),"|").length > 1) expected = this.literalAlternative(module,id,memoryValue(expected));
    if (kind == NodeKind.ObjectLiteralExpression && genericBase(memoryValue(expected)) == "Map") {
      // { a: 1, b: 2 } como Record<string, V> (Map ordenado): cada valor es un V.
      const parts: string[] = genericArguments(memoryValue(expected));
      const allowed: string[] = parts[0] == "string" || numericType(parts[0]) ? [] : this.literalKeys(parts[0]);
      if (parts[0] != "string" && !numericType(parts[0]) && allowed.length == 0 && bindingChild(n,EdgeRole.Properties) >= 0) { this.report(module,id,"Un literal de objeto solo construye un Record con claves string, number, un enum o una unión de literales"); return "!error"; }
      for (const edge of n.edges) if (edge.role == EdgeRole.Properties) {
        const property: rc<AstNode> = this.node(module,edge.node);
        if (property.kind == NodeKind.SpreadElement) { this.requireType(module,edge.node,memoryValue(this.expression(module,bindingChild(property,EdgeRole.Expression),"")),memoryValue(expected)); this.expression(module,edge.node,""); continue; }
        if (property.kind != NodeKind.ObjectProperty) { this.report(module,edge.node,"En un literal de Record solo van propiedades clave: valor"); continue; }
        const dynamic: number = bindingChild(property,EdgeRole.Index); if (dynamic >= 0) this.requireType(module,dynamic,this.expression(module,dynamic,parts[0]),parts[0]);
        else if (allowed.length > 0 && !allowed.includes("string:" + property.get(AttributeKind.Key)) && !allowed.includes("number:" + property.get(AttributeKind.Key))) this.report(module,edge.node,"Campo desconocido '" + property.get(AttributeKind.Key) + "': no es una de las claves de '" + this.displayType(parts[0]) + "'");
        else if (numericType(parts[0]) && !nativeNumericLiteral(property.get(AttributeKind.Key)).valid) this.report(module,edge.node,"La clave '" + property.get(AttributeKind.Key) + "' no es un número");
        const valueId: number = bindingChild(property,EdgeRole.Value); this.requireType(module,valueId,this.expression(module,valueId,parts[1]),parts[1]);
      }
      return memoryValue(expected);
    }
    if (kind == NodeKind.ObjectLiteralExpression) {
      const unionOwner: number = this.nominalSymbol(expected); if (unionOwner >= 0 && this.binding.symbols[unionOwner].kind == "UnionDeclaration") return this.unionObject(module,id,expected,unionOwner);
      let contracts: string[] = splitTypes(expected,"&");
      // #223: sin contexto de interfaz, la interfaz sintética del literal.
      let interfaceContext: boolean = contracts.length > 0;
      for (const contract of contracts) { const sid: number = this.nominalSymbol(contract); if (sid < 0 || this.binding.symbols[sid].kind != "InterfaceDeclaration") interfaceContext = false; }
      // #409: { ...p, y: 3 } sin contexto tiene el tipo de su primer origen, o el de otro que tenga todos los campos.
      if (!interfaceContext && n.get(AttributeKind.DeclaredType) == "") for (const edge of n.edges) if (edge.role == EdgeRole.Properties && this.kindOf(module,edge.node) == NodeKind.SpreadElement) {
        const origin: string = memoryValue(this.expression(module,bindingChild(this.node(module,edge.node),EdgeRole.Expression),"")); const sid: number = this.nominalSymbol(origin);
        if (sid >= 0 && this.binding.symbols[sid].kind == "InterfaceDeclaration") { expected = origin; contracts = [origin]; interfaceContext = true; }
        if (interfaceContext && !this.coversSpread(module,id,origin)) for (const other of n.edges) if (other.role == EdgeRole.Properties && this.kindOf(module,other.node) == NodeKind.SpreadElement) {
          const wider: string = memoryValue(this.expression(module,bindingChild(this.node(module,other.node),EdgeRole.Expression),"")); const found: number = this.nominalSymbol(wider);
          if (found >= 0 && this.binding.symbols[found].kind == "InterfaceDeclaration" && this.coversSpread(module,id,wider)) { expected = wider; contracts = [wider]; break; }
        }
        if (!interfaceContext || !this.coversSpread(module,id,expected)) { const whole: string = this.spreadShape(module,id); if (whole != "") { expected = whole; contracts = [whole]; interfaceContext = true; } }
        break;
      }
      if (!interfaceContext && n.get(AttributeKind.DeclaredType) == "" && n.edges.length > 0) { const whole: string = this.spreadShape(module,id); if (whole != "") { expected = whole; contracts = [whole]; interfaceContext = true; } }
      if (!interfaceContext && n.get(AttributeKind.DeclaredType) != "" && (expected == "" || genericBase(expected) == "Optional" || this.nominalSymbol(expected) < 0)) { expected = this.literalShape(this.annotation(module,id,n.get(AttributeKind.DeclaredType))); contracts = [expected]; }
      if (contracts.length == 0) { this.report(module,id,"Un literal de objeto requiere contexto de interfaz"); return "!error"; }
      for (const contract of contracts) { const sid: number = this.nominalSymbol(contract); if (sid < 0 || this.binding.symbols[sid].kind != "InterfaceDeclaration") { this.report(module,id,"Un literal de objeto requiere contexto de interfaz"); return "!error"; } }
      let provided: string[] = []; let spreadFields: string[] = [];
      for (const edge of n.edges) if (edge.role == EdgeRole.Properties) {
        const prop: rc<AstNode> = this.node(module,edge.node);
        if (prop.kind == NodeKind.SpreadElement) {
          // Los campos que se vuelven a dar más adelante no cuentan.
          let later: string[] = []; let after: boolean = false;
          for (const other of n.edges) if (other.role == EdgeRole.Properties) {
            if (other.node == edge.node) { after = true; continue; } if (!after) continue;
            if (this.kindOf(module,other.node) != NodeKind.SpreadElement) { later.push(this.attributeOf(module,other.node,AttributeKind.Key)); continue; }
            const origin: string = memoryValue(this.expression(module,this.childOf(module,other.node,EdgeRole.Expression),"")); if (this.nominalSymbol(origin) < 0) continue; let names: string[] = []; let types: string[] = []; let optionals: boolean[] = []; this.shapeFields(module,id,origin,names,types,optionals);
            for (let at: number = 0; at < names.length; at = at + 1) if (!optionals[at]) later.push(names[at]);
          }
          this.objectSpread(module,edge.node,expected,contracts,spreadFields,later); continue;
        }
        const name: string = prop.get(AttributeKind.Key); if (this.childOf(module,edge.node,EdgeRole.Index) >= 0) { this.report(module,edge.node,"Una clave calculada ([clave]: valor) solo vale en un objeto dinámico\nayuda: declara el objeto como Record<string, any> con --any, o asigna después r[clave] = valor"); continue; }
        if (provided.includes(name)) this.report(module,edge.node,"Campo duplicado '" + name + "'"); provided.push(name);
        const field: number = this.memberSymbol(expected,name); const value: number = bindingChild(prop,EdgeRole.Value);
        // #232: con index signature, las claves que no son campos fijos van al diccionario #resto.
        const rest: number = field < 0 ? this.memberSymbol(expected,"#resto") : -1;
        if (rest >= 0) { const parts: string[] = genericArguments(this.symbolType(rest,module,id)); if (parts[0] != "string") this.report(module,edge.node,"Solo una index signature con clave string admite campos en el literal"); this.requireType(module,value,this.expression(module,value,parts[1]),parts[1]); }
        else if (field < 0) {
          const shownType: string = this.displayType(expected);
          const validFields: string[] = this.memberNames(expected);
          const sug: string = closestName(name, validFields);
          let rel: string = "";
          const expSid: number = this.nominalSymbol(expected);
          if (expSid >= 0) {
            const expOwner = this.binding.symbols[expSid];
            if (expOwner.module >= 0 && expOwner.node >= 0) {
              const expNode: rc<AstNode> = this.node(expOwner.module, expOwner.node);
              rel = relatedArg(this.graph.modules[expOwner.module].file, expNode.start.offset, expNode.end.endOffset, "'" + shownType + "' se declara aquí");
            }
          }
          const fieldList: string = validFields.length > 0 ? validFields.join(", ") : "(ninguno)";
          let fieldFix: string = "";
          if (sug != "" && prop.start.lexeme == name && prop.start.endOffset > prop.start.offset) {
            fieldFix = suggestionArg(this.graph.modules[module].file, prop.start.offset, prop.start.endOffset, sug, "cambia '" + name + "' por '" + sug + "'", false);
          }
          this.report(
            module,
            edge.node,
            "E3015: Campo desconocido '" + name + "' en '" + shownType + "'"
              + catalogArg("campo", name)
              + catalogArg("tipo", shownType)
              + catalogArg("campos", fieldList)
              + (sug != "" ? catalogArg("sugerencia", sug) + catalogVariant("sugerencia") : "")
              + rel
              + fieldFix
          );
          this.expression(module,value,"");
        }
        else {
          const valueType: string = this.instantiateMember(expected,this.symbolType(field,module,id)); const actual: string = this.expression(module,value,valueType);
          for (const contract of contracts) { const requirement: number = this.memberSymbol(contract,name); if (requirement >= 0) this.requireType(module,value,actual,this.instantiateMember(contract,this.symbolType(requirement,module,id))); }
        }
      }
      for (const contract of contracts) {
        const sid: number = this.nominalSymbol(contract); const owner = this.binding.symbols[sid]; const declaration: rc<AstNode> = this.node(owner.module,owner.node);
        const ownerFile: string = this.graph.modules[owner.module].file;
        const shownContract: string = this.displayType(contract);
        for (const edge of declaration.edges) if (edge.role == EdgeRole.Fields || edge.role == EdgeRole.Methods) {
          const field: rc<AstNode> = this.node(owner.module,edge.node);
          const fieldName: string = field.get(AttributeKind.Name);
          if (!provided.includes(fieldName) && !spreadFields.includes(fieldName) && field.get(AttributeKind.Optional) != "true" && field.get(AttributeKind.Optional) != "rest") {
            this.report(
              module,
              id,
              "E3016: Falta el campo '" + fieldName + "' en '" + shownContract + "'"
                + catalogArg("campo", fieldName)
                + catalogArg("tipo", shownContract)
                + relatedArg(ownerFile, field.start.offset, field.end.endOffset, "campo '" + fieldName + "' declarado aquí")
            );
          }
        }
      } return expected;
    }
    if (kind == NodeKind.ArrowFunctionExpression) {
      // El cuerpo se comprueba al final: se guarda lo que se sabe aquí de lo que captura.
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes; const key: string = numberToString(module) + ":" + numberToString(id);
      this.enterClosure(kind); this.arrowSymbols.set(key,this.narrowedSymbols); this.arrowTypes.set(key,this.narrowedTypes); this.narrowedSymbols = symbols; this.narrowedTypes = types;
      this.arrowContext(module,id,expected); return this.signature(module,id);
    }
    if (kind == NodeKind.TemplateLiteralExpression) {
      for (const edge of n.edges) if (edge.role == EdgeRole.Expressions && memoryValue(this.expression(module,edge.node,"")) == "symbol") this.report(module,edge.node,"Un symbol no se convierte solo a string (en JavaScript lanza TypeError)\nayuda: usa s.toString() o s.description ?? \"\"");
      return "string";
    }
    if (kind == NodeKind.SatisfiesExpression && n.get(AttributeKind.Form) == "same") return this.expression(module,bindingChild(n,EdgeRole.Operand),expected);
    if (kind == NodeKind.AsExpression || kind == NodeKind.SatisfiesExpression) {
      const valueType: string = this.annotation(module,id,n.get(kind == NodeKind.AsExpression ? AttributeKind.TargetType : AttributeKind.DeclaredType));
      // { … } satisfies Record<string, V>: el objeto conserva su forma; solo se mira que cada campo sea un V.
      let loose: boolean = false; let given: string = valueType; const checkedNode: number = bindingChild(n,kind == NodeKind.AsExpression ? EdgeRole.Expression : EdgeRole.Operand);
      if (kind == NodeKind.SatisfiesExpression && genericBase(valueType) == "Map" && this.kindOf(module,checkedNode) == NodeKind.ObjectLiteralExpression && this.attributeOf(module,checkedNode,AttributeKind.DeclaredType) != "") { loose = true; given = ""; }
      const actual: string = this.expression(module,checkedNode,given);
      if (loose) for (const edge of this.node(module,checkedNode).edges) if (edge.role == EdgeRole.Properties) { const item: number = this.childOf(module,edge.node,EdgeRole.Value); const found: string = this.expression(module,item,""); if (!this.compatible(found,genericArguments(valueType)[1])) this.report(module,item,"Tipo incompatible en satisfies: se esperaba '" + this.displayType(genericArguments(valueType)[1]) + "' y se encontró '" + this.displayType(found) + "'"); }
      // m.get(k) as V, it.next().value as K: si falta, el programa termina, como con el '!'.
      if (this.sharing && kind == NodeKind.AsExpression && genericBase(actual) == "Optional" && genericBase(valueType) != "Optional" && this.compatible(genericArguments(actual)[0],valueType)) {
        const present: number = this.addNode(module,NodeKind.UnaryExpression,checkedNode,[new AstAttribute(AttributeKind.Operator,"value!")],[new AstEdge(EdgeRole.Operand,checkedNode)]); this.setNode(module,id,n.kind,n.attributes,[new AstEdge(EdgeRole.Expression,present)]); this.expression(module,present,valueType); return valueType;
      }
      // COLORES as readonly string[], con COLORES un readonly ("a" | "b")[]: la lista de sus textos.
      if (this.sharing && kind == NodeKind.AsExpression && memoryMode(valueType) == "readonly" && memoryValue(valueType).endsWith("[]") && memoryValue(actual).endsWith("[]") && memoryValue(actual) != memoryValue(valueType) && literalType(semanticElement(memoryValue(actual))) && literalKind(semanticElement(memoryValue(actual))) == semanticElement(memoryValue(valueType))) {
return valueType;
      }
      if (actual == "undefined" && (genericBase(valueType) == "Optional" || looseType(valueType))) { this.requireType(module,bindingChild(n,kind == NodeKind.AsExpression ? EdgeRole.Expression : EdgeRole.Operand),actual,valueType); return valueType; }
      if (kind == NodeKind.AsExpression && (this.transferType(actual) || this.transferType(valueType)) && !this.compatible(actual,valueType)) this.report(module,id,"E4101: un cast no puede borrar ni fabricar ownership");
      if (kind == NodeKind.SatisfiesExpression && loose) return actual;
      if (kind == NodeKind.SatisfiesExpression) {
        this.literalRange(module,bindingChild(n,EdgeRole.Operand),valueType);
        let fits: boolean = this.compatible(actual,valueType);
        if (!fits && genericBase(valueType) == "Map" && genericArguments(valueType)[0] == "string" && this.nominalSymbol(memoryValue(actual)) >= 0) { let names: string[] = []; let types: string[] = []; let optionals: boolean[] = []; this.shapeFields(module,id,memoryValue(actual),names,types,optionals); fits = true; for (const part of types) if (!this.compatible(part,genericArguments(valueType)[1])) fits = false; }
        if (!fits) this.report(module,id,"Tipo incompatible en satisfies");
      }
      else if (memoryMode(valueType) == "readonly" && this.compatible(memoryValue(actual),memoryValue(valueType))) return valueType;
      else if (containsMemory(actual) || containsMemory(valueType)) this.report(module,id,"E4301: un cast no puede cambiar un contrato de memoria");
      return kind == NodeKind.SatisfiesExpression ? actual : valueType;
    }
    if (kind == NodeKind.TernaryExpression) {
      const condition: number = bindingChild(n,EdgeRole.Condition); this.truth(module,condition);
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      const yesNode: number = bindingChild(n,EdgeRole.ThenBranch); const noNode: number = bindingChild(n,EdgeRole.ElseBranch);
      this.narrowCondition(module,condition,true); const yes: string = this.expression(module,yesNode,expected);
      this.narrowedSymbols = symbols; this.narrowedTypes = types; this.narrowCondition(module,condition,false); const no: string = this.expression(module,noNode,expected);
      this.narrowedSymbols = symbols; this.narrowedTypes = types;
      this.invalidate(module,yesNode); this.invalidate(module,noNode);
      if (expected != "") { this.requireType(module,yesNode,yes,expected); this.requireType(module,noNode,no,expected); return expected; }
      if (yes == no) return yes;
      if (numericType(yes) && numericType(no)) { const promoted: string = nativeBinaryPromotion(yes,no,"+"); this.requireType(module,yesNode,yes,promoted); this.requireType(module,noNode,no,promoted); return promoted; }
      // c ? null : 3 es un T | undefined.
      if (yes != "!error" && no != "!error" && (yes == "undefined" || no == "undefined" || genericBase(yes) == "Optional" || genericBase(no) == "Optional") && !this.transferType(yes) && !this.transferType(no)) {
        const wide: string = this.eitherType(literalType(yes) ? literalKind(yes) : yes,literalType(no) ? literalKind(no) : no); this.requireType(module,yesNode,yes,wide); this.requireType(module,noNode,no,wide); return wide;
      }
      return joinTypes([yes,no],"|");
    }
    return this.unsupported(module,id,nodeKindName(kind));
  }
  caseKey(module: number, id: number, seen: number[]): string {
    if (id < 0) return ""; if (this.undefinedLiteral(module,id)) return "absent:" + this.attributeOf(module,id,AttributeKind.Name);
    if (this.result.files[module].exactIntegers[id] != "") return "number:" + this.result.files[module].exactIntegers[id];
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.LiteralExpression) {
      if (n.get(AttributeKind.LiteralType) == "boolean") return "boolean:" + n.get(AttributeKind.Value);
      if (n.get(AttributeKind.LiteralType) == "string") return "string:" + n.get(AttributeKind.Value);
      if (n.get(AttributeKind.LiteralType) == "number") {
        const raw: string = n.get(AttributeKind.Raw) == "" ? n.get(AttributeKind.Value) : n.get(AttributeKind.Raw);
        if (["i64","u64"].includes(this.result.files[module].types[id])) return "number:" + this.result.files[module].exactIntegers[id];
        const value = nativeNumericLiteral(raw); if (value.valid) return "number:" + numberToString(value.value);
      }
    }
    if (n.kind == NodeKind.UnaryExpression && ["-","+"].includes(n.get(AttributeKind.Operator))) {
      const key: string = this.caseKey(module,bindingChild(n,EdgeRole.Operand),seen);
      if (key.startsWith("number:")) {
        if (n.get(AttributeKind.Operator) == "-" && key != "number:0") { if (key.startsWith("number:-")) return "number:" + key.slice(8,key.length); return "number:-" + key.slice(7,key.length); }
        return key;
      }
    }
    let sid: number = this.reference(module,id); if (n.kind == NodeKind.MemberExpression) sid = this.result.files[module].members[id];
    if (sid >= 0) {
      sid = this.origin(sid); if (seen.includes(sid)) return "";
      const s = this.binding.symbols[sid]; if ((s.module) < 0) return ""; let next: number[] = seen; next.push(sid);
      if (s.kind == "EnumMember") return this.caseKey(s.module,this.childOf(s.module,s.node,EdgeRole.Value),next);
      if (s.kind == "VariableDeclaration" && this.attributeOf(s.module,s.node,AttributeKind.Mutable) != "true") return this.caseKey(s.module,this.childOf(s.module,s.node,EdgeRole.Initializer),next);
    } return "";
  }
  // #498: un campo ausente en un objeto o clase cuando el binding lleva valor por defecto.
  absentObjectMember(source: string, property: string): boolean {
    const bound: string = this.parameterBound(source);
    const resolved: string = bound == "" ? source : bound;
    if (resolved == "!error" || resolved == "!never") return false;
    const parts: string[] = splitTypes(resolved,"&");
    for (const part of parts) {
      const sid: number = this.nominalSymbol(part);
      if (sid < 0) return false;
      const kind: string = this.binding.symbols[sid].kind;
      if (kind != "InterfaceDeclaration" && kind != "ClassDeclaration") return false;
    }
    if (resolved == "ChildProcess" && ["stdin","stdout","stderr"].includes(property)) return false;
    if (resolved == "Request" && ["method","path","rawQuery","body"].includes(property)) return false;
    if (nativeBuiltinSignatures(resolved + "." + property).length > 0) return false;
    return this.memberSymbol(resolved,property) < 0;
  }
  destructure(module: number, id: number): void {
    let n: rc<AstNode> = this.node(module,id); let init: number = bindingChild(n,EdgeRole.Initializer);
    let context: string = this.annotation(module,id,n.get(AttributeKind.DeclaredType));
    // const [a, b] = x con x un Map, un Set, un generador o una clase con [Symbol.iterator]: de la lista de sus valores.
    if (n.get(AttributeKind.Pattern) == "array" && this.kindOf(module,init) != NodeKind.ArrayLiteralExpression) {
      const from: string = memoryValue(this.expression(module,init,context)); const own: number = this.nominalSymbol(from);
      if (this.iterableArray(from) != "" || (own >= 0 && this.memberSymbol(from,"__iterator") >= 0)) {
        init = this.wrapList(module,id,EdgeRole.Initializer,init); n = this.node(module,id);
      }
    }
    if (context == "" && n.get(AttributeKind.Pattern) == "array" && this.kindOf(module,init) == NodeKind.ArrayLiteralExpression && this.node(module,init).edges.length == 0) {
      let element: string = ""; let same: boolean = true;
      for (const e of n.edges) if (e.role == EdgeRole.ArrayBindings) {
        const b: rc<AstNode> = this.node(module,e.node); let text: string = this.annotation(module,e.node,b.get(AttributeKind.DeclaredType));
        const fallback: number = bindingChild(b,EdgeRole.DefaultValue); if (text == "" && fallback >= 0) text = this.expression(module,fallback,"");
        if (element == "") element = text; else if (text != element) same = false;
      }
      if (same && element != "") context = semanticArray(element);
    }
    // const { id } = params con un Record: los campos se leen por su clave.
    if (n.get(AttributeKind.Pattern) == "object" && this.graph.modules[module].refObjects && this.pure(module,init)) {
      const from: string = memoryValue(this.expression(module,init,context)); const element: string = genericBase(from) == "Map" && genericArguments(from)[0] == "string" ? genericArguments(from)[1] : "";
      if (element != "") {
        let names: string[] = []; let types: string[] = []; let optionals: boolean[] = []; let items: AstEdge[] = [];
        for (const edge of n.edges) if (edge.role == EdgeRole.ObjectBindings) {
          const name: string = this.attributeOf(module,edge.node,AttributeKind.Property); const absent: boolean = this.childOf(module,edge.node,EdgeRole.DefaultValue) >= 0; if (names.includes(name)) continue;
          const key: number = this.addNode(module,NodeKind.LiteralExpression,edge.node,[new AstAttribute(AttributeKind.LiteralType,"string"),new AstAttribute(AttributeKind.Value,name)],[]); const read: number = this.addNode(module,NodeKind.IndexExpression,edge.node,[],[new AstEdge(EdgeRole.Object,this.copyTree(module,init)),new AstEdge(EdgeRole.Index,key)]);
          items.push(new AstEdge(EdgeRole.Properties,this.addNode(module,NodeKind.ObjectProperty,edge.node,[new AstAttribute(AttributeKind.Key,name)],[new AstEdge(EdgeRole.Value,read)]))); names.push(name); types.push(absent ? this.optionalOf(element) : element); optionals.push(false);
        }
        context = this.openShape(module,init,names,types,optionals); init = this.addNode(module,NodeKind.ObjectLiteralExpression,init,[],items); let edges: AstEdge[] = []; for (const edge of n.edges) edges.push(edge.role == EdgeRole.Initializer ? new AstEdge(EdgeRole.Initializer,init) : edge); this.setNode(module,id,n.kind,n.attributes,edges); n = this.node(module,id);
      }
    }
    const source: string = memoryValue(this.expression(module,init,context));
    if (context != "") this.requireType(module,init,source,context);
    this.result.files[module].types[id] = source;
    let position: number = 0;
    for (const e of n.edges) if (e.role == EdgeRole.ArrayBindings || e.role == EdgeRole.ObjectBindings) {
      const b: rc<AstNode> = this.node(module,e.node); const sid: number = this.binding.files[module].declarations[e.node];
      const fallback: number = bindingChild(b,EdgeRole.DefaultValue); let actual: string = "!error";
      const declared: string = this.annotation(module,e.node,b.get(AttributeKind.DeclaredType));
      let absent: boolean = false;
      if (e.role == EdgeRole.ArrayBindings) {
        if (this.dynamics && dynamicType(source) && !semanticTuple(source)) { actual = this.dynamicItem(source); if (actual == "") actual = this.unknownUse(module,e.node,source); }
        else if (source.endsWith("[]")) actual = semanticElement(source);
        else if (fixedArraySize(source) >= 0) { actual = fixedArrayElement(source); if (position >= fixedArraySize(source) && fallback < 0) this.report(module,e.node,"Binding fuera del tamaño del array fijo"); }
        else if (semanticTuple(source)) {
          const items: string[] = splitTypes(source.slice(1,source.length-1),",");
          if (position < items.length) actual = items[position];
          else if (fallback >= 0) { absent = true; actual = this.expression(module,fallback,declared); }
          else this.report(module,e.node,"Binding fuera del tamaño de la tupla");
        } else this.report(module,e.node,"Destructuring de array requiere un array o tupla");
      } else {
        const property: string = b.get(AttributeKind.Property);
        if (fallback >= 0 && this.absentObjectMember(source,property)) {
          absent = true;
          actual = this.expression(module,fallback,declared);
        } else {
          actual = this.member(module,e.node,source,property);
          // #223: { b = 1 } sobre un campo b?: T: el valor por defecto cubre el undefined.
          if (fallback >= 0 && this.nulls && this.writtenAbsent(this.memberSymbol(source,property),"null")) this.report(module,e.node,"El valor por defecto de '" + property + "' no cubre null, solo undefined\nayuda: desestructura sin valor por defecto y usa ?? después");
          if (fallback >= 0 && genericBase(actual) == "Optional") actual = genericArguments(actual)[0];
        }
      }
      if (!absent && declared != "") this.requireType(module,e.node,actual,declared);
      const target: string = declared == "" ? actual : declared;
      if (target == "void") this.report(module,e.node,"Un binding no puede ser void");
      if (fallback >= 0) this.requireType(module,fallback,absent ? actual : this.expression(module,fallback,target),target);
      this.result.files[module].types[e.node] = target;
      if (sid >= 0) { this.result.symbolTypes[sid] = target; this.symbolStates[sid] = 2; }
      position = position + 1;
    }
  }
  // La variable de un for…of / for…in: el tipo de cada elemento de lo que se recorre.
  bindLoop(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const kind: NodeKind = n.kind;
    let source: number = bindingChild(n,kind == NodeKind.ForOfStatement ? EdgeRole.Iterable : EdgeRole.Target); if (kind == NodeKind.ForOfStatement) source = this.iterated(module,id,EdgeRole.Iterable,source);
    if (kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true") source = this.awaitedIterator(module,id,source);
    const container: string = memoryValue(this.expression(module,source,"")); let element: string = "!error";
    if (this.dynamics && dynamicType(container)) { element = kind == NodeKind.ForInStatement ? "string" : this.dynamicItem(container); if (element == "" || (looseType(container) && container != "any")) { this.unknownUse(module,source,container); element = "!error"; } if (n.get(AttributeKind.Await) == "true") element = "Promise<" + element + ">"; }
    else if (container.endsWith("[]")) element = semanticElement(container);
    else if (fixedArraySize(container) >= 0) element = fixedArrayElement(container);
    else if (container == "string" && kind == NodeKind.ForOfStatement) element = "string";
    else if (genericBase(container) == "Map") element = "[" + genericArguments(container).join(",") + "]";
    else if (typedArrayElement(container) != "" && kind == NodeKind.ForOfStatement) element = typedArrayElement(container);
    else if (genericBase(container) == "Set" && kind == NodeKind.ForOfStatement) element = genericArguments(container)[0];
    else if (genericBase(container) == "Generator" && kind == NodeKind.ForOfStatement) element = genericArguments(container)[0];
    else if (genericBase(container) == "AsyncGenerator" && kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true") element = "Promise<" + genericArguments(container)[0] + ">";
    else if (genericBase(container) == "AsyncGenerator") this.report(module,source,"E3020: Un AsyncGenerator se recorre con for await (const x of g)");
    else {
      const shownContainer: string = this.displayType(container);
      this.report(
        module,
        source,
        "E3020: El tipo '" + shownContainer + "' no es iterable"
          + catalogArg("tipo", shownContainer)
          + (container == "number" ? catalogVariant("numero") : "")
      );
    }
    if (kind == NodeKind.ForInStatement && !(this.dynamics && dynamicType(container))) { if (genericBase(container) == "Map") element = genericArguments(container)[0]; else element = "number"; }
    if (n.get(AttributeKind.Await) == "true") {
      this.awaitContext(module,id);
      if (genericBase(element) != "Promise") this.report(module,source,"for await requiere elementos Promise<T>");
      else element = genericArguments(element)[0];
    }
    const binding: number = bindingChild(n,EdgeRole.Binding); const sid: number = this.binding.files[module].declarations[binding];
    const declared: string = this.annotation(module,binding,this.attributeOf(module,binding,AttributeKind.DeclaredType));
    if (declared != "") this.requireType(module,binding,element,declared);
    if (n.get(AttributeKind.Await) == "true" && borrowedType(declared)) this.report(module,binding,"E4203: el resultado de for await necesita almacenamiento local por valor");
    if (n.get(AttributeKind.Await) != "true" && this.transferType(element) && memoryMode(declared) != "constRef") this.report(module,binding,"E4101: iterar un elemento con ownership requiere constRef");
    const valueType: string = declared == "" ? element : declared;
    this.result.files[module].types[binding] = valueType; if (sid >= 0) { this.result.symbolTypes[sid] = valueType; this.symbolStates[sid] = 2; }
  }
  // Como TypeScript, una variable sigue estrechada en un bucle si todo lo que el bucle le asigna lo
  // está (n = n.izq tras comprobarlo). Se supone que sí y, si no, el bucle se comprueba otra vez.
  loopStatement(module: number, id: number, returns: string, loop: number): void {
    const before: number[] = this.narrowedSymbols; const beforeTypes: string[] = this.narrowedTypes; this.invalidate(module,id); const base: number[] = this.narrowedSymbols; const baseTypes: string[] = this.narrowedTypes; let guesses: number[] = [];
    for (const sid of before) if (sid >= 0 && !guesses.includes(sid) && this.latestType(base,baseTypes,sid) == "" && this.latestType(before,beforeTypes,sid) != this.symbolType(sid,module,id)) guesses.push(sid);
    if (guesses.length == 0) { this.loopReady = true; this.statement(module,id,returns,loop); return; }
    const outer: number[] = this.assumed; const outerBroken: number[] = this.broken; const reported: number = this.result.diagnostics.length; this.assumed = outer.concat(guesses); this.broken = [];
    for (const sid of guesses) { this.narrowedSymbols.push(sid); this.narrowedTypes.push(this.latestType(before,beforeTypes,sid)); }
    this.loopReady = true; this.statement(module,id,returns,loop); let wrong: boolean = false; for (const sid of guesses) if (this.broken.includes(sid)) wrong = true;
    if (wrong) {
      while (this.result.diagnostics.length > reported) this.result.diagnostics.pop(); this.unchecked(module,id); this.narrowedSymbols = base; this.narrowedTypes = baseTypes;
      this.assumed = outer; this.loopReady = true; this.statement(module,id,returns,loop);
    }
    const found: number[] = this.broken; this.assumed = outer; this.broken = outerBroken; for (const sid of found) if (outer.includes(sid)) this.broken.push(sid);
  }
  // Deja un trozo de código como si no se hubiera comprobado.
  unchecked(module: number, id: number): void {
    this.result.files[module].states[id] = 0; this.result.files[module].types[id] = ""; this.result.files[module].conversions[id] = ""; this.result.files[module].signatures[id] = ""; this.result.files[module].receivers[id] = ""; this.result.files[module].members[id] = -1; this.result.files[module].selected[id] = -1; this.result.files[module].selectedModules[id] = -1; this.result.files[module].argumentParameters[id] = -1;
    if (this.result.files[module].settled.has(id)) this.result.files[module].settled.delete(id);
    const declared: number = this.binding.files[module].declarations[id]; if (declared >= 0 && localBinding(this.binding.symbols[declared].kind)) { this.result.symbolTypes[declared] = ""; this.symbolStates[declared] = 0; }
    for (const edge of this.node(module,id).edges) this.unchecked(module,edge.node);
  }
  statement(module: number, id: number, returns: string, loop: number): void {
    this.sharing = this.graph.modules[module].refObjects; this.nodeVariance = this.graph.modules[module].nodeMode;
    const n: rc<AstNode> = this.node(module,id); const kind: NodeKind = n.kind;
    if (kind == NodeKind.ModuleHeaderDeclaration) return;
    if (kind == NodeKind.Program || kind == NodeKind.BlockStatement) {
      for (const e of n.edges) if (e.role == EdgeRole.Statements) this.statement(module,e.node,returns,loop);
      return;
    }
    if (kind == NodeKind.VariableDeclaration || kind == NodeKind.UsingDeclaration) {
      if (n.get(AttributeKind.Pattern) != "") { this.destructure(module,id); return; }
      const sid: number = this.binding.files[module].declarations[id]; const valueType: string = this.symbolType(sid,module,id);
      if (valueType == "void") this.report(module,id,"Una variable no puede ser void");
      const init: number = bindingChild(n,EdgeRole.Initializer);
      if (init < 0) { if (genericBase(valueType) != "Optional" && !looseType(valueType)) this.report(module,id,"La variable necesita un valor inicial: solo un T | undefined puede empezar sin valor"); this.result.files[module].types[id] = valueType; return; }
      const initial: string = this.expression(module,init,valueType); this.requireType(module,init,initial,valueType); this.result.files[module].types[id] = valueType;
      this.sharing = this.graph.modules[module].refObjects; this.nodeVariance = this.graph.modules[module].nodeMode; if (this.assignedType(valueType,initial) != valueType) { this.narrowedSymbols.push(sid); this.narrowedTypes.push(this.assignedType(valueType,initial)); }
      return;
    }
    // Deduciendo un retorno: los return de una función o clase de dentro no son los suyos.
    if (returns == "!collect" && (isCallableNodeKind(kind) || kind == NodeKind.ClassDeclaration || kind == NodeKind.InterfaceDeclaration)) return;
    if (isCallableNodeKind(kind)) {
      const deduced: boolean = kind != NodeKind.ArrowFunctionExpression && n.get(AttributeKind.ReturnType) == ""; const reported: number = this.result.diagnostics.length;
      const outerSwitches: number = this.switches; this.switches = 0;
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes; this.narrowedSymbols = []; this.narrowedTypes = [];
      if (kind == NodeKind.ArrowFunctionExpression) { const key: string = numberToString(module) + ":" + numberToString(id); this.narrowedSymbols = this.arrowSymbols.get(key) ?? []; this.narrowedTypes = this.arrowTypes.get(key) ?? []; }
      const valueType: string = this.signature(module,id); this.result.files[module].types[id] = valueType;
      const declared: number = this.binding.files[module].declarations[id];
      if (declared >= 0) this.symbolType(declared,module,id);
      if (declared >= 0 && (kind == NodeKind.FunctionDeclaration || kind == NodeKind.ClassMethod)) this.repeatedSignature(module,id,declared,valueType);
      for (const edge of n.edges) {
        if (edge.role == EdgeRole.Params) {
          const param: rc<AstNode> = this.node(module,edge.node); const pt: string = this.parameterType(module,edge.node); if (pt == "void" || pt == "Optional<void>") this.report(module,edge.node,"Un parámetro no puede ser void"); this.result.files[module].types[edge.node] = pt;
          if (param.get(AttributeKind.Variadic) == "true") {
            let last: number = -1; for (const item of n.edges) if (item.role == EdgeRole.Params) last = item.node;
            if (last != edge.node || functionClose(pt) >= 0 || (!pt.endsWith("[]") && genericBase(pt) != "pack") || param.get(AttributeKind.Optional) == "true" || bindingChild(param,EdgeRole.DefaultValue) >= 0) this.report(module,edge.node,"Un parámetro rest requiere un array, debe ser el último y no admite default ni optional");
          }
          const value: number = bindingChild(param,EdgeRole.DefaultValue); if (value >= 0) this.requireType(module,value,this.expression(module,value,pt),pt);
        }
        if (edge.role == EdgeRole.TypeParameters) {
          const parameter: rc<AstNode> = this.node(module,edge.node);
          if (parameter.get(AttributeKind.Variadic) == "true") {
            const token: string = "@" + numberToString(this.binding.files[module].declarations[edge.node]); let count: number = 0; let last: number = -1;
            for (const item of n.edges) {
              if (item.role == EdgeRole.TypeParameters) last = item.node;
              if (item.role == EdgeRole.Params) {
                const param: rc<AstNode> = this.node(module,item.node); const input: string = this.annotation(module,item.node,param.get(AttributeKind.Type));
                if (input == token && param.get(AttributeKind.Variadic) == "true") count = count + 1;
                else if (replaceType(input,token,"!pack") != input) this.report(module,item.node,"Un pack sólo puede usarse como tipo de su parámetro rest");
              }
            }
            if (last != edge.node || count != 1 || parameter.get(AttributeKind.Constraint) != "" || parameter.get(AttributeKind.Default) != "") this.report(module,edge.node,"Un pack debe ser el último parámetro de tipo y necesita un único rest correspondiente, sin constraint ni default");
            if (replaceType(functionReturn(valueType),token,"!pack") != functionReturn(valueType)) this.report(module,id,"Un pack no puede usarse como tipo de retorno");
          }
          if (parameter.get(AttributeKind.Constraint) != "") this.annotation(module,edge.node,parameter.get(AttributeKind.Constraint));
          if (parameter.get(AttributeKind.Default) != "") this.annotation(module,edge.node,parameter.get(AttributeKind.Default));
        }
      }
      if (this.asynchronous(module,id)) for (const edge of n.edges) if (edge.role == EdgeRole.Params && borrowedType(this.parameterType(module,edge.node))) this.report(module,edge.node,"E4204: una tarea async no puede almacenar un parámetro prestado sin duración demostrada");
      if (n.kind == NodeKind.ClassMethod && operatorMethodNames().includes(n.get(AttributeKind.Name))) {
        const op: string = n.get(AttributeKind.Name); let count: number = 0; for (const edge of n.edges) if (edge.role == EdgeRole.Params) count = count + 1;
        const arity: string = op == "!" ? "0" : op == "-" ? "0 (unario) o 1" : op == "[]=" ? "2 (índice y valor)" : "1";
        if (!(op == "!" ? count == 0 : op == "-" ? count <= 1 : op == "[]=" ? count == 2 : count == 1)) this.report(module,id,"El operador \"" + op + "\" recibe " + arity + " parámetro(s), no " + numberToString(count));
        if (this.asynchronous(module,id)) this.report(module,id,"Un operador no puede ser async");
        if (["==","!=","<","<=",">",">=","!"].includes(op) && functionReturn(valueType) != "boolean") this.report(module,id,"El operador \"" + op + "\" tiene que devolver boolean");
      }
      let bodyReturns: string = this.asynchronous(module,id) && genericBase(functionReturn(valueType)) == "Promise" ? genericArguments(functionReturn(valueType))[0] : functionReturn(valueType);
      // #240: un function* devuelve Generator<T>; su cuerpo hace yield de T y termina sin valor.
      const generator: boolean = n.get(AttributeKind.Generator) == "true"; let yielded: string = "";
      if (generator) {
        const wanted: string = this.asynchronous(module,id) ? "AsyncGenerator" : "Generator";
        if (genericBase(functionReturn(valueType)) != wanted) this.report(module,id,this.asynchronous(module,id) ? "Un async function* tiene que devolver AsyncGenerator<T>, AsyncIterable<T> o AsyncIterableIterator<T>" : "Un function* tiene que devolver Generator<T>, Iterable<T> o IterableIterator<T>");
        else yielded = genericArguments(functionReturn(valueType))[0];
        bodyReturns = "void";
        for (const edge of n.edges) if (edge.role == EdgeRole.Params && borrowedType(this.parameterType(module,edge.node))) this.report(module,edge.node,"E4204: un generador no puede guardar un parámetro prestado: vive más que la llamada\nayuda: recibe el valor por copia");
      }
      this.yieldTypes.push(generator ? yielded : "");
      const generatorArgs: string[] = generator ? genericArguments(functionReturn(valueType)) : []; this.sentTypes.push(generatorArgs.length > 1 ? generatorArgs[1] : "");
      const body: number = bindingChild(n,EdgeRole.Body);
      if (body >= 0) {
        if (this.kindOf(module,body) == NodeKind.BlockStatement) {
          this.statement(module,body,bodyReturns,0);
          if (bodyReturns == "never" && !this.alwaysReturns(module,body)) this.report(module,id,"Una función que devuelve never no puede terminar\nayuda: acaba con un bucle infinito (while (true)) o llamando a otra función never, como process.exit");

        } else if (bodyReturns == "void" && kind == NodeKind.ArrowFunctionExpression && n.get(AttributeKind.ReturnType) == "" && !this.asynchronous(module,id)) this.expression(module,body,"");
        else {
          let value: number = body; this.expression(module,body,bodyReturns); if (genericBase(bodyReturns) != "Promise") value = this.awaitedValue(module,id,EdgeRole.Body,body);
          this.requireType(module,value,this.result.files[module].types[value],bodyReturns);
        }
      }
      if (deduced && functionReturn(valueType) == "!error") {
        if ((this.deduceFailed.get(numberToString(module) + ":" + numberToString(id)) ?? "") == "recursive") this.reportUndeduced(module,id,true);
        else if (this.result.diagnostics.length == reported) { this.undeducedModules.push(module); this.undeducedNodes.push(id); }
      }
      this.yieldTypes.pop(); this.sentTypes.pop(); this.switches = outerSwitches; this.narrowedSymbols = symbols; this.narrowedTypes = types; return;
    }
    if (kind == NodeKind.ReturnStatement) {
      if (returns == "") this.report(module,id,"return fuera de una función");
      if (returns == "!collect") { this.collectReturn(module,bindingChild(n,EdgeRole.Value)); return; }
      // Su retorno no se pudo deducir: se comprueba el valor y el error sale en la función.
      if (returns == "!error") { const failed: number = bindingChild(n,EdgeRole.Value); if (failed >= 0) this.expression(module,failed,""); return; }
      if (returns == "never") { this.report(module,id,"Una función que devuelve never no puede hacer return"); return; }
      const value: number = bindingChild(n,EdgeRole.Value);
      // Como en TypeScript: return; vale donde se devuelve T | undefined, y return undefined; donde se devuelve void.
      if (value < 0 && genericBase(returns) == "Optional") return;
      const task: boolean = genericBase(returns) != "Promise" && value >= 0 && this.kindOf(module,value) == NodeKind.TernaryExpression && this.childOf(module,id,EdgeRole.Operand) >= 0 && this.branchPromise(module,value);
      const actual: string = this.expression(module,value,task ? "Promise<" + returns + ">" : returns); if (returns == "void" && actual == "undefined" && this.kindOf(module,value) == NodeKind.IdentifierExpression) return;
      if (genericBase(actual) == "Promise" && genericBase(returns) != "Promise") { const waited: number = this.awaitedValue(module,id,EdgeRole.Value,value); if (waited != value) { this.requireType(module,waited,this.result.files[module].types[waited],returns); return; } }
      this.requireType(module,value < 0 ? id : value,actual,returns); return;
    }
    if (kind == NodeKind.DeleteStatement) {
      const target: number = bindingChild(n,EdgeRole.Target); const index: rc<AstNode> = this.node(module,target);
      const object: number = bindingChild(index,EdgeRole.Object); const key: number = bindingChild(index,EdgeRole.Index);
      const container: string = memoryValue(this.expression(module,object,""));
      if (this.dynamics && dynamicType(container)) { if (looseType(container) && container != "any") this.unknownUse(module,object,container); if (key >= 0) this.requireDynamic(module,key,this.expression(module,key,"")); this.forgetPaths(); return; }
      // delete o.x, con x opcional, es o.x = undefined: un campo opcional sin valor no existe.
      if (!["Map","Set"].includes(genericBase(container)) && !container.endsWith("[]") && !container.startsWith("!") && key >= 0 && this.kindOf(module,key) == NodeKind.LiteralExpression && this.memberSymbol(container,this.attributeOf(module,key,AttributeKind.Value)) >= 0) {
        this.setNode(module,target,NodeKind.MemberExpression,[new AstAttribute(AttributeKind.Optional,"false"),new AstAttribute(AttributeKind.Member,this.attributeOf(module,key,AttributeKind.Value))],[new AstEdge(EdgeRole.Object,object)]);
        const none: number = this.addNode(module,NodeKind.IdentifierExpression,id,[new AstAttribute(AttributeKind.Name,"undefined")],[]); this.binding.files[module].valueTargets[none] = this.lookup(this.binding.files[module].nodeScopes[id],"undefined",false);
        const store: number = this.addNode(module,NodeKind.AssignmentExpression,id,[],[new AstEdge(EdgeRole.Target,target),new AstEdge(EdgeRole.Value,none)]); this.setNode(module,id,NodeKind.ExpressionStatement,[],[new AstEdge(EdgeRole.Expression,store)]);
        this.statement(module,id,returns,loop); return;
      }
      let keyType: string = "!error";
      if (["Map","Set"].includes(genericBase(container))) keyType = genericArguments(container)[0];
      else if (container.endsWith("[]")) keyType = "number";
      else this.report(module,id,"delete requiere Map, Set, array dinámico o un campo opcional");
      this.requireType(module,key,this.expression(module,key,keyType),keyType); this.writableTarget(module,object,true); return;
    }
    if (kind == NodeKind.ExpressionStatement) {
      const expression: number = bindingChild(n,EdgeRole.Expression); this.expression(module,expression,"");
      // #231: tras f(v) con `asserts x is T`, v es T en el resto del bloque.
      if (this.kindOf(module,expression) == NodeKind.CallExpression) this.narrowPredicate(module,expression,true,true);
      return;
    }
    if (kind == NodeKind.ThrowStatement || kind == NodeKind.TryStatement) {
      if (!this.graph.modules[module].exceptions) this.report(module,id,"E4501: '" + (kind == NodeKind.ThrowStatement ? "throw" : "try") + "' necesita el modo con excepciones\nayuda: compila con --exceptions o pon \"compiler\": { \"exceptions\": true } en estatic.config.json; sin él, devuelve Result<T, Error>" + catalogArg("palabra",kind == NodeKind.ThrowStatement ? "throw" : "try"));
      if (kind == NodeKind.ThrowStatement) {
        const value: number = bindingChild(n,EdgeRole.Value); const wanted: string = this.annotation(module,id,"Error"); const thrown: string = this.expression(module,value,"");
        if (!this.compatible(memoryValue(thrown),wanted)) this.report(module,value,"E4502: Solo se puede lanzar un Error, no '" + this.displayType(thrown) + "'\nayuda: throw new Error(…)" + catalogArg("tipo",this.displayType(thrown)));
        this.result.files[module].types[id] = wanted; return;
      }
      this.result.files[module].types[id] = this.annotation(module,id,"Error");
      // Lo que se sabía antes vale al entrar en cada parte, menos lo que el try pueda haber cambiado.
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      for (const role of [EdgeRole.Body,EdgeRole.Handler,EdgeRole.Finalizer]) { const part: number = bindingChild(n,role); if (part < 0) continue; if (role != EdgeRole.Body) this.invalidate(module,id); this.statement(module,part,returns,loop); this.narrowedSymbols = symbols; this.narrowedTypes = types; }
      this.invalidate(module,id); return;
    }
    // El cuerpo se repite: lo que cambia dentro ya no se sabe al empezar otra vuelta.
    if (!this.sharing && (kind == NodeKind.WhileStatement || kind == NodeKind.ForStatement || kind == NodeKind.ForOfStatement || kind == NodeKind.ForInStatement)) this.invalidate(module,id);
    if (kind == NodeKind.ForOfStatement || kind == NodeKind.ForInStatement) {
      this.bindLoop(module,id);
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      this.statement(module,bindingChild(n,EdgeRole.Body),returns,loop+1); this.narrowedSymbols = symbols; this.narrowedTypes = types; return;
    }
    if (kind == NodeKind.IfStatement) {
      const condition: number = bindingChild(n,EdgeRole.Condition); this.truth(module,condition);
      const yes: number = bindingChild(n,EdgeRole.ThenBranch); const no: number = bindingChild(n,EdgeRole.ElseBranch);
      if (n.get(AttributeKind.Form) == "comptime") {
        const cv: number = evalMetaStaticBool(this.graph,this.binding,this.result.files[module],module,condition);
        if (cv == 1) {
          this.result.files[module].types[id] = "!comptime-then";
          if (yes >= 0) this.statement(module,yes,returns,loop);
          return;
        }
        if (cv == 0) {
          this.result.files[module].types[id] = "!comptime-else";
          if (no >= 0) this.statement(module,no,returns,loop);
          return;
        }
        if (!containsGenericMeta(this.graph,this.result.files[module],module,condition)) {
          this.report(module,condition,"COMPTIME_IF_NONCONST: if comptime requiere una condición evaluable en tiempo de compilación");
        }
      }
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      this.narrowCondition(module,condition,true); if (yes >= 0) this.statement(module,yes,returns,loop); const yesSymbols: number[] = this.narrowedSymbols; const yesTypes: string[] = this.narrowedTypes;
      this.narrowedSymbols = symbols; this.narrowedTypes = types; this.narrowCondition(module,condition,false); if (no >= 0) this.statement(module,no,returns,loop); const noSymbols: number[] = this.narrowedSymbols; const noTypes: string[] = this.narrowedTypes;
      this.narrowedSymbols = symbols; this.narrowedTypes = types;
      this.afterIf(module,condition,yes,no); this.sharing = this.graph.modules[module].refObjects; this.nodeVariance = this.graph.modules[module].nodeMode;
      if (this.sharing && !this.leaves(module,yes) && !this.leaves(module,no)) this.joinBranches(yesSymbols,yesTypes,noSymbols,noTypes);
      return;
    }
    // En la segunda vuelta puede valer ya otra cosa lo que el bucle asigna.
    if (this.sharing && [NodeKind.WhileStatement,NodeKind.ForStatement,NodeKind.ForOfStatement,NodeKind.ForInStatement].includes(kind)) { if (!this.loopReady) { this.loopStatement(module,id,returns,loop); return; } this.loopReady = false; }
    if (kind == NodeKind.WhileStatement || kind == NodeKind.ForStatement) {
      const condition: number = bindingChild(n,EdgeRole.Condition); if (condition >= 0) this.truth(module,condition);
      const init: number = bindingChild(n,EdgeRole.Initializer); if (init >= 0) this.statement(module,init,returns,loop);
      const update: number = bindingChild(n,EdgeRole.Increment); if (update >= 0) this.expression(module,update,"");
      const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes; let leaves: boolean = false;
      if (condition >= 0) this.narrowCondition(module,condition,true);
      for (const e of n.edges) if (e.role == EdgeRole.Body || e.role == EdgeRole.ThenBranch || e.role == EdgeRole.ElseBranch) { this.statement(module,e.node,returns,loop + 1); if (this.containsBreak(module,e.node)) leaves = true; }
      // Al salir, la condición es falsa (salvo que se salga con break).
      this.narrowedSymbols = symbols; this.narrowedTypes = types; if (condition >= 0 && !leaves) this.narrowCondition(module,condition,false); return;
    }
    if (kind == NodeKind.SwitchStatement) {
      const value: number = bindingChild(n,EdgeRole.Discriminant); const declared: string = this.expression(module,value,""); const optional: boolean = genericBase(memoryValue(declared)) == "Optional"; const valueType: string = optional ? genericArguments(memoryValue(declared))[0] : declared;
      const nominal: number = this.nominalSymbol(valueType); const enumType: boolean = nominal >= 0 && this.binding.symbols[nominal].kind == "EnumDeclaration";
      const literals: boolean = this.literalKeys(memoryValue(valueType)).length > 0;
      const dynamicSwitch: boolean = this.dynamics && looseType(memoryValue(valueType));
      if (!dynamicSwitch && !numericType(valueType) && valueType != "string" && !enumType && !literals) this.report(module,value,"switch requiere un número, string, boolean o enum");
      let labels: string[] = []; this.switches = this.switches + 1;
      for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) {
        const clause: rc<AstNode> = this.node(module,edge.node);
        for (const item of clause.edges) if (item.role == EdgeRole.Labels) {
          if (this.undefinedLiteral(module,item.node)) { this.result.files[module].types[item.node] = "undefined"; this.result.files[module].states[item.node] = 2; if (!optional && !dynamicSwitch) this.report(module,item.node,"'" + this.attributeOf(module,item.node,AttributeKind.Name) + "' no puede darse aquí: '" + this.displayType(declared) + "' siempre tiene valor"); }
          else this.requireType(module,item.node,this.expression(module,item.node,valueType),valueType);
          const key: string = this.caseKey(module,item.node,[]);
          this.result.files[module].caseValues[item.node] = key;
          if (key == "") this.report(module,item.node,"Una etiqueta case requiere una constante conocida");
          else if (labels.includes(key)) this.report(module,item.node,"Etiqueta case duplicada"); else labels.push(key);
        }
      }
      this.switchCoverage(module,id,declared); const symbols: number[] = this.narrowedSymbols; const types: string[] = this.narrowedTypes;
      for (const edge of n.edges) if (edge.role == EdgeRole.Clauses) {
        if (this.dynamics) this.narrowTypeofClause(module,id,edge.node); this.narrowClause(module,id,edge.node); this.narrowAbsent(module,id,edge.node);
        for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Body) this.statement(module,item.node,returns,loop);
        this.narrowedSymbols = symbols; this.narrowedTypes = types;
      }
      this.afterSwitch(module,id); this.switches = this.switches - 1; return;
    }
    if (kind == NodeKind.BreakStatement || kind == NodeKind.ContinueStatement) {
      if (loop == 0 && (kind == NodeKind.ContinueStatement || this.switches == 0)) {
        const kw: string = kind == NodeKind.BreakStatement ? "break" : "continue";
        this.report(module,id,"E3023: '" + kw + "' solo se puede usar dentro de un bucle" + catalogArg("palabra", kw));
      }
      return;
    }
    if (!this.literalsReady && kind == NodeKind.InterfaceDeclaration && this.literalInterface(module,id)) { this.deferredModules.push(module); this.deferredNodes.push(id); return; }
    if (kind == NodeKind.ClassDeclaration || kind == NodeKind.InterfaceDeclaration) {
      if (n.get(AttributeKind.Extends) != "" || n.get(AttributeKind.Implements) != "") this.contracts(module,id);
      if (this.hierarchy && kind == NodeKind.ClassDeclaration && n.get(AttributeKind.Extends) != "") this.childContract(module,id);
      for (const edge of n.edges) {
        if (edge.role == EdgeRole.TypeParameters) { const p: rc<AstNode> = this.node(module,edge.node); if (p.get(AttributeKind.Variadic) == "true") this.report(module,id,"Los packs de tipos sólo se admiten en funciones"); }
        if (edge.role == EdgeRole.Fields) {
          const field: rc<AstNode> = this.node(module,edge.node); const inferred: boolean = field.get(AttributeKind.Type).startsWith("$valueof$") && this.binding.files[module].declarations[edge.node] >= 0; const valueType: string = inferred ? this.symbolType(this.binding.files[module].declarations[edge.node],module,edge.node) : this.annotation(module,edge.node,field.get(AttributeKind.Type)); if (valueType == "void" || (inferred && kind == NodeKind.ClassDeclaration && valueType == "undefined")) this.report(module,edge.node,"Un campo no puede ser " + valueType); this.result.files[module].types[edge.node] = valueType;
          const value: number = bindingChild(field,EdgeRole.DefaultValue); if (value >= 0) this.requireType(module,value,this.expression(module,value,valueType),valueType);
        }
        if (edge.role == EdgeRole.Methods) this.statement(module,edge.node,returns,0);
      } return;
    }
    if (kind == NodeKind.TypeAliasDeclaration) { this.symbolType(this.binding.files[module].declarations[id],module,id); return; }
    if (kind == NodeKind.UnionDeclaration) {
      for (const edge of n.edges) if (edge.role == EdgeRole.Variants) {
        const sid: number = this.binding.files[module].declarations[edge.node]; this.result.files[module].types[edge.node] = this.symbolType(sid,module,edge.node);
        for (const field of this.node(module,edge.node).edges) if (field.role == EdgeRole.Bindings) {
          const binding: number = this.binding.files[module].declarations[field.node]; if (binding >= 0) this.result.files[module].types[field.node] = this.symbolType(binding,module,field.node);
        }
      } return;
    }
    if (kind == NodeKind.EnumDeclaration) {
      const sid: number = this.binding.files[module].declarations[id]; this.symbolType(sid,module,id);
      for (const edge of n.edges) if (edge.role == EdgeRole.Members) {
        const member: number = this.binding.files[module].declarations[edge.node]; const value: number = this.childOf(module,edge.node,EdgeRole.Value);
        this.result.files[module].types[edge.node] = this.symbolType(member,module,edge.node);
        if (value >= 0) { this.expression(module,value,""); if (n.get(AttributeKind.Underlying) == "number") this.literalRange(module,value,"i32"); }
      } return;
    }
    if (kind == NodeKind.ExportDefaultDeclaration) {
      const declaration: number = bindingChild(n,EdgeRole.Declaration);
      if (isExpressionNodeKind(this.kindOf(module,declaration))) this.expression(module,declaration,""); else this.statement(module,declaration,returns,loop); return;
    }
    if ([NodeKind.ImportDeclaration,NodeKind.ExportAllDeclaration,NodeKind.ExportNamedDeclaration].includes(kind)) return;
    this.unsupported(module,id,nodeKindName(kind));
  }
  decorator(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const name: string = n.get(AttributeKind.Name); const target: number = this.binding.files[module].parents[id]; const owner: rc<AstNode> = this.node(module,target);
    if (!["cpp_native","cpp_name","cpp_type","cpp_drogon","cppgen","etsgen","comptime","deprecated","sealed","include","link","dlexport","derive"].includes(name)) { this.report(module,id,"Decorador desconocido o sin contrato nativo: @" + name); return; }
    let item: NativeDecorator = new NativeDecorator(module,id,target,name); let valid: boolean = true;
    for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
      const argument: rc<AstNode> = this.node(module,edge.node); this.expression(module,edge.node,"");
      if (argument.kind != NodeKind.LiteralExpression || argument.get(AttributeKind.LiteralType) != "string") { this.report(module,edge.node,"Un argumento de decorador debe ser un literal string"); valid = false; }
      else item.arguments.push(argument.get(AttributeKind.Value));
    }
    if (name == "etsgen" || name == "cppgen") {
      if (owner.kind != NodeKind.FunctionDeclaration || this.asynchronous(module,target) || item.arguments.length != 0 || functionReturn(this.signature(module,target)) != "string") { this.report(module,id,"@"+name+" requiere una función síncrona que devuelva string, sin argumentos de decorador"); valid = false; }
    // @cpp_name en una función es el nombre anterior de @cpp_native.
    } else if (name == "cpp_native" || (name == "cpp_name" && owner.kind == NodeKind.FunctionDeclaration)) {
      const symbol: string = item.arguments.length == 1 ? item.arguments[0] : "";
      const parts: string[] = symbol.split("::");
      let validSymbol: boolean = parts.length > 0;
      for (const part of parts) {
        if (part.length == 0) { validSymbol = false; continue; }
        const allowedFirst: string = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_";
        const allowedRest: string = allowedFirst + "0123456789";
        if (!allowedFirst.includes(part.charAt(0))) validSymbol = false;
        for (let k: number = 1; k < part.length; k = k + 1) {
          if (!allowedRest.includes(part.charAt(k))) validSymbol = false;
        }
      }
      if (owner.kind != NodeKind.FunctionDeclaration || this.asynchronous(module,target) || item.arguments.length != 1 || !validSymbol) { this.report(module,id,"@"+name+" requiere una función síncrona y un símbolo C++ literal válido"); valid = false; }
      item.name = "cpp_native";
    } else if (name == "cpp_name" || name == "cpp_type") {
      const allowed: boolean = name == "cpp_type" ? owner.kind == NodeKind.InterfaceDeclaration : [NodeKind.FunctionDeclaration,NodeKind.InterfaceMethod,NodeKind.ClassMethod].includes(owner.kind);
      if (!allowed || item.arguments.length != 1 || item.arguments[0] == "") { this.report(module,id,"@"+name+" requiere un nombre externo literal y una declaración compatible"); valid = false; }
    } else if (name == "cpp_drogon") {
      const sid: number = this.binding.files[module].declarations[target];
      if (owner.kind != NodeKind.VariableDeclaration || item.arguments.length != 0 || sid < 0 || this.symbolType(sid,module,target) != "Server") { this.report(module,id,"@cpp_drogon requiere una variable Server y no recibe argumentos"); valid = false; }
    } else if (name == "comptime") {
      if (owner.kind != NodeKind.FunctionDeclaration || this.asynchronous(module,target) || item.arguments.length != 0) { this.report(module,id,"@comptime requiere una función síncrona sin argumentos de decorador"); valid = false; }
    } else if (name == "dlexport") {
      // @dlexport("nombre"): la función se exporta con ese símbolo C desde una librería dinámica (--shared).
      const symbol: string = item.arguments.length == 1 ? item.arguments[0] : "";
      let validSymbol: boolean = symbol.length > 0;
      const allowedFirst: string = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_";
      const allowedRest: string = allowedFirst + "0123456789";
      if (validSymbol && !allowedFirst.includes(symbol.charAt(0))) validSymbol = false;
      for (let k: number = 1; k < symbol.length; k = k + 1) { if (!allowedRest.includes(symbol.charAt(k))) validSymbol = false; }
      if (owner.kind != NodeKind.FunctionDeclaration || this.asynchronous(module,target) || item.arguments.length != 1 || !validSymbol) { this.report(module,id,"@dlexport requiere una función síncrona y un nombre de símbolo C literal válido"); valid = false; }
    } else if (name == "sealed") { if (owner.kind != NodeKind.ClassDeclaration || item.arguments.length != 0) { this.report(module,id,"@sealed requiere una clase y no admite argumentos"); valid = false; } }
    else if (name == "derive") { if (owner.kind != NodeKind.ClassDeclaration || item.arguments.length == 0) { this.report(module,id,"@derive requiere una clase y al menos un trait (Debug, Eq, Clone, Json)"); valid = false; } }
    else if (name == "include" || name == "link") { if (owner.kind != NodeKind.ModuleHeaderDeclaration || item.arguments.length != 1) { this.report(module,id,"@" + name + " requiere un único string en la cabecera del módulo"); valid = false; } }
    else if (item.arguments.length > 1) { this.report(module,id,"@deprecated admite a lo sumo un mensaje"); valid = false; }
    for (const previous of this.result.decorators) if (previous.module == module && previous.target == target && previous.name == item.name && name != "include" && name != "link" && name != "derive") { this.report(module,id,"Decorador duplicado @" + name); valid = false; }
    if (valid) this.result.decorators.push(item);
  }
  // ---- any y unknown (docs/any.md) ----
  // ¿Vale un tipo donde se espera el otro, si alguno es dinámico? 1 sí, 0 no, -1 lo decide la regla de siempre.
  dynamicFit(actual: string, expected: string): number {
    const a: string = memoryValue(actual); const e: string = memoryValue(expected);
    if (a.startsWith("!") || e.startsWith("!") || a == "never" || a == "" || e == "") return -1;
    if (e == "any" || e == "unknown") return a == "void" || a == "namespace" || a.startsWith("class:") || (!dynamicType(a) && genericBase(a) != "Promise" && this.transferType(a)) ? 0 : 1;
    if (a == "any") return e == "never" || (!dynamicType(e) && e != "void" && genericBase(e) != "Promise" && this.transferType(e)) ? 0 : 1;
    if (functionClose(a) >= 0 && functionClose(e) >= 0) {
      if (!dynamicMention(a) && !dynamicMention(e)) return -1; const rest: number = restPosition(e); const inputs: string[] = functionParams(a); const wanted: string[] = functionParams(e);
      for (let at: number = 0; at < inputs.length; at = at + 1) {
        let given: string = at < wanted.length && !wanted[at].startsWith("...") ? wanted[at] : rest >= 0 ? wanted[rest].slice(3,wanted[rest].length) : ""; if (given.endsWith("[]") && rest >= 0 && at >= rest && !inputs[at].startsWith("...")) given = semanticElement(given);
        if (given == "") return 0; if (!this.compatible(given,inputs[at].startsWith("...") ? inputs[at].slice(3,inputs[at].length) : inputs[at])) return 0;
      }
      return functionReturn(e) == "void" || (functionReturn(a) == "void" && looseType(functionReturn(e))) || this.compatible(functionReturn(a),functionReturn(e)) ? 1 : 0;
    }
    if (genericBase(e) == "Optional" || splitTypes(e,"|").length > 1 || genericBase(a) == "Optional" || splitTypes(a,"|").length > 1) return -1;
    if (e == "$some") return a == "unknown" || a == "undefined" || a == "void" ? 0 : 1;
    if (e == "$obj") return looseType(a) || primitiveType(a) || literalType(a) || a == "undefined" || a.startsWith("class:") ? 0 : 1;
    if (looseType(a)) return 0; const from: string = genericBase(a); const to: string = genericBase(e);
    if (from == "Promise" && to == "Promise") return this.compatible(genericArguments(a)[0],genericArguments(e)[0]) ? 1 : 0;
    if (!dynamicType(a) && !dynamicType(e)) return -1;
    if (to == "$dict") {
      const value: string = genericArguments(e)[0]; if (from == "$dict") return this.compatible(genericArguments(a)[0],value) ? 1 : 0; if (from == "Map") return this.compatible(genericArguments(a)[1],value) ? 1 : 0;
      return looseType(value) && this.objectType(a) ? 1 : 0;
    }
    if (from == "$dict") return to == "Map" && this.compatible(genericArguments(a)[0],genericArguments(e)[1]) ? 1 : 0;
    if (a.endsWith("[]") && e.endsWith("[]")) return this.compatible(semanticElement(a),semanticElement(e)) ? 1 : 0;
    if (semanticTuple(a) && e.endsWith("[]")) { for (const part of splitTypes(a.slice(1,a.length-1),",")) if (!this.compatible(part,semanticElement(e))) return 0; return 1; }
    if (semanticTuple(a) && semanticTuple(e)) { const x: string[] = splitTypes(a.slice(1,a.length-1),","); const y: string[] = splitTypes(e.slice(1,e.length-1),","); if (x.length != y.length) return 0; for (let at: number = 0; at < x.length; at = at + 1) if (!this.compatible(x[at],y[at])) return 0; return 1; }
    if (from == to && ["Map","Set"].includes(from)) { const x: string[] = genericArguments(a); const y: string[] = genericArguments(e); for (let at: number = 0; at < x.length; at = at + 1) if (!this.compatible(x[at],y[at])) return 0; return 1; }
    return 0;
  }
  unknownUse(module: number, id: number, found: string): string {
    const text: string = this.displayType(found); this.report(module,id,"E4213: '" + text + "' puede ser cualquier cosa: comprueba qué es antes de usarlo\nayuda: usa typeof, instanceof, Array.isArray(x), \"campo\" in x, o x as Tipo" + catalogArg("tipo",text)); return "!error";
  }
  // Lo que sale de una operación cuyo tipo no se sabe.
  looseResult(module: number): string { return this.graph.modules[module].anyValues ? "any" : "unknown"; }
  // const n: any = 5: si nada más puede cambiarla y su valor es un texto, un número o un booleano, ese es su tipo.
  spareAny(sid: number, module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id); const init: number = bindingChild(n,EdgeRole.Initializer); if (init < 0 || n.get(AttributeKind.DeclaredType) != "any" || n.get(AttributeKind.Mutable) == "true") return "";
    if (![NodeKind.LiteralExpression,NodeKind.TemplateLiteralExpression,NodeKind.BinaryExpression,NodeKind.UnaryExpression,NodeKind.MemberExpression].includes(this.kindOf(module,init)) || this.attributeOf(module,init,AttributeKind.Form) == "caught") return "";
    // "abc"[9] es undefined en un any; en un string, un error.
    for (const reference of this.binding.references) if (reference.target == sid && reference.node >= 0) { const parent: number = this.binding.files[reference.module].parents[reference.node]; if (parent >= 0 && this.kindOf(reference.module,parent) == NodeKind.IndexExpression) return ""; }
    const found: string = memoryValue(this.expression(module,init,"")); const plain: string = literalType(found) ? literalKind(found) : found; return ["string","number","boolean"].includes(plain) ? plain : "";
  }
  // El tipo de cada elemento al recorrerlo; "" si no se recorre.
  dynamicItem(text: string): string {
    const plain: string = memoryValue(text); const base: string = genericBase(plain); if (plain == "any") return "any"; if (plain.endsWith("[]") && functionClose(plain) < 0) return semanticElement(plain);
    if (base == "Set") return genericArguments(plain)[0]; if (base == "Map") return "[" + genericArguments(plain).join(",") + "]";
    if (semanticTuple(plain)) { let parts: string[] = []; for (const part of splitTypes(plain.slice(1,plain.length-1),",")) if (!parts.includes(part)) parts.push(part); if (parts.includes("any")) return "any"; if (parts.includes("unknown")) return "unknown"; return joinTypes(parts,"|"); }
    return "";
  }
  dynamicMember(module: number, id: number, receiver: string, name: string): string {
    const call: boolean = this.kindOf(module,id) == NodeKind.MemberCallExpression; const plain: string = memoryValue(receiver); const base: string = genericBase(plain);
    if (base == "Optional" || splitTypes(plain,"|").length > 1) return ""; if (plain == "any") return call ? "!dyn." + name : "any"; if (looseType(plain)) return this.unknownUse(module,id,plain);
    if (base == "$dict") {
      const value: string = genericArguments(plain)[0]; if (!call) return value; if (value == "any" || ["hasOwnProperty","toString"].includes(name)) return "!dyn." + name;
      if (genericBase(value) == "Optional" || functionClose(value) < 0) return this.unknownUse(module,id,value); return value;
    }
    if (base == "Map" || base == "Set") { if (!call && name == "size") return "number"; if (call && ["get","set","add","has","delete","clear","forEach","keys","values","entries"].includes(name)) return "!dyn." + name; }
    else { if (!call && name == "length") return "number"; if (call && dynamicArrayMethods.includes(name)) return "!dyn." + name; }
    this.report(module,id,"E3002: El tipo '" + this.displayType(plain) + "' no declara el miembro '" + name + "'" + catalogArg("tipo",this.displayType(plain)) + catalogArg("miembro",name)); return "!error";
  }
  requireDynamic(module: number, id: number, actual: string): void {
    if (actual != "!error") this.requireType(module,id,memoryValue(actual),"any"); }
  // El tipo T de una función guarda (x is T) que se pasa por su nombre, o "".
  guardTarget(module: number, id: number): string {
    let owner: number = module; let node: number = id;
    if (this.kindOf(module,id) == NodeKind.IdentifierExpression) { const sid: number = this.reference(module,id); if (sid < 0) return ""; const s: rc<BindingSymbol> = this.binding.symbols[sid]; if (s.node < 0 || s.kind != "FunctionDeclaration") return ""; owner = s.module; node = s.node; }
    else if (this.kindOf(module,id) != NodeKind.ArrowFunctionExpression) return "";
    const predicate: string = this.attributeOf(owner,node,AttributeKind.ReturnType); return genericBase(predicate) == "$pred" ? this.annotation(owner,node,genericArguments(predicate)[1]) : "";
  }
  // x.metodo(…), x(…): los argumentos van con etiqueta y el resultado depende de lo que se sepa de x.
  dynamicCall(module: number, id: number, method: string, receiver: string): string {
    const n: rc<AstNode> = this.node(module,id); let args: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
    const plain: string = memoryValue(receiver); const base: string = genericBase(plain); const list: boolean = base == "" && plain != "any"; const reduce: boolean = list && (method == "reduce" || method == "reduceRight");
    let element: string = "any"; let key: string = "any"; if (base == "Map") { key = genericArguments(plain)[0]; element = genericArguments(plain)[1]; } else if (base == "Set") { element = genericArguments(plain)[0]; key = element; } else if (list) element = this.dynamicItem(plain);
    let given: string[] = ["any","any","any","any"]; let accumulator: string = ""; let found: string[] = []; const guard: string = list && args.length > 0 && (method == "filter" || method == "find") ? this.guardTarget(module,args[0]) : "";
    if (reduce) {
      accumulator = element; for (const attr of n.attributes) if (attr.name == AttributeKind.TypeArgument) accumulator = this.annotation(module,id,attr.value);
      if (args.length > 1 && accumulator == element && element != "any") { const start: string = memoryValue(this.expression(module,args[1],"")); accumulator = literalType(start) ? literalKind(start) : start; }
      given = [accumulator,element,"number",plain];
    } else if (list) given = method == "sort" || method == "toSorted" ? [element,element] : [element,"number",plain]; else if (base == "Map" || base == "Set") given = [element,key,plain];
    for (const arg of args) {
      const kind: NodeKind = this.kindOf(module,arg); let context: string = "any"; if (kind == NodeKind.ArrowFunctionExpression) context = "(" + given.join(",") + ")=>" + (reduce ? accumulator : "!any");
      else if (reduce) context = accumulator; else if (kind == NodeKind.SpreadElement) context = ""; else if (list && ["push","unshift","fill"].includes(method)) context = element;
      else if (method == "set" && base == "Map") context = found.length == 0 ? key : element; else if (["get","has","delete","add"].includes(method) && base != "" && base != "$dict") context = key;
      const actual: string = this.expression(module,arg,context); found.push(actual); if (actual == "!error" || kind == NodeKind.SpreadElement) continue;
      if (context != "any" && kind != NodeKind.ArrowFunctionExpression && !this.compatible(memoryValue(actual),context)) this.requireType(module,arg,memoryValue(actual),context); else this.requireDynamic(module,arg,actual);
    }
    if (plain == "any" || base == "$dict") return method == "hasOwnProperty" ? "boolean" : "any";
    if (["has","delete","some","every","includes"].includes(method)) return "boolean"; if (["clear","forEach"].includes(method)) return "void";
    if (["indexOf","lastIndexOf","findIndex","findLastIndex","push","unshift"].includes(method)) return "number"; if (["join","toString"].includes(method)) return "string";
    if (["get","find","findLast","at","pop","shift"].includes(method)) return guard != "" ? this.optionalOf(guard) : looseType(element) ? element : this.optionalOf(element);
    if (base != "") return method == "keys" ? semanticArray(key) : method == "values" ? semanticArray(element) : method == "entries" ? "[" + key + "," + element + "][]" : plain;
    if (reduce) return accumulator; if (method == "keys") return "number[]"; if (method == "entries") return "[number," + element + "][]";
    if (method == "map" || method == "flatMap") {
      let returned: string = found.length > 0 && functionClose(memoryValue(found[0])) >= 0 ? memoryValue(functionReturn(memoryValue(found[0]))) : "any"; if (method == "flatMap") { if (returned.endsWith("[]")) returned = semanticElement(returned); else if (semanticTuple(returned)) returned = "any"; }
      if (literalType(returned)) returned = literalKind(returned); if (genericBase(returned) == "Promise") return "any[]"; return semanticArray(["void","undefined","never","!never","!error"].includes(returned) ? "any" : returned);
    }
    if (method == "flat" || method == "concat") return semanticArray(this.looseResult(module)); return guard != "" ? semanticArray(guard) : semanticArray(element);
  }
  // Los nombres de una clase propia de JavaScript que valen a la derecha de instanceof con un valor dinámico.
  dynamicClass(module: number, name: string): string {
    const loose: string = this.looseResult(module); if (name == "Array") return semanticArray(loose); if (name == "Map") return "Map<" + loose + "," + loose + ">"; if (name == "Set") return "Set<" + loose + ">"; if (name == "Object") return "$obj"; return "";
  }
  // Expresiones con algún valor dinámico. "" si no lo hay: sigue la regla de siempre (lo ya comprobado está memorizado).
  dynamicExpression(module: number, id: number, expected: string): string {
    const n: rc<AstNode> = this.node(module,id); const kind: NodeKind = n.kind; const loose: string = this.looseResult(module);
    if (kind == NodeKind.AwaitExpression) { const input: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Operand),"")); if (!looseType(input)) return ""; this.awaitContext(module,id); this.forgetCalled(module,-1); return input; }
    if (kind == NodeKind.SpreadElement) { const input: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Expression),expected)); if (input == "any") return "any[]"; return looseType(input) ? this.unknownUse(module,id,input) : ""; }
    if (kind == NodeKind.ArrayLiteralExpression) {
      let element: string = ""; if (looseType(expected)) element = expected == "any" ? "any" : "unknown"; const empty: boolean = bindingChild(n,EdgeRole.Elements) < 0;
      if (expected == "" && empty && loose == "any") return "any[]"; if (expected == "") for (const edge of n.edges) if (edge.role == EdgeRole.Elements) { const item: string = memoryValue(this.expression(module,edge.node,"")); if (item == "any" || item == "any[]") element = "any"; else if (element == "" && (item == "unknown" || item == "unknown[]" || item == "$obj" || item == "$some")) element = "unknown"; }
      if (element == "") return "";
      for (const edge of n.edges) if (edge.role == EdgeRole.Elements) { const item: string = this.expression(module,edge.node,this.kindOf(module,edge.node) == NodeKind.SpreadElement ? "" : element); if (this.kindOf(module,edge.node) != NodeKind.SpreadElement) this.requireDynamic(module,edge.node,item); }
      return semanticArray(element);
    }
    if (kind == NodeKind.ObjectLiteralExpression) {
      let wanted: string = memoryValue(expected); if (genericBase(wanted) == "Optional") wanted = memoryValue(genericArguments(wanted)[0]); let value: string = ""; if (looseType(wanted)) value = wanted == "any" ? "any" : "unknown"; else if (genericBase(wanted) == "$dict") value = genericArguments(wanted)[0];
      else for (const part of splitTypes(wanted,"|")) if (genericBase(part) == "$dict" && value == "") value = genericArguments(part)[0];
      let spread: boolean = false; if (value == "") for (const edge of n.edges) if (edge.role == EdgeRole.Properties && this.kindOf(module,edge.node) == NodeKind.SpreadElement) { const source: string = this.expression(module,bindingChild(this.node(module,edge.node),EdgeRole.Expression),""); if (dynamicType(memoryValue(source))) spread = true; } else if (value == "" && loose == "any" && edge.role == EdgeRole.Properties && this.childOf(module,edge.node,EdgeRole.Index) >= 0 && this.nominalSymbol(wanted) < 0 && genericBase(wanted) != "Map") spread = true;
      // { id: x, … } con algún valor any y sin un tipo que lo pida: también es dinámico, y así puede pasar a ser de cualquier tipo.
      if (value == "" && !spread && loose == "any" && expected == "") for (const edge of n.edges) if (edge.role == EdgeRole.Properties && this.kindOf(module,edge.node) == NodeKind.ObjectProperty && [NodeKind.ObjectLiteralExpression,NodeKind.ArrowFunctionExpression].includes(this.kindOf(module,this.childOf(module,edge.node,EdgeRole.Value))) == false && dynamicType(memoryValue(this.expression(module,this.childOf(module,edge.node,EdgeRole.Value),"")))) spread = true;
      if (value == "" && !spread) return ""; if (spread) value = "any";
      for (const edge of n.edges) if (edge.role == EdgeRole.Properties) {
        const property: rc<AstNode> = this.node(module,edge.node); if (property.kind == NodeKind.SpreadElement) { const source: string = memoryValue(this.expression(module,bindingChild(property,EdgeRole.Expression),"")); if (source == "unknown" || primitiveType(source)) this.unknownUse(module,edge.node,source); continue; }
        const computed: number = this.childOf(module,edge.node,EdgeRole.Index); if (computed >= 0) this.requireDynamic(module,computed,this.expression(module,computed,""));
        const item: number = bindingChild(property,EdgeRole.Value); const actual: string = this.expression(module,item,value); if (actual == "!error") continue; if (!looseType(value) && !this.compatible(memoryValue(actual),value)) this.requireType(module,item,memoryValue(actual),value); else this.requireDynamic(module,item,actual);
      }
      return spread && loose == "any" ? "any" : "$dict<" + value + ">";
    }
    if (kind == NodeKind.CallExpression && n.get(AttributeKind.Callee) == "") {
      const callable: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Expression),"")); if (callable == "any") return this.dynamicCall(module,id,"","any"); return looseType(callable) ? this.unknownUse(module,id,callable) : "";
    }
    if (kind == NodeKind.NewExpression && looseType(memoryValue(expected)) && ["Map","Set"].includes(n.get(AttributeKind.ClassName)) && this.qualifiedType(module,id,n.get(AttributeKind.ClassName)) >= 0 && this.binding.symbols[this.qualifiedType(module,id,n.get(AttributeKind.ClassName))].module < 0) {
      for (const edge of n.edges) if (edge.role == EdgeRole.Args) this.requireDynamic(module,edge.node,this.expression(module,edge.node,loose)); return n.get(AttributeKind.ClassName) == "Map" ? "Map<" + loose + "," + loose + ">" : "Set<" + loose + ">";
    }
    if (kind == NodeKind.IndexExpression) {
      const object: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Object),"")); if (!dynamicType(object) || genericBase(object) == "Optional") return ""; const index: number = bindingChild(n,EdgeRole.Index);
      if (looseType(object) && object != "any") return this.unknownUse(module,id,object); const found: string = this.expression(module,index,""); if (found == "!error") return found;
      if (object == "any") { this.requireDynamic(module,index,found); return "any"; } if (genericBase(object) == "$dict") { if (!dynamicType(found) && !numericType(memoryValue(found))) this.requireType(module,index,memoryValue(found),"string"); this.requireDynamic(module,index,found); return genericArguments(object)[0]; }
      if (semanticTuple(object)) { const key: rc<AstNode> = this.node(module,index); this.requireDynamic(module,index,found); if (key.kind == NodeKind.LiteralExpression && key.get(AttributeKind.LiteralType) == "number") { const at: number = nativeNumericLiteral(key.get(AttributeKind.Raw)).value; const parts: string[] = splitTypes(object.slice(1,object.length-1),","); if (at < parts.length && !parts[at].startsWith("...")) return parts[at]; } }
      const item: string = this.dynamicItem(object); if (item == "" || ["Map","Set"].includes(genericBase(object)) || splitTypes(object,"|").length > 1) { this.report(module,id,"El tipo no admite índices: " + this.displayType(object)); return "!error"; }
      if (!numericType(memoryValue(found)) && found != "any") this.requireType(module,index,memoryValue(found),"number"); this.requireDynamic(module,index,found); return item;
    }
    if (kind == NodeKind.UpdateExpression) { const target: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Target),"")); if (target == "any") { this.writable(module,bindingChild(n,EdgeRole.Target)); return "any"; } return looseType(target) ? this.unknownUse(module,id,target) : ""; }
    if (kind == NodeKind.UnaryExpression) {
      const op: string = n.get(AttributeKind.Operator); if (!["-","+","~","value!"].includes(op)) return ""; const operand: string = memoryValue(this.expression(module,bindingChild(n,EdgeRole.Operand),"")); if (!looseType(operand)) return "";
      if (op == "value!") return operand == "unknown" ? "$some" : operand; if (operand != "any") return this.unknownUse(module,id,operand); return op == "+" ? "number" : "any";
    }
    if (kind == NodeKind.AssignmentExpression || kind == NodeKind.CompoundAssignmentExpression) return this.dynamicAssignment(module,id);
    if (kind == NodeKind.BinaryExpression) return this.dynamicBinary(module,id);
    return "";
  }
  dynamicAssignment(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id); const compound: boolean = n.kind == NodeKind.CompoundAssignmentExpression; const target: number = bindingChild(n,EdgeRole.Target); const kind: NodeKind = this.kindOf(module,target); const valueId: number = bindingChild(n,EdgeRole.Value);
    let wanted: string = "";
    if (kind == NodeKind.IdentifierExpression) {
      if (!compound) return ""; wanted = memoryValue(this.symbolType(this.reference(module,target),module,target)); const flow: string = memoryValue(this.flowType(this.reference(module,target),module,target)); if (!looseType(wanted)) return ""; if (wanted != "any" && looseType(flow)) return this.unknownUse(module,target,wanted);
      this.result.files[module].types[target] = flow; this.result.files[module].states[target] = 2; this.writable(module,target); const value: string = this.expression(module,valueId,""); this.requireDynamic(module,valueId,value); this.forgetSymbol(this.reference(module,target)); return wanted;
    }
    if (kind != NodeKind.MemberExpression && kind != NodeKind.IndexExpression) return ""; if (this.reference(module,target) >= 0) return "";
    const object: string = memoryValue(this.expression(module,bindingChild(this.node(module,target),EdgeRole.Object),"")); if (!dynamicType(object)) return "";
    const route: string = this.accessPath(module,target); if (route.indexOf(".",0) >= 0) this.forgetSymbol(this.pathSymbol(route,this.ownedRoot(module,target))); wanted = this.expression(module,target,""); if (wanted == "!error") return wanted;
    if (compound && looseType(wanted) && wanted != "any") return this.unknownUse(module,target,wanted);
    const value: string = this.expression(module,valueId,compound ? "" : wanted); if (value == "!error") return value; if (!compound && !looseType(wanted)) { if (!this.compatible(memoryValue(value),wanted)) this.requireType(module,valueId,memoryValue(value),wanted); } this.requireDynamic(module,valueId,value);
    this.forgetPaths(); return compound ? wanted : looseType(wanted) && value != "undefined" ? memoryValue(value) : wanted;
  }
  dynamicBinary(module: number, id: number): string {
    const n: rc<AstNode> = this.node(module,id); const op: string = n.get(AttributeKind.Operator); const leftId: number = bindingChild(n,EdgeRole.Left); const rightId: number = bindingChild(n,EdgeRole.Right); if (op == "&&" || op == "||") return "";
    if (op == "in") {
      const container: string = memoryValue(this.expression(module,rightId,"")); if (!dynamicType(container)) return ""; if (container == "unknown" || container == "$some" || genericBase(container) == "Optional") { this.unknownUse(module,rightId,container); return "boolean"; }
      const key: string = this.expression(module,leftId,""); this.requireDynamic(module,leftId,key); return "boolean";
    }
    if (op == "instanceof") {
      const left: string = memoryValue(this.expression(module,leftId,"")); if (!dynamicType(left)) return ""; const name: string = this.attributeOf(module,rightId,AttributeKind.Name); let target: string = this.reference(module,rightId) >= 0 && this.binding.symbols[this.reference(module,rightId)].module >= 0 ? "" : this.dynamicClass(module,name);
      if (target == "") target = this.annotation(module,rightId,name); if (!dynamicType(target) && !this.objectType(target)) { if (!target.startsWith("!")) this.report(module,rightId,"instanceof requiere una clase o un tipo primitivo como destino"); return "boolean"; }
      this.result.files[module].types[rightId] = "class:" + target; this.result.files[module].states[rightId] = 2; return "boolean";
    }
    if (op == "??") {
      const left: string = memoryValue(this.expression(module,leftId,"")); if (dynamicType(left) && !looseType(left) && genericBase(left) != "Optional") { const other: string = this.expression(module,rightId,left); if (memoryValue(other) == "any") { this.requireDynamic(module,rightId,other); return "any"; } this.requireType(module,rightId,other,left); return left; } if (!looseType(left)) return ""; const right: string = this.expression(module,rightId,left == "any" ? "any" : "unknown"); this.requireDynamic(module,rightId,right); return left == "any" ? "any" : "unknown";
    }
    const left: string = memoryValue(this.expression(module,leftId,"")); if (left == "i64" || left == "u64" || (!dynamicType(left) && this.operatorMethod(left,op))) return ""; const right: string = memoryValue(this.expression(module,rightId,""));
    if (!dynamicType(left) && !dynamicType(right)) return ""; if (left == "!error" || right == "!error") return "!error";
    if (["==","!=","===","!=="].includes(op)) { this.requireDynamic(module,leftId,left); this.requireDynamic(module,rightId,right); return "boolean"; }
    for (const side of [leftId,rightId]) { const kind: string = side == leftId ? left : right; if (dynamicType(kind) && kind != "any") { this.unknownUse(module,side,kind); return "!error"; } this.requireDynamic(module,side,kind); }
    if (["<",">","<=",">="].includes(op)) return "boolean"; if (op == "+") return left == "string" || right == "string" || literalKind(left) == "string" || literalKind(right) == "string" ? "string" : "any";
    return numericType(left) || numericType(right) || literalKind(left) == "number" || literalKind(right) == "number" || op == ">>>" ? "number" : "any";
  }
  // La variable o la ruta que estrecha una condición: su símbolo, o -1.
  dynamicSubject(module: number, id: number): number {
    if (id < 0) return -1; if (this.kindOf(module,id) == NodeKind.IdentifierExpression) return this.reference(module,id);
    const route: string = this.accessPath(module,id); return route.indexOf(".",0) < 0 ? -1 : this.pathSymbol(route,this.ownedRoot(module,id));
  }
  subjectType(module: number, id: number): string {
    if (this.kindOf(module,id) == NodeKind.IdentifierExpression) return this.flowType(this.reference(module,id),module,id); const known: string = this.narrowedPath(module,id); return known != "" ? known : this.result.files[module].types[id];
  }
  narrowTo(module: number, id: number, found: string): void { this.narrowedSymbols.push(this.dynamicSubject(module,id)); this.narrowedTypes.push(found); }
  // El tipo de x cuando typeof x es ese texto; "" si no se aprende nada.
  typeofResult(current: string, tag: string): string {
    if (["string","number","boolean","bigint","symbol"].includes(tag)) return tag; if (tag == "function") return "any"; if (tag == "object" && current == "unknown") return "Optional<$obj>"; return tag == "object" && current == "$some" ? "$obj" : "";
  }
  // Condiciones sobre un valor dinámico. false: no es una de ellas.
  narrowDynamic(module: number, id: number, truth: boolean): boolean {
    const n: rc<AstNode> = this.node(module,id); const op: string = n.get(AttributeKind.Operator);
    if (n.kind == NodeKind.IdentifierExpression || n.kind == NodeKind.MemberExpression || n.kind == NodeKind.IndexExpression) { if (this.dynamicSubject(module,id) == -1) return false; if (!truth) return false; const current: string = memoryValue(this.subjectType(module,id)); if (current == "unknown") this.narrowTo(module,id,"$some"); return looseType(current); }
    if (n.kind == NodeKind.MemberCallExpression && n.get(AttributeKind.Method) == "isArray" && this.attributeOf(module,bindingChild(n,EdgeRole.Object),AttributeKind.Name) == "Array") {
      let subject: number = bindingChild(n,EdgeRole.Args); if (subject >= 0 && this.kindOf(module,subject) == NodeKind.UnaryExpression && this.attributeOf(module,subject,AttributeKind.Operator) == "value!") subject = this.childOf(module,subject,EdgeRole.Operand);
      if (this.dynamicSubject(module,subject) == -1) return true; let current: string = memoryValue(this.subjectType(module,subject)); if (looseType(current)) { if (truth) this.narrowTo(module,subject,semanticArray(this.looseResult(module))); return true; }
      const absent: boolean = genericBase(current) == "Optional"; if (absent) current = genericArguments(current)[0]; let kept: string[] = []; for (const part of splitTypes(current,"|")) if ((memoryValue(part).endsWith("[]") || semanticTuple(memoryValue(part))) == truth) kept.push(part);
      if (kept.length > 0) this.narrowTo(module,subject,absent && !truth ? "Optional<" + joinTypes(kept,"|") + ">" : joinTypes(kept,"|")); return true;
    }
    if (n.kind != NodeKind.BinaryExpression) return false; const left: number = bindingChild(n,EdgeRole.Left); const right: number = bindingChild(n,EdgeRole.Right);
    if (op == "in") { if (this.dynamicSubject(module,right) == -1) return false; const current: string = memoryValue(this.subjectType(module,right)); if (looseType(current) && current != "any" && truth) this.narrowTo(module,right,"$dict<unknown>"); return true; }
    if (op == "instanceof") {
      if (this.dynamicSubject(module,left) == -1) return false; const current: string = memoryValue(this.subjectType(module,left)); if (!looseType(current)) return false; const target: string = this.result.files[module].types[right]; if (truth && target.startsWith("class:")) this.narrowTo(module,left,target.slice(6,target.length)); return true;
    }
    if (!["==","!=","===","!=="].includes(op)) return false; if (op.startsWith("!")) truth = !truth;
    for (const side of [left,right]) {
      const other: number = side == left ? right : left; const query: rc<AstNode> = this.node(module,side);
      if (query.kind == NodeKind.UnaryExpression && query.get(AttributeKind.Operator) == "typeof" && this.kindOf(module,other) == NodeKind.LiteralExpression) {
        const subject: number = bindingChild(query,EdgeRole.Operand); if (this.dynamicSubject(module,subject) == -1) return false; const current: string = memoryValue(this.subjectType(module,subject)); if (!looseType(current)) { if (this.kindOf(module,subject) == NodeKind.IdentifierExpression) return false; return true; }
        const known: string = truth ? this.typeofResult(current,this.attributeOf(module,other,AttributeKind.Value)) : ""; if (known != "" && known != "any") this.narrowTo(module,subject,known); else if (known == "any" && current != "any") this.narrowTo(module,subject,"any"); return true;
      }
      if (this.dynamicSubject(module,side) == -1) continue; const current: string = memoryValue(this.subjectType(module,side)); if (!looseType(current)) continue;
      if (this.undefinedLiteral(module,other)) { if (!truth && current == "unknown" && (n.get(AttributeKind.Form) == "loose" || this.attributeOf(module,other,AttributeKind.Name) == "null")) this.narrowTo(module,side,"$some"); return true; }
      const value: string = memoryValue(this.result.files[module].types[other]); const plain: string = literalType(value) ? literalKind(value) : value; if (truth && current != "any" && (primitiveType(plain) || plain == "bigint") && plain != "void") this.narrowTo(module,side,plain); return true;
    }
    return false;
  }
  // switch (typeof x): dentro de cada case, x tiene ese tipo.
  narrowTypeofClause(module: number, id: number, clause: number): void {
    const query: rc<AstNode> = this.node(module,bindingChild(this.node(module,id),EdgeRole.Discriminant)); if (query.kind != NodeKind.UnaryExpression || query.get(AttributeKind.Operator) != "typeof") return; const subject: number = bindingChild(query,EdgeRole.Operand); if (this.dynamicSubject(module,subject) == -1) return;
    const current: string = memoryValue(this.subjectType(module,subject)); if (!looseType(current)) return; let labels: string[] = []; let found: boolean = false; let fallback: boolean = false;
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Clauses && !found) {
      if (edge.node != clause && this.endsClause(module,edge.node)) { labels = []; fallback = false; continue; } if (this.kindOf(module,edge.node) == NodeKind.DefaultClause) fallback = true;
      for (const item of this.node(module,edge.node).edges) if (item.role == EdgeRole.Labels) labels.push(this.attributeOf(module,item.node,AttributeKind.Value)); if (edge.node == clause) found = true;
    }
    if (fallback || labels.length != 1) return; const known: string = this.typeofResult(current,labels[0]); if (known != "" && !(known == "any" && current == "any")) this.narrowTo(module,subject,known);
  }
  check(): CheckResult {
    if (this.trace) progressDetail("frontend: types");
    for (const diagnostic of this.binding.diagnostics) this.result.diagnostics.push(diagnostic);
    if (!this.binding.success) return this.result;
    for (const s of this.binding.symbols) { this.result.symbolTypes.push(""); this.symbolStates.push(0); }
    if (mixedModes(this.graph)) this.throwers = new Throwers(this.graph,this.binding);
    for (const m of this.graph.modules) this.result.files.push(new TypedFile(m.cached.result.ast.nodes.length));
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (const sid of this.binding.files[m].valueTargets) if (sid >= 0 && this.binding.symbols[sid].module < 0 && this.binding.symbols[sid].name == "null") this.nulls = true;
    // Los campos con el tipo de su valor (items = [1, 2]), antes de que nada pregunte por ellos.
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) if (this.inferredField(sid)) this.symbolType(sid,this.binding.symbols[sid].module,this.binding.symbols[sid].node);
    const statementsProfile = profileBegin();
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) {
      if (this.trace) progressDetail("frontend: checking ["+numberToString(m+1)+"/"+numberToString(this.graph.modules.length)+"] "+this.graph.modules[m].file);
      this.statement(m,this.graph.modules[m].cached.result.ast.root,"",0);
    }
    profileEnd("types-statements",statementsProfile); const arrowsProfile = profileBegin();
    // Arrows may be reached only as values, not statements. Validate their bodies too.
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let id: number = 0; id < this.result.files[m].types.length; id = id + 1) {
      if (this.binding.files[m].nodeScopes[id] >= 0 && this.kindOf(m,id) == NodeKind.ArrowFunctionExpression && this.result.files[m].types[id] != "!meta-unrolled") this.statement(m,id,"",0);
      if (this.binding.files[m].nodeScopes[id] >= 0 && this.kindOf(m,id) == NodeKind.Decorator) this.decorator(m,id);
    }
    // Las formas de los literales, cuando sus valores ya se han comprobado con su
    // contexto (también los que están dentro de una arrow) (#503).
    this.literalsReady = true;
    for (let at: number = 0; at < this.deferredNodes.length; at = at + 1) this.statement(this.deferredModules[at],this.deferredNodes[at],"",0);
    profileEnd("types-arrows",arrowsProfile); const signaturesProfile = profileBegin();
    // Safety checks also need the types of unused fields/parameters/receivers.
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid + 1) {
      const symbol: rc<BindingSymbol> = this.binding.symbols[sid];
      if (symbol.module >= 0 && ["Parameter","ClassField","InterfaceField","UnionVariantBinding","receiver"].includes(symbol.kind)) this.symbolType(sid,symbol.module,(symbol.node) < 0 ? this.graph.modules[symbol.module].cached.result.ast.root : symbol.node);
    }
    // Resolve all public signatures, including declarations not used at runtime.
    for (const item of this.binding.exports) {
      const sid: number = this.origin(item.symbol); const symbol: rc<BindingSymbol> = this.binding.symbols[sid];
      if (symbol.module >= 0 && (symbol.namespaceModule) < 0) this.symbolType(sid,symbol.module,symbol.node);
    }
    if (this.result.diagnostics.length == 0) for (let at: number = 0; at < this.undeducedNodes.length; at = at + 1) this.reportUndeduced(this.undeducedModules[at],this.undeducedNodes[at],false);
    this.resolveMetaPostPass();
    profileEnd("types-signatures",signaturesProfile); const safetyProfile = profileBegin();
    if (this.result.diagnostics.length == 0) { let checked: CheckResult = this.result; validateSafety(this.graph,this.binding,checked,this.trace); this.result = checked; }
    profileEnd("safety",safetyProfile); const comptimeProfile = profileBegin();
    if (this.result.diagnostics.length == 0) { if (this.trace) progressDetail("frontend: comptime"); const tree: ModuleGraph = this.graph; const names: BindingResult = this.binding; const known: CheckResult = this.result; const evaluated: CheckResult = evaluateNativeComptime(tree,names,known); this.result = evaluated; }
    profileEnd("comptime",comptimeProfile);
    this.result.success = this.result.diagnostics.length == 0; return this.result;
  }
  // Resuelve embedText/buildEnv (E/S de host) y luego staticAssert/compileError/compileWarning fuera del grafo de expression().
  embedFileAllowed(module: number, rawPath: string): string {
    const canon: string = canonicalFile(rawPath);
    if (canon == "") return "";
    const metaInfo: string = fileMetadata(canon);
    if (metaInfo == "") return "";
    const bar: number = metaInfo.indexOf("|");
    const sizeText: string = bar >= 0 ? metaInfo.slice(0, bar) : "";
    if (sizeText == "") return "";
    let sizeNum: number = 0;
    for (let k: number = 0; k < sizeText.length; k = k + 1) {
      const c: number = sizeText.charCodeAt(k);
      if (c < 48 || c > 57) return "";
      sizeNum = sizeNum * 10 + (c - 48);
      if (sizeNum > 16777216) return "!too_large";
    }
    const modCanon: string = canonicalFile(this.graph.modules[module].file);
    const modSlash: number = modCanon.lastIndexOf("/");
    const modDir: string = modSlash >= 0 ? modCanon.slice(0, modSlash) : "";
    const entryCanon: string = this.graph.modules.length > 0 ? canonicalFile(this.graph.modules[0].file) : "";
    const entrySlash: number = entryCanon.lastIndexOf("/");
    const entryDir: string = entrySlash >= 0 ? entryCanon.slice(0, entrySlash) : "";
    if ((modDir != "" && canon.startsWith(modDir + "/")) || (entryDir != "" && canon.startsWith(entryDir + "/"))) {
      return canon;
    }
    return "!outside";
  }
  resolveMetaPostPass(): void {
    for (let m: number = 0; m < this.result.files.length; m = m + 1) {
      let tf: rc<TypedFile> = this.result.files[m];
      for (let i: number = 0; i < tf.metaNodes.length; i = i + 1) {
        let meta = tf.metaNodes[i];
        if (meta.kind == "embedText") {
          const checked: string = this.embedFileAllowed(meta.targetModule, meta.text);
          if (checked == "!outside") {
            this.report(meta.targetModule,meta.targetNode,"META_EMBED_INVALID: la ruta a incrustar sale de la raíz del proyecto '" + meta.moduleName + "'");
            meta.kind = "string";
            meta.text = "";
          } else if (checked == "!too_large") {
            this.report(meta.targetModule,meta.targetNode,"META_EMBED_INVALID: el archivo a incrustar excede 16 MiB '" + meta.moduleName + "'");
            meta.kind = "string";
            meta.text = "";
          } else if (checked == "") {
            this.report(meta.targetModule,meta.targetNode,"META_EMBED_NOT_FOUND: no existe el archivo a incrustar '" + meta.moduleName + "'");
            meta.kind = "string";
            meta.text = "";
          } else {
            if (!this.result.embeddedFiles.includes(checked)) this.result.embeddedFiles.push(checked);
            meta.text = readText(checked);
            meta.kind = "string";
          }
          tf.metaNodes[i] = meta;
        } else if (meta.kind == "embedBytes") {
          const checked: string = this.embedFileAllowed(meta.targetModule, meta.text);
          if (checked == "!outside") {
            this.report(meta.targetModule,meta.targetNode,"META_EMBED_INVALID: la ruta a incrustar sale de la raíz del proyecto '" + meta.moduleName + "'");
            meta.kind = "byteArray";
            meta.byteValues = [];
          } else if (checked == "!too_large") {
            this.report(meta.targetModule,meta.targetNode,"META_EMBED_INVALID: el archivo a incrustar excede 16 MiB '" + meta.moduleName + "'");
            meta.kind = "byteArray";
            meta.byteValues = [];
          } else if (checked == "") {
            this.report(meta.targetModule,meta.targetNode,"META_EMBED_NOT_FOUND: no existe el archivo a incrustar '" + meta.moduleName + "'");
            meta.kind = "byteArray";
            meta.byteValues = [];
          } else {
            if (!this.result.embeddedFiles.includes(checked)) this.result.embeddedFiles.push(checked);
            const raw: string = readText(checked);
            let bytes: number[] = [];
            for (let k: number = 0; k < raw.length; k = k + 1) bytes.push(raw.charCodeAt(k));
            meta.byteValues = bytes;
            meta.kind = "byteArray";
          }
          tf.metaNodes[i] = meta;
        } else if (meta.kind == "buildEnv") {
          const envName: string = meta.text;
          const defined: boolean = environmentDefined(envName);
          const resolvedVal: string = defined ? environment(envName) : meta.moduleName;
          const depEntry: string = envName + "=" + (defined ? "1:" + resolvedVal : "0:");
          if (!this.result.envDeps.includes(depEntry)) this.result.envDeps.push(depEntry);
          meta.text = resolvedVal;
          meta.kind = "string";
          tf.metaNodes[i] = meta;
        }
      }
    }
    for (let m: number = 0; m < this.result.files.length; m = m + 1) {
      let tf: rc<TypedFile> = this.result.files[m];
      for (let i: number = 0; i < tf.metaNodes.length; i = i + 1) {
        let meta = tf.metaNodes[i];
        if (meta.kind == "staticAssert") {
          let msgText: string = "aserción estática fallida";
          if (meta.objArg >= 0) {
            const s: string = evalMetaStaticString(this.graph,this.binding,tf,m,meta.objArg);
            if (s != "!meta:nonconst") msgText = s;
          }
          const evalRes: number = evalMetaStaticBool(this.graph,this.binding,tf,m,meta.paramIndex);
          if (evalRes == 0) {
            this.report(meta.targetModule,meta.targetNode,"META_STATIC_ASSERT: " + msgText);
          } else if (evalRes < 0) {
            this.report(meta.targetModule,meta.paramIndex,"META_STATIC_ASSERT: la condición de staticAssert debe ser evaluable en tiempo de compilación");
          }
          meta.kind = "noop";
          tf.metaNodes[i] = meta;
        } else if (meta.kind == "compileError") {
          const s: string = evalMetaStaticString(this.graph,this.binding,tf,m,meta.objArg);
          const msgText: string = s != "!meta:nonconst" ? s : "error de compilación";
          this.report(meta.targetModule,meta.targetNode,"META_COMPILE_ERROR: " + msgText);
          meta.kind = "noop";
          tf.metaNodes[i] = meta;
        } else if (meta.kind == "compileWarning") {
          const s: string = evalMetaStaticString(this.graph,this.binding,tf,m,meta.objArg);
          const msgText: string = s != "!meta:nonconst" ? s : "aviso de compilación";
          const file: string = this.graph.modules[meta.targetModule].file;
          const line: number = this.node(meta.targetModule,meta.targetNode).start.line;
          printError("aviso[META_COMPILE_WARNING]: " + msgText + " (" + file + ":" + numberToString(line) + ")");
          meta.kind = "noop";
          tf.metaNodes[i] = meta;
        }
      }
    }
  }
}
const dynamicArrayMethods: string[] = ["push","pop","shift","unshift","slice","splice","concat","join","reverse","sort","toSorted","toReversed","fill","indexOf","lastIndexOf","includes","find","findLast","findIndex","findLastIndex","filter","map","flatMap","flat","forEach","some","every","reduce","reduceRight","at","keys","values","entries","toString"];
function dynamicMention(text: string): boolean { return text.indexOf("any",0) >= 0 || text.indexOf("unknown",0) >= 0 || text.indexOf("$dict",0) >= 0 || text.indexOf("$obj",0) >= 0; }
// Grupos con captura de una expresión regular.
function regexpGroups(pattern: string): number {
  let count: number = 0; let inside: boolean = false;
  for (let at: number = 0; at < pattern.length; at = at + 1) {
    const c: string = pattern.charAt(at); if (c == "\\") { at = at + 1; continue; }
    if (c == "[") inside = true; else if (c == "]") inside = false;
    else if (c == "(" && !inside) {
      if (pattern.charAt(at + 1) != "?") count = count + 1;
      else if (pattern.charAt(at + 2) == "<" && pattern.charAt(at + 3) != "=" && pattern.charAt(at + 3) != "!") count = count + 1;
    }
  }
  return count;
}
// "@12" → 12 si es exactamente "@" + numberToString(sid) con sid < count; si no, -1.
function parameterToken(text: string, count: number): number {
  if (text.length < 2 || text.charCodeAt(0) != 64) return -1; if (text.length > 2 && text.charCodeAt(1) == 48) return -1;
  let value: number = 0;
  for (let at: number = 1; at < text.length; at = at + 1) { const digit: number = text.charCodeAt(at) - 48; if (digit < 0 || digit > 9) return -1; value = value * 10 + digit; if (value >= count) return -1; }
  return value;
}
// Los nombres internos de docs/any.md, como los escribe TypeScript.
function dynamicDisplay(text: string): string { return text.split("$dict<").join("Record<string, ").split("$obj").join("object").split("$some").join("unknown"); }
// Optional<X> se muestra como en TypeScript: "X | undefined".
function undefinedDisplay(text: string): string {
  let result: string = text; let at: number = result.indexOf("Optional<",0);
  while (at >= 0) {
    let depth: number = 0; let end: number = -1;
    for (let k: number = at + 8; k < result.length; k = k + 1) { const c: string = result.charAt(k); if (c == "<") depth = depth + 1; if (c == ">" && result.charAt(k - 1) != "=") { depth = depth - 1; if (depth == 0) { end = k; break; } } }
    if (end < 0) break;
    const inner: string = result.slice(at + 9, end); const shown: string = inner.indexOf("|",0) >= 0 || inner.indexOf("=>",0) >= 0 ? "(" + inner + ")" : inner;
    result = result.slice(0, at) + shown + " | undefined" + result.slice(end + 1, result.length);
    at = result.indexOf("Optional<",0);
  }
  return result;
}
export function finishCheck(checker: ref<NativeChecker>, graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, trace: boolean): CheckResult {
  checker.trace = trace; checker.sparing = checker.dynamics; let checked: CheckResult = checker.check();
  // Un any que sobra solo se quita si el programa sigue siendo correcto sin él.
  if (checked.spared.length > 0 && checked.diagnostics.length > 0) { checker = new NativeChecker(graph,binding); checker.trace = trace; checked = checker.check(); }
  if (trace) progressDetail("frontend: module records"); attachModuleRecords(checker.graph,checker.binding,checked); return checked;
}
export function checkProject(graph: ModuleGraph, binding: BindingResult, trace: boolean = false): CheckResult { let checker: NativeChecker = new NativeChecker(graph,binding); return finishCheck(checker,graph,binding,trace); }
