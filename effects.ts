import {profileBegin,profileEnd} from "../analysis/index";
import {progressDetail} from "../platform/index";
import { AttributeKind, EdgeRole, NodeKind, isCallableNodeKind, AstNode, nodeBegin } from "../parser/index";
import { nativeBuiltinSignatures, BindingResult, bindingChild, callableBinding } from "../binder/index";
import { ModuleGraph } from "../modules/index";
import { CheckResult, EffectSummary, EffectPoint, EffectBorrow, argumentParameter, getMetaNodeIndex } from "./model";
import { ClassTree } from "./classes";
import { functionParams, borrowedType, memoryMode, memoryValue, genericBase, genericArguments, splitTypes, canonicalSymbol, primitiveType } from "./types";

export class EffectEdge {
  source: number; target: number; callable: boolean; origins: number; targets: number; tasks: number;
  constructor(source: number, target: number, callable: boolean) { this.source = source; this.target = target; this.callable = callable; this.origins = 0; this.targets = 0; this.tasks = 0; }
}
// Preserve the original ascending edge order while visiting only dirty edges.
// Edges already passed in the current round are deferred to the next round.
export class EffectAgenda {
  values: number[];
  constructor() { this.values = []; }
  push(value: number): void {
    let at: number = this.values.length; this.values.push(value);
    while (at > 0) { const parent: number = Math.floor((at-1)/2); if (this.values[parent] <= value) break; this.values[at] = this.values[parent]; at = parent; }
    this.values[at] = value;
  }
  pop(): number {
    const first: number = this.values[0]; const last: number = this.values[this.values.length-1]; this.values.pop();
    if (this.values.length == 0) return first;
    let at: number = 0;
    while (at*2+1 < this.values.length) { let child: number = at*2+1; if (child+1 < this.values.length && this.values[child+1] < this.values[child]) child = child+1; if (this.values[child] >= last) break; this.values[at] = this.values[child]; at = child; }
    this.values[at] = last; return first;
  }
}
export class EffectCall {
  module: number; node: number; owner: number; linked: Map<number,boolean>;
  // fixed: el destino es la función seleccionada estáticamente y ya está enlazado;
  // tasks: la llamada puede crear tareas (sleep o Promise). Se calculan en la
  // primera ronda para no recorrer todas las llamadas en cada ronda (#344).
  fixed: boolean; tasks: number; version: number;
  constructor(module: number, node: number, owner: number) { this.module = module; this.node = node; this.owner = owner; this.linked = new Map<number,boolean>(); this.fixed = false; this.tasks = -1; this.version = -1; }
}
// Finite, monotone value-flow and effect summaries. IDs belong to this binding.
// No AST annotation and no recursion-depth cutoff in summary construction.
function newClasses(classes: constRef<Map<number,number[]>>, declared: number): number[] {
  const found: Optional<number[]> = classes.get(declared); return found.isPresent() ? found.value() : [];
}
// Métodos con callback: los de array, más Map/Set.forEach y Optional.map/andThen.
const callbackMethods: string[] = ["map","filter","reduce","reduceRight","forEach","find","findIndex","findLast","findLastIndex","some","every","flatMap","sort","toSorted","andThen"];
export class EffectAnalyzer {
  graph: ModuleGraph; binding: BindingResult; checked: CheckResult;
  offsets: number[]; nodes: number; points: EffectPoint[]; summaries: EffectSummary[]; kept: number[][]; functionIndices: number[];
  edges: EffectEdge[]; calls: EffectCall[]; changed: boolean; owners: number[]; trace: boolean;
  // originIndex: número de orden de cada parámetro (los únicos orígenes posibles).
  // borrowRoots: raíz del último préstamo de cada símbolo (-1 si no tiene).
  borrowRoots: number[]; originIndex: number[]; originCount: number; outgoingHeads: number[]; outgoingNext: number[]; edgeQueued: boolean[]; agenda: EffectAgenda; deferredAgenda: EffectAgenda; propagating: boolean; edgeCursor: number; edgeVisits: number;
  // Quién puede estar detrás de un método de interfaz: por nombre, los métodos de clase y las
  // funciones escritas en un literal de objeto; undecided, los nombres que además guardan una
  // función que no se sabe cuál es.
  providers: Map<string,number[]>; undecided: Map<string,boolean>; contracts: Map<number,number[]>; tree: ClassTree;
  constructor(graph: ModuleGraph, binding: BindingResult, checked: CheckResult) {
    this.providers = new Map<string,number[]>(); this.undecided = new Map<string,boolean>(); this.contracts = new Map<number,number[]>(); this.tree = new ClassTree(graph,binding,checked);
    this.graph = graph; this.binding = binding; this.checked = checked; this.offsets = []; this.nodes = 0;
    this.points = []; this.summaries = []; this.kept = []; this.edges = []; this.calls = []; this.changed = false; this.owners = []; this.trace = false; this.functionIndices = [];
    this.originIndex = []; this.originCount = 0; this.borrowRoots = []; for (const s of binding.symbols) { this.originIndex.push(-1); this.borrowRoots.push(-1); } for (const b of checked.borrows) if (b.symbol >= 0) this.borrowRoots[b.symbol] = b.root; this.outgoingHeads = []; this.outgoingNext = []; this.edgeQueued = []; this.agenda = new EffectAgenda(); this.deferredAgenda = new EffectAgenda(); this.propagating = false; this.edgeCursor = -1; this.edgeVisits = 0;
    for (const scope of binding.scopes) this.owners.push(-2);
    for (const m of graph.modules) { this.offsets.push(this.nodes); this.nodes = this.nodes + m.cached.result.ast.nodes.length; for (let node: number = 0; node < m.cached.result.ast.nodes.length; node = node+1) this.functionIndices.push(-1); }
  }
  node(module: number, id: number): rc<AstNode> { return this.graph.modules[module].cached.result.ast.nodes[id]; }
  // Lecturas de un nodo sin copiarlo: node() devuelve una copia del AstNode
  // (atributos, aristas y tokens) en cada llamada.
  kindOf(module: number, id: number): NodeKind { return this.graph.modules[module].cached.result.ast.nodes[id].kind; }
  attributeOf(module: number, id: number, name: AttributeKind): string { return this.graph.modules[module].cached.result.ast.nodes[id].get(name); }
  childOf(module: number, id: number, role: EdgeRole): number { for (const edge of this.graph.modules[module].cached.result.ast.nodes[id].edges) if (edge.role == role) return edge.node; return -1; }
  vertex(module: number, id: number): number { return this.offsets[module] + id; }
  origin(sid: number): number { let at: number = sid; while (at >= 0 && this.binding.symbols[at].target >= 0) at = this.binding.symbols[at].target; return at; }
  symbol(sid: number): number { return this.nodes + this.origin(sid); }
  reference(module: number, id: number): number {
    return id < 0 ? -1 : this.binding.files[module].valueTargets[id];
  }
  // Un valor inicial que no ejecuta nada de nadie: literales, undefined, -1, [] o {}
  // con más de lo mismo dentro (#523). Lo demás (llamadas, nombres, new) sigue siendo opaco.
  inertValue(module: number, id: number): boolean {
    const kind: NodeKind = this.kindOf(module,id);
    if (kind == NodeKind.LiteralExpression) return true;
    if (kind == NodeKind.IdentifierExpression) return this.attributeOf(module,id,AttributeKind.Name) == "undefined" || this.attributeOf(module,id,AttributeKind.Name) == "null";
    if (kind != NodeKind.UnaryExpression && kind != NodeKind.ArrayLiteralExpression && kind != NodeKind.ObjectLiteralExpression) return false;
    if (kind == NodeKind.UnaryExpression && !["-","+","!","~"].includes(this.attributeOf(module,id,AttributeKind.Operator))) return false;
    for (const edge of this.node(module,id).edges) {
      if (kind != NodeKind.ObjectLiteralExpression) { if (!this.inertValue(module,edge.node)) return false; continue; }
      const value: number = this.childOf(module,edge.node,EdgeRole.Value); if (value < 0 || !this.inertValue(module,value)) return false;
    }
    return true;
  }
  helper(module: number, id: number): string {
    if (this.kindOf(module,id) != NodeKind.CallExpression) return "";
    const sid: number = this.reference(module,id);
    // Una clase no se llama: solo Number(x), con la de estatic:number, que es la conversión.
    if (sid >= 0 && this.binding.symbols[sid].kind == "ClassDeclaration" && this.binding.symbols[sid].name == "Number") return "Number";
    return sid >= 0 && (this.binding.symbols[sid].module) < 0 ? this.binding.symbols[sid].name : "";
  }
  owner(scope: number): number {
    if (scope >= 0 && this.owners[scope] != -2) return this.owners[scope];
    let at: number = scope;
    while (at >= 0) {
      const s = this.binding.scopes[at];
      if (s.kind == "function" || s.kind == "arrow") { const result: number = this.functionIndex(s.module,s.node); this.owners[scope] = result; return result; }
      at = s.parent;
    } if (scope >= 0) this.owners[scope] = -1; return -1;
  }
  functionIndex(module: number, node: number): number {
    if (module < 0 || module >= this.offsets.length || node < 0) return -1;
    const at: number = this.offsets[module]+node; const end: number = module+1 < this.offsets.length ? this.offsets[module+1] : this.nodes;
    return at < end ? this.functionIndices[at] : -1;
  }
  opaque(module: number, id: number): boolean {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Decorators && this.attributeOf(module,edge.node,AttributeKind.Name) == "cppgen") return true;
    return false;
  }
  // @cpp_native: C++ que solo ve sus argumentos (no puede tocar el estado del
  // programa), así que su resumen de efectos es vacío en vez de desconocido.
  native(module: number, id: number): boolean {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Decorators && ["cpp_native","cpp_name"].includes(this.attributeOf(module,edge.node,AttributeKind.Name))) return true;
    return false;
  }
  // La llamada solo va a funciones @cpp_native (await nativeRequest(...)).
  awaitsNative(module: number, id: number): boolean {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Operand) {
      const kind = this.kindOf(module,edge.node);
      return (kind == NodeKind.CallExpression || kind == NodeKind.MemberCallExpression) && this.nativeCall(module,edge.node);
    }
    return false;
  }
  nativeCall(module: number, id: number): boolean {
    const targets: number[] = this.callTargets(module,id); if (targets.length == 0) return false;
    for (const target of targets) if (!this.nativeWrapper(target,0)) return false;
    return true;
  }
  // Una función @cpp_native, o una que solo la envuelve (sin escribir ni mover
  // nada y llamando solo a envoltorios así): `static get(u) { return get(u); }`.
  // Se mira la forma del cuerpo (un único `return llamada(...)`), no el resumen:
  // puede que aún no esté calculado cuando se pregunta.
  nativeWrapper(target: number, depth: number): boolean {
    const summary = this.summaries[target];
    if (this.native(summary.module,summary.node)) return true;
    if (depth > 4) return false;
    const body: number = this.childOf(summary.module,summary.node,EdgeRole.Body); if (body < 0) return false;
    let statements: number[] = []; for (const edge of this.node(summary.module,body).edges) if (edge.role == EdgeRole.Statements) statements.push(edge.node);
    if (statements.length != 1 || this.kindOf(summary.module,statements[0]) != NodeKind.ReturnStatement) return false;
    const value: number = this.childOf(summary.module,statements[0],EdgeRole.Value); if (value < 0) return false;
    const kind = this.kindOf(summary.module,value);
    if (kind != NodeKind.CallExpression && kind != NodeKind.MemberCallExpression) return false;
    for (const argument of this.node(summary.module,value).edges) if (argument.role == EdgeRole.Args && !this.plainArgument(summary.module,argument.node)) return false;
    const targets: number[] = this.callTargets(summary.module,value); if (targets.length == 0) return false;
    for (const callee of targets) if (callee == target || !this.nativeWrapper(callee,depth+1)) return false;
    return true;
  }
  // Argumentos de un envoltorio: parámetros, this.campo o literales (sin efectos).
  plainArgument(module: number, id: number): boolean {
    const kind = this.kindOf(module,id);
    if (kind == NodeKind.IdentifierExpression || kind == NodeKind.LiteralExpression) return true;
    if (kind == NodeKind.MemberExpression) return this.plainArgument(module,this.childOf(module,id,EdgeRole.Object));
    return false;
  }
  implemented(module: number, id: number): boolean { if (this.opaque(module,id)) return false; if (this.native(module,id)) return true; const body: number = this.childOf(module,id,EdgeRole.Body); return body >= 0 && this.node(module,body).start.kind != ";"; }
  asynchronous(target: number): boolean {
    const n: rc<AstNode> = this.node(this.summaries[target].module,this.summaries[target].node);
    return n.get(AttributeKind.Async) == "true" || n.get(AttributeKind.IsAsync) == "true";
  }
  executionOwner(module: number, id: number): number {
    const body: number = this.owner(this.binding.files[module].nodeScopes[id]);
    let at: number = id;
    while (at >= 0) {
      const n: rc<AstNode> = this.node(module,at);
      if (isCallableNodeKind(n.kind)) break;
      if (n.kind == NodeKind.Parameter && body >= 0 && this.asynchronous(body)) return this.summaries[body].creation;
      at = this.binding.files[module].parents[at];
    } return body;
  }
  taskSources(module: number, id: number): number[] { return this.points[this.vertex(module,id)].tasks; }
  sourceModule(vertex: number): number {
    let m: number = 0; for (let at: number = 0; at < this.offsets.length; at = at+1) if (this.offsets[at] <= vertex) m = at; return m;
  }
  taskCollection(module: number, id: number): boolean { const helper: string = this.helper(module,id); return helper != "" && ["all","race","promiseAll","promiseRace"].includes(helper); }
  suspensionNode(module: number, id: number): boolean { const n: rc<AstNode> = this.node(module,id); return n.kind == NodeKind.AwaitExpression || (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true") || this.taskCollection(module,id); }
  taskOperand(module: number, id: number): number { return this.childOf(module,id,this.taskCollection(module,id) ? EdgeRole.Args : this.kindOf(module,id) == NodeKind.ForOfStatement ? EdgeRole.Iterable : EdgeRole.Operand); }
  executionTargets(module: number, id: number): number[] {
    let targets: number[] = []; const n: rc<AstNode> = this.node(module,id);
    for (const target of this.callTargets(module,id)) {
      const creation: number = this.summaries[target].creation;
      targets.push(creation >= 0 && !this.suspensionNode(module,id) ? creation : target);
    } return targets;
  }
  addTask(vertex: number, source: number): void {
    if (!this.points[vertex].tasks.includes(source)) { this.points[vertex].tasks.push(source); this.changed = true; this.scheduleVertex(vertex); }
  }
  // Llamada directa a uno de estos operadores de memoria.
  memoryHelper(module: number, id: number): boolean { const helper: string = this.helper(module,id); return helper == "ref" || helper == "constRef" || helper == "move"; }
  root(module: number, id: number): number {
    let at: number = id;
    while (at >= 0) {
      const n: rc<AstNode> = this.node(module,at);
      if (n.kind == NodeKind.IdentifierExpression) {
        let sid: number = this.reference(module,at); let remaining: number = this.binding.symbols.length;
        while (sid >= 0 && remaining > 0) { let next: number = -1; if (this.borrowRoots[sid] >= 0 && borrowedType(this.checked.symbolTypes[sid])) next = this.borrowRoots[sid]; if (next < 0 || next == sid) break; sid = next; remaining = remaining - 1; } return sid;
      }
      if (n.kind == NodeKind.NamedArgumentExpression) at = bindingChild(n,EdgeRole.Value);
      else if (n.kind == NodeKind.SpreadElement) at = bindingChild(n,EdgeRole.Expression);
      else if (n.kind == NodeKind.MemberExpression || n.kind == NodeKind.IndexExpression) at = bindingChild(n,EdgeRole.Object);
      else if (n.kind == NodeKind.CallExpression && this.memoryHelper(module,at)) at = bindingChild(n,EdgeRole.Args); else return -1;
    } return -1;
  }
  scheduleEdge(edge: number): void {
    if (this.edgeQueued[edge]) return;
    this.edgeQueued[edge] = true;
    if (this.propagating && edge <= this.edgeCursor) this.deferredAgenda.push(edge); else this.agenda.push(edge);
  }
  scheduleVertex(vertex: number): void {
    for (let edge: number = this.outgoingHeads[vertex]; edge >= 0; edge = this.outgoingNext[edge]) this.scheduleEdge(edge);
  }
  addEdge(source: number, target: number, callable: boolean): void {
    if (source < 0 || target < 0) return;
    // Deduplicate along the source's outgoing list instead of a global string-keyed Map:
    // no per-edge key strings, and no read-only Map lookup that lowering loads by value.
    for (let existing: number = this.outgoingHeads[source]; existing >= 0; existing = this.outgoingNext[existing]) if (this.edges[existing].target == target && this.edges[existing].callable == callable) return;
    const edge: number = this.edges.length;
    this.edges.push(new EffectEdge(source,target,callable));
    this.outgoingNext.push(this.outgoingHeads[source]); this.outgoingHeads[source] = edge;
    this.edgeQueued.push(false); this.scheduleEdge(edge); this.changed = true;
  }
  addTarget(vertex: number, target: number): void {
    if (vertex >= 0 && target >= 0 && this.points[vertex].addTarget(target)) { this.changed = true; this.scheduleVertex(vertex); }
  }
  addOrigin(vertex: number, symbol: number): void {
    if (vertex >= 0 && symbol >= 0 && this.points[vertex].addOrigin(symbol,this.originIndex[symbol])) { this.changed = true; this.scheduleVertex(vertex); }
  }
  returnVertex(summaryId: number): number { return this.nodes + this.binding.symbols.length + summaryId; }
  member(module: number, id: number): number {
    const direct: number = this.reference(module,id); if (direct >= 0) return direct;
    return this.checked.files[module].members[id];
  }
  arrayCallback(module: number, id: number): number {
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.CallExpression && ["optionalMap","optionalAndThen"].includes(this.helper(module,id))) { let at: number = 0; for (const edge of n.edges) if (edge.role == EdgeRole.Args) { if (at == 1) return edge.node; at = at+1; } return -1; }
    if (n.kind != NodeKind.MemberCallExpression || !callbackMethods.includes(n.get(AttributeKind.Method))) return -1;
    const receiver: string = memoryValue(this.receiver(module,id));
    const collection: boolean = ["Map","Set"].includes(genericBase(receiver)) && n.get(AttributeKind.Method) == "forEach";
    const optional: boolean = genericBase(receiver) == "Optional" && ["map","andThen"].includes(n.get(AttributeKind.Method));
    if (!optional && !collection && (!receiver.endsWith("[]") || !["map","filter","reduce","reduceRight","forEach","find","findIndex","findLast","findLastIndex","some","every","flatMap","sort","toSorted"].includes(n.get(AttributeKind.Method)))) return -1;
    // El callback es siempre el primer argumento (reduce(callback, inicial?) como en TS).
    return bindingChild(n,EdgeRole.Args);
  }
  matchCallbacks(module: number, id: number): number[] {
    let callbacks: number[] = []; if (this.kindOf(module,id) != NodeKind.CallExpression || this.helper(module,id) != "match") return callbacks;
    let list: number = -1; for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) list = edge.node;
    if (list >= 0) for (const edge of this.node(module,list).edges) if (edge.role == EdgeRole.Elements) {
      let callback: number = -1; for (const value of this.node(module,edge.node).edges) if (value.role == EdgeRole.Args) callback = value.node;
      if (callback >= 0) callbacks.push(callback);
    }
    return callbacks;
  }
  synchronousCallbacks(module: number, id: number): number[] {
    const array: number = this.arrayCallback(module,id); if (array >= 0) return [array]; if (this.promiseNew(module,id)) return [bindingChild(this.node(module,id),EdgeRole.Args)]; return this.matchCallbacks(module,id);
  }
  // new Promise(f) llama a f en el momento y crea una tarea que, como sleep, no ejecuta nada más.
  promiseNew(module: number, id: number): boolean { return this.kindOf(module,id) == NodeKind.NewExpression && genericBase(this.checked.files[module].types[id]) == "Promise"; }
  // p.then(f), p.catch(f), p.finally(f): como setTimeout, guarda f y la llama más tarde.
  promiseChain(module: number, id: number): boolean { return this.kindOf(module,id) == NodeKind.MemberCallExpression && ["then","catch","finally"].includes(this.attributeOf(module,id,AttributeKind.Method)) && genericBase(memoryValue(this.receiver(module,id))) == "Promise"; }
  callbackInputs(module: number, id: number): number[] {
    const n: rc<AstNode> = this.node(module,id); let inputs: number[] = []; if (n.kind == NodeKind.NewExpression) return inputs;
    if (this.helper(module,id) == "match") return [bindingChild(n,EdgeRole.Args)];
    if (["optionalMap","optionalAndThen"].includes(this.helper(module,id))) return [bindingChild(n,EdgeRole.Args)];
    const method: string = n.get(AttributeKind.Method);
    if (method == "reduce" || method == "reduceRight") {
      // El acumulador sale del valor inicial o, sin él, del propio array.
      let at: number = 0; let initial: number = -1;
      for (const edge of n.edges) if (edge.role == EdgeRole.Args) { if (at == 1) initial = edge.node; at = at + 1; }
      inputs.push(initial >= 0 ? initial : bindingChild(n,EdgeRole.Object));
    }
    inputs.push(bindingChild(n,EdgeRole.Object));
    if (method == "sort" || method == "toSorted" || genericBase(memoryValue(this.receiver(module,id))) == "Map") inputs.push(bindingChild(n,EdgeRole.Object));
    return inputs;
  }
  borrowedSymbol(sid: number): boolean {
    if (sid < 0) return false;
    const s = this.binding.symbols[sid];
    return borrowedType(this.checked.symbolTypes[sid]);
  }
  borrowMode(sid: number): string {
    const s = this.binding.symbols[sid];
    return memoryMode(this.checked.symbolTypes[sid]);
  }
  receiver(module: number, id: number): string {
    // TypedFile owns every semantic table for the module. Read the required
    // entries directly rather than copying all tables on each graph query.
    const receiver: string = this.checked.files[module].receivers[id];
    return receiver != "" ? receiver : this.checked.files[module].types[this.childOf(module,id,EdgeRole.Object)];
  }
  builtin(module: number, id: number): boolean {
    if (this.suspensionNode(module,id)) {
      const sources: number[] = this.taskSources(module,this.taskOperand(module,id)); if (sources.length == 0) return this.taskCollection(module,id) || this.kindOf(module,id) == NodeKind.ForOfStatement;
      for (const source of sources) { if (source < 0) return false; const m: number = this.sourceModule(source); const creation: number = source-this.offsets[m]; const helper: string = this.helper(m,creation);
        // #198: también un método builtin (await http.get(...), fs.readFile(...)).
        if (helper != "sleep" && !this.promiseNew(m,creation) && nativeBuiltinSignatures(helper).length == 0 && !(this.kindOf(m,creation) == NodeKind.MemberCallExpression && this.builtin(m,creation)) && !this.nativeCall(m,creation)) return false; } return true;
    }
    if (this.synchronousCallbacks(module,id).length > 0) return false;
    const n: rc<AstNode> = this.node(module,id);
    const member: number = this.member(module,id); if (member >= 0 && this.binding.symbols[member].kind == "UnionVariant") return true;
    if (this.helper(module,id) != "") return true;
    if (n.kind == NodeKind.NewExpression && this.checked.files[module].selected[id] < 0) return true;
    if (n.kind == NodeKind.MemberCallExpression) {
      if (this.promiseChain(module,id)) return true;
      // Promise.all([…]).then(f): crear la tarea no ejecuta nada más.
      const user: number = this.binding.files[module].parents[id]; if (user >= 0 && this.receiver(module,id) == "!Promise" && this.promiseChain(module,user) && this.childOf(module,user,EdgeRole.Object) == id) return true;
      const object: number = bindingChild(n,EdgeRole.Object); const receiver: string = memoryValue(this.receiver(module,id));
      if (nativeBuiltinSignatures(receiver+"."+n.get(AttributeKind.Method)).length > 0) return true;
      return ["string","!Math","!JSON","!Date","!Object","!Array","Console"].includes(receiver) || receiver.endsWith("[]") || ["Optional","Result","Map","Set"].includes(genericBase(receiver));
    } return false;
  }
  unionReceiver(module: number, id: number): number {
    const n: rc<AstNode> = this.node(module,id);
    if (n.kind != NodeKind.MemberExpression && n.kind != NodeKind.MemberCallExpression) return -1;
    const object: number = bindingChild(n,EdgeRole.Object);
    for (const part of splitTypes(memoryValue(this.receiver(module,id)),"|")) {
      const base: string = genericBase(part) == "variant" ? genericArguments(part)[0] : part;
      const sid: number = canonicalSymbol(base); if (sid >= 0 && sid < this.binding.symbols.length && this.binding.symbols[sid].kind == "UnionDeclaration") return object;
    }
    return -1;
  }
  // Llamada directa a una función con cuerpo: callTargets devuelve siempre esa
  // misma función, así que basta enlazarla en la primera ronda.
  staticCall(module: number, id: number): boolean {
    if (this.suspensionNode(module,id) || this.synchronousCallbacks(module,id).length > 0 || this.unionReceiver(module,id) >= 0) return false;
    const selected: number = this.checked.files[module].selected[id]; const selectedModule: number = this.checked.files[module].selectedModules[id];
    return selected >= 0 && this.childOf(selectedModule,selected,EdgeRole.Body) >= 0 && this.functionIndex(selectedModule,selected) >= 0;
  }
  provide(name: string, target: number): void {
    const found: Optional<number[]> = this.providers.get(name); let list: number[] = found.isPresent() ? found.value() : [];
    if (target >= 0 && !list.includes(target)) { list.push(target); this.providers.set(name,list); }
  }
  collectProviders(): void {
    for (let at: number = 0; at < this.summaries.length; at = at+1) if (this.summaries[at].phase != "creation" && this.kindOf(this.summaries[at].module,this.summaries[at].node) == NodeKind.ClassMethod) this.provide(this.attributeOf(this.summaries[at].module,this.summaries[at].node,AttributeKind.Name),at);
    for (let m: number = 0; m < this.graph.modules.length; m = m+1) for (let id: number = 0; id < this.checked.files[m].types.length; id = id+1) {
      if (this.binding.files[m].nodeScopes[id] < 0) continue;
      const kind: NodeKind = this.kindOf(m,id);
      if (kind == NodeKind.ObjectProperty) {
        const name: string = this.attributeOf(m,id,AttributeKind.Key); const value: number = this.childOf(m,id,EdgeRole.Value); if (value < 0) continue;
        if (this.kindOf(m,value) == NodeKind.ArrowFunctionExpression) this.provide(name,this.functionIndex(m,value));
        else if (this.checked.files[m].types[value].indexOf("=>",0) >= 0) this.undecided.set(name,true);
      }
      if (kind == NodeKind.AssignmentExpression) {
        const target: number = this.childOf(m,id,EdgeRole.Target);
        if (target >= 0 && this.kindOf(m,target) == NodeKind.MemberExpression && this.checked.files[m].types[target].indexOf("=>",0) >= 0) this.undecided.set(this.attributeOf(m,target,AttributeKind.Property),true);
      }
      if (kind == NodeKind.ClassField || kind == NodeKind.Parameter) {
        const sid: number = this.binding.files[m].declarations[id];
        if (sid >= 0 && this.checked.symbolTypes[sid].indexOf("=>",0) >= 0 && (kind == NodeKind.ClassField || this.attributeOf(m,id,AttributeKind.ParameterProperty) == "true")) this.undecided.set(this.binding.symbols[sid].name,true);
      }
    }
  }
  provided(name: string, owner: number): boolean {
    if (this.undecided.has(name)) return true;
    const found: Optional<number[]> = this.providers.get(name); if (!found.isPresent()) return false;
    // Un literal de objeto vale siempre; de una clase tiene que ser un método suyo.
    for (const target of found.value()) if (owner < 0 || this.binding.files[this.summaries[target].module].parents[this.summaries[target].node] == this.binding.files[this.summaries[owner].module].parents[this.summaries[owner].node] && this.summaries[target].module == this.summaries[owner].module || this.kindOf(this.summaries[target].module,this.summaries[target].node) != NodeKind.ClassMethod) return true;
    return false;
  }
  // Un método de interfaz ejecuta el de alguna de las clases del programa que la cumplen: no
  // puede haber otras. Vacío si no se sabe con certeza cuáles son.
  implementers(method: number): number[] {
    const known: Optional<number[]> = this.contracts.get(method); if (known.isPresent()) return known.value();
    let result: number[] = []; const symbol = this.binding.symbols[method]; const found: Optional<number[]> = this.providers.get(symbol.name);
    let native: boolean = false; const contract: number = this.binding.files[symbol.module].parents[symbol.node];
    for (const edge of this.node(symbol.module,contract).edges) if (edge.role == EdgeRole.Decorators) native = true;
    if (!native && !this.undecided.has(symbol.name) && found.isPresent()) {
      let required: string[] = [];
      for (const edge of this.node(symbol.module,contract).edges) if (this.kindOf(symbol.module,edge.node) == NodeKind.InterfaceMethod && this.attributeOf(symbol.module,edge.node,AttributeKind.Optional) != "true") required.push(this.attributeOf(symbol.module,edge.node,AttributeKind.Name));
      for (const target of found.value()) {
        let complete: boolean = true;
        if (this.kindOf(this.summaries[target].module,this.summaries[target].node) == NodeKind.ClassMethod) for (const name of required) if (!this.provided(name,target)) complete = false;
        if (complete) result.push(target);
      }
    }
    this.contracts.set(method,result); return result;
  }
  // La llamada va a un método de interfaz del que se conocen todas las implementaciones.
  dispatched(module: number, id: number): boolean {
    if (this.kindOf(module,id) != NodeKind.MemberCallExpression) return false;
    const sid: number = this.member(module,id); return sid >= 0 && this.binding.symbols[sid].kind == "InterfaceMethod" && this.implementers(sid).length > 0;
  }
  // Con sus clases padre: new B() da valor también a los campos de A.
  constructed(classes: number[]): number[] {
    if (!this.tree.any) return classes; let result: number[] = classes;
    for (let at: number = 0; at < result.length; at = at+1) { const above: number = this.tree.above(result[at]); if (above >= 0 && !result.includes(above)) result.push(above); } return result;
  }
  // Un método redefinido puede ejecutar el de cualquier hija (--inheritance).
  overriding(module: number, id: number, result: ref<number[]>): void {
    if (!this.tree.any || this.kindOf(module,id) != NodeKind.MemberCallExpression || this.attributeOf(module,id,AttributeKind.Method).startsWith("$super.")) return;
    const found: Optional<number[]> = this.tree.overriders.get(this.member(module,id)); if (!found.isPresent()) return;
    for (const sid of found.value()) { const target: number = this.functionIndex(this.binding.symbols[sid].module,this.binding.symbols[sid].node); if (target >= 0 && !result.includes(target)) result.push(target); }
  }
  callTargets(module: number, id: number): number[] {
    let result: number[] = []; const n: rc<AstNode> = this.node(module,id);
    if (this.suspensionNode(module,id)) {
      for (const source of this.taskSources(module,this.taskOperand(module,id))) {
        if (source < 0) continue; const m: number = this.sourceModule(source);
        for (const target of this.callTargets(m,source-this.offsets[m])) if (this.asynchronous(target) && !result.includes(target)) result.push(target);
      } return result;
    }
    const callbacks: number[] = this.synchronousCallbacks(module,id);
    if (callbacks.length > 0) { for (const callback of callbacks) for (const target of this.points[this.vertex(module,callback)].targets) if (!result.includes(target)) result.push(target); return result; }
    const payload: number = this.unionReceiver(module,id);
    if (payload >= 0) return this.points[this.vertex(module,payload)].targets;
    const selected: number = this.checked.files[module].selected[id]; const selectedModule: number = this.checked.files[module].selectedModules[id];
    if (selected >= 0 && this.childOf(selectedModule,selected,EdgeRole.Body) >= 0) {
      const summaryId: number = this.functionIndex(selectedModule,selected); if (summaryId >= 0) result.push(summaryId); this.overriding(module,id,result); return result;
    }
    if (selected >= 0) this.overriding(module,id,result);
    const sid: number = n.kind == NodeKind.MemberCallExpression ? this.member(module,id) : this.reference(module,id);
    if (sid >= 0) for (const target of this.points[this.symbol(sid)].targets) if (!result.includes(target)) result.push(target);
    if (sid >= 0 && this.binding.symbols[sid].kind == "InterfaceMethod" && !this.implemented(this.binding.symbols[sid].module,this.binding.symbols[sid].node)) {
      const possible: number[] = this.implementers(sid); for (const target of possible) if (!result.includes(target)) result.push(target);
      if (possible.length > 0) return result;
    }
    if (result.length == 0 && selected >= 0) { const summaryId: number = this.functionIndex(selectedModule,selected); if (summaryId >= 0) result.push(summaryId); }
    return result;
  }
  callOrigins(module: number, id: number): number[] {
    const callbacks: number[] = this.synchronousCallbacks(module,id);
    if (callbacks.length > 0) { let origins: number[] = []; for (const callback of callbacks) for (const origin of this.points[this.vertex(module,callback)].origins) if (!origins.includes(origin)) origins.push(origin); return origins; }
    const payload: number = this.unionReceiver(module,id);
    if (payload >= 0) return this.points[this.vertex(module,payload)].origins;
    const sid: number = this.kindOf(module,id) == NodeKind.MemberCallExpression ? this.member(module,id) : this.reference(module,id);
    if (sid >= 0) return this.points[this.symbol(sid)].origins;
    let empty: number[] = []; return empty;
  }
  fieldOf(module: number, object: number, name: string): number {
    const text: string = memoryValue(this.checked.files[module].types[object]);
    const sid: number = canonicalSymbol(text);
    if (sid >= 0 && sid < this.binding.symbols.length) {
      const owner = this.binding.symbols[sid];
      for (let member: number = 0; member < this.binding.symbols.length; member = member + 1) {
        const s = this.binding.symbols[member];
        if (s.module == owner.module && s.name == name && s.scope >= 0 && this.binding.scopes[s.scope].node == owner.node) return member;
      }
    } return -1;
  }
  build(): void {
    const graphProfile=profileBegin();const graphStarted: number = Date.now(); let denseVisits: number = 0;
    if (this.trace) progressDetail("frontend: effect functions");
    // Discover all functions before resolving owners or allocating return vertices.
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let id: number = 0; id < this.checked.files[m].types.length; id = id + 1) {
      if (this.binding.files[m].nodeScopes[id] >= 0 && isCallableNodeKind(this.kindOf(m,id))) {
        let summary: EffectSummary = new EffectSummary(m,id); summary.unknown = !this.implemented(m,id); summary.external = this.opaque(m,id) || !this.implemented(m,id) || this.native(m,id);
        for (const e of this.node(m,id).edges) if (e.role == EdgeRole.Params) summary.parameters.push(this.binding.files[m].declarations[e.node]);
        this.functionIndices[this.vertex(m,id)] = this.summaries.length; this.summaries.push(summary);
      }
    }
    this.collectProviders();
    const bodyCount: number = this.summaries.length;
    for (let target: number = 0; target < bodyCount; target = target+1) if (this.asynchronous(target)) {
      const body = this.summaries[target]; let creation: EffectSummary = new EffectSummary(body.module,body.node);
      creation.phase = "creation"; creation.parameters = body.parameters; creation.unknown = body.unknown; this.summaries[target].creation = this.summaries.length; this.summaries.push(creation);
    }
    if (this.trace) progressDetail("frontend: effect points "+numberToString(this.nodes+this.binding.symbols.length+this.summaries.length));
    for (let i: number = 0; i < this.nodes + this.binding.symbols.length + this.summaries.length; i = i + 1) { this.points.push(new EffectPoint()); this.outgoingHeads.push(-1); }
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid+1) if (this.binding.symbols[sid].kind == "Parameter" && this.checked.symbolTypes[sid].indexOf("Promise<",0) >= 0 && this.checked.symbolTypes[sid].indexOf("=>",0) < 0) this.addTask(this.symbol(sid),-sid-1);
    for (let summaryId: number = 0; summaryId < this.summaries.length; summaryId = summaryId + 1) {
      const s = this.summaries[summaryId]; if (s.phase == "creation") continue; if (!s.unknown) this.addTarget(this.vertex(s.module,s.node),summaryId);
      const sid: number = this.binding.files[s.module].declarations[s.node]; if (sid >= 0 && !s.unknown) this.addTarget(this.symbol(sid),summaryId);
      for (const parameter of s.parameters) {
        if (parameter >= 0 && this.originIndex[parameter] < 0) { this.originIndex[parameter] = this.originCount; this.originCount = this.originCount+1; }
        this.addOrigin(this.symbol(parameter),parameter);
        const p = this.binding.symbols[parameter]; const value: number = this.childOf(p.module,p.node,EdgeRole.DefaultValue);
        if (value >= 0) this.addEdge(this.vertex(p.module,value),this.symbol(parameter),true);
      }
    }
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let id: number = 0; id < this.checked.files[m].types.length; id = id + 1) {
      if (id == 0 && this.trace) progressDetail("frontend: effect module "+numberToString(m));
      const scope: number = this.binding.files[m].nodeScopes[id]; if (scope < 0) continue;
      const n: rc<AstNode> = this.node(m,id); const vertex: number = this.vertex(m,id); const owner: number = this.executionOwner(m,id);
      if (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) != "true") {
        const sid: number = this.binding.files[m].declarations[bindingChild(n,EdgeRole.Binding)];
        if (sid >= 0) this.addEdge(this.vertex(m,bindingChild(n,EdgeRole.Iterable)),this.symbol(sid),true);
      }
      if (n.kind == NodeKind.IdentifierExpression || n.kind == NodeKind.MemberExpression) {
        const selected: number = this.checked.files[m].selected[id];
        if (selected >= 0) this.addTarget(vertex,this.functionIndex(this.checked.files[m].selectedModules[id],selected));
        else { const sid: number = this.member(m,id); if (sid >= 0) this.addEdge(this.symbol(sid),vertex,true); }
      }
      const payload: number = this.unionReceiver(m,id);
      if (payload >= 0 && n.kind == NodeKind.MemberExpression) this.addEdge(this.vertex(m,payload),vertex,true);
      if (n.kind == NodeKind.VariableDeclaration || n.kind == NodeKind.UsingDeclaration) {
        const sid: number = this.binding.files[m].declarations[id]; const init: number = bindingChild(n,EdgeRole.Initializer);
        if (sid >= 0 && init >= 0) this.addEdge(this.vertex(m,init),this.symbol(sid),true);
        for (const edge of n.edges) if (edge.role == EdgeRole.ArrayBindings || edge.role == EdgeRole.ObjectBindings) {
          const target: number = this.binding.files[m].declarations[edge.node]; const fallback: number = this.childOf(m,edge.node,EdgeRole.DefaultValue);
          if (target >= 0) { if (init >= 0) this.addEdge(this.vertex(m,init),this.symbol(target),true); if (fallback >= 0) this.addEdge(this.vertex(m,fallback),this.symbol(target),true); }
        }
      }
      if (n.kind == NodeKind.AssignmentExpression) {
        const target: number = bindingChild(n,EdgeRole.Target); const value: number = this.vertex(m,bindingChild(n,EdgeRole.Value));
        const root: number = this.root(m,target); if (root >= 0) this.addEdge(value,this.symbol(root),true);
        const member: number = this.checked.files[m].members[target]; if (member >= 0) this.addEdge(value,this.symbol(member),true);
      }
      if (n.kind == NodeKind.NewExpression && this.checked.files[m].constructionFields[id].length > 0 && functionParams(this.checked.files[m].signatures[id]).length > 0) {
        let at: number = 0; for (const edge of n.edges) if (edge.role == EdgeRole.Args) {
          const position: number = this.checked.files[m].argumentParameters[edge.node];
          if (position >= 0 && position < this.checked.files[m].constructionFields[id].length) {
            this.addEdge(this.vertex(m,edge.node),vertex,true); this.addEdge(this.vertex(m,edge.node),this.symbol(this.checked.files[m].constructionFields[id][position]),true);
          }
          at = at+1;
        }
      }
      if (n.kind == NodeKind.ObjectLiteralExpression) for (const e of n.edges) if (e.role == EdgeRole.Properties) {
        const property: rc<AstNode> = this.node(m,e.node); const value: number = this.vertex(m,bindingChild(property,EdgeRole.Value));
        this.addEdge(value,vertex,true); const member: number = this.fieldOf(m,id,property.get(AttributeKind.Key)); if (member >= 0) this.addEdge(value,this.symbol(member),true);
      }
      if (n.kind == NodeKind.ArrayLiteralExpression || n.kind == NodeKind.IndexExpression || n.kind == NodeKind.TernaryExpression || n.kind == NodeKind.AsExpression || n.kind == NodeKind.SatisfiesExpression || n.kind == NodeKind.NamedArgumentExpression || n.kind == NodeKind.SpreadElement) for (const e of n.edges) if (e.role != EdgeRole.Condition && e.role != EdgeRole.Index) this.addEdge(this.vertex(m,e.node),vertex,true);
      if (n.kind == NodeKind.ClassField) { const value: number = bindingChild(n,EdgeRole.DefaultValue); const sid: number = this.binding.files[m].declarations[id]; if (value >= 0 && sid >= 0) this.addEdge(this.vertex(m,value),this.symbol(sid),true); }
      if (n.kind == NodeKind.CallExpression && ["move","optionalSome","optionalValueOr","optionalOrElse","resultOk","resultErr","resultValueOr","ok","err"].includes(this.helper(m,id))) for (const edge of n.edges) if (edge.role == EdgeRole.Args) this.addEdge(this.vertex(m,edge.node),vertex,true);
      if ((n.kind == NodeKind.CallExpression || n.kind == NodeKind.MemberCallExpression) && this.member(m,id) >= 0 && this.binding.symbols[this.member(m,id)].kind == "UnionVariant") for (const edge of n.edges) if (edge.role == EdgeRole.Args) this.addEdge(this.vertex(m,edge.node),vertex,true);
      if (n.kind == NodeKind.MemberCallExpression && ["Optional","Result"].includes(genericBase(memoryValue(this.receiver(m,id))))) {
        if (["value","valueOr","error","orElse"].includes(n.get(AttributeKind.Method))) { this.addEdge(this.vertex(m,bindingChild(n,EdgeRole.Object)),vertex,true); for (const edge of n.edges) if (edge.role == EdgeRole.Args) this.addEdge(this.vertex(m,edge.node),vertex,true); }
      }
      if (n.kind == NodeKind.MemberCallExpression && n.get(AttributeKind.Method) == "get" && genericBase(memoryValue(this.receiver(m,id))) == "Map") this.addEdge(this.vertex(m,bindingChild(n,EdgeRole.Object)),vertex,true);
      if (n.kind == NodeKind.MemberCallExpression && memoryValue(this.receiver(m,id)).endsWith("[]") && ["filter","find","sort","slice","concat"].includes(n.get(AttributeKind.Method))) {
        this.addEdge(this.vertex(m,bindingChild(n,EdgeRole.Object)),vertex,true);
        if (n.get(AttributeKind.Method) == "concat") for (const edge of n.edges) if (edge.role == EdgeRole.Args) this.addEdge(this.vertex(m,edge.node),vertex,true);
      }
      if (n.kind == NodeKind.BinaryExpression && n.get(AttributeKind.Operator) == "??") for (const edge of n.edges) this.addEdge(this.vertex(m,edge.node),vertex,true);
      if (n.kind == NodeKind.ReturnStatement && owner >= 0) { const value: number = bindingChild(n,EdgeRole.Value); if (value >= 0) this.addEdge(this.vertex(m,value),this.returnVertex(owner),true); }
      if (n.kind == NodeKind.ArrowFunctionExpression) { const body: number = bindingChild(n,EdgeRole.Body); if (this.kindOf(m,body) != NodeKind.BlockStatement) this.addEdge(this.vertex(m,body),this.returnVertex(this.functionIndex(m,id)),true); }
      if (getMetaNodeIndex(this.checked.files[m],id) < 0 && (n.kind == NodeKind.CallExpression || n.kind == NodeKind.MemberCallExpression || n.kind == NodeKind.NewExpression || n.kind == NodeKind.AwaitExpression || (n.kind == NodeKind.ForOfStatement && n.get(AttributeKind.Await) == "true"))) this.calls.push(new EffectCall(m,id,owner));
      if (n.kind == NodeKind.MemberCallExpression && ["push","set","add"].includes(n.get(AttributeKind.Method))) {
        const root: number = this.root(m,bindingChild(n,EdgeRole.Object)); if (root >= 0) for (const e of n.edges) if (e.role == EdgeRole.Args) this.addEdge(this.vertex(m,e.node),this.symbol(root),true);
      }
    }
    for (const c of this.checked.captures) this.addEdge(this.symbol(c.symbol),this.vertex(c.module,c.closure),false);
    profileEnd("effect-graph-assembly",graphProfile);
    // New call edges and target sets may expose one another. Both are finite.
    this.changed = true; let graphPass: number = 0; let linked: boolean = false;
    while (this.changed) {
      const linkingProfile=profileBegin();
      graphPass = graphPass+1; if (this.trace) progressDetail("frontend: effect graph pass "+numberToString(graphPass)+", "+numberToString(this.edges.length)+" edges");
      this.changed = false;
      for (let callIndex: number = 0; callIndex < this.calls.length; callIndex = callIndex+1) {
      if (this.calls[callIndex].fixed) continue;
      const callModule: number = this.calls[callIndex].module;
      const callNode: number = this.calls[callIndex].node;
      if (graphPass == 1 && this.staticCall(callModule,callNode)) this.calls[callIndex].fixed = true;
      for (const target of this.callTargets(callModule,callNode)) {
        if (this.calls[callIndex].linked.has(target)) continue; this.calls[callIndex].linked.set(target,true);
        const summary = this.summaries[target];
        let at: number = 0;
        if (this.synchronousCallbacks(callModule,callNode).length > 0) {
          for (const input of this.callbackInputs(callModule,callNode)) {
            if (at < summary.parameters.length) this.addEdge(this.vertex(callModule,input),this.symbol(summary.parameters[at]),true); at = at + 1;
          }
          if (["reduce","reduceRight"].includes(this.attributeOf(callModule,callNode,AttributeKind.Method)) && summary.parameters.length > 0) this.addEdge(this.returnVertex(target),this.symbol(summary.parameters[0]),true);
        } else if (!this.suspensionNode(callModule,callNode)) for (const e of this.node(callModule,callNode).edges) if (e.role == EdgeRole.Args) {
          const position: number = argumentParameter(this.checked.files[callModule],e.node,at);
          if (position < summary.parameters.length) this.addEdge(this.vertex(callModule,e.node),this.symbol(summary.parameters[position]),true); at = at + 1;
        }
        const suspended: boolean = this.suspensionNode(callModule,callNode);
        if (this.asynchronous(target) && !suspended) {
          this.addTask(this.vertex(callModule,callNode),this.vertex(callModule,callNode));
          // A Task carries its frame origins, not the callable targets/results
          // returned by the suspended body.
          for (const edge of this.node(callModule,callNode).edges) if (edge.role == EdgeRole.Args || edge.role == EdgeRole.Object) this.addEdge(this.vertex(callModule,edge.node),this.vertex(callModule,callNode),false);
          const callee: number = this.reference(callModule,callNode); if (callee >= 0) this.addEdge(this.symbol(callee),this.vertex(callModule,callNode),false);
          for (const parameter of summary.parameters) { const symbol = this.binding.symbols[parameter]; const fallback: number = this.childOf(symbol.module,symbol.node,EdgeRole.DefaultValue); if (fallback >= 0) this.addEdge(this.vertex(symbol.module,fallback),this.vertex(callModule,callNode),false); }
        }
        else this.addEdge(this.returnVertex(target),this.vertex(callModule,callNode),true);
        if (suspended && this.kindOf(callModule,callNode) == NodeKind.ForOfStatement) {
          const sid: number = this.binding.files[callModule].declarations[this.childOf(callModule,callNode,EdgeRole.Binding)];
          if (sid >= 0) this.addEdge(this.returnVertex(target),this.symbol(sid),true);
        }
      }
      }
      for (let callIndex: number = 0; callIndex < this.calls.length; callIndex = callIndex+1) {
        if (this.calls[callIndex].tasks < 0) this.calls[callIndex].tasks = this.helper(this.calls[callIndex].module,this.calls[callIndex].node) == "sleep" || this.promiseNew(this.calls[callIndex].module,this.calls[callIndex].node) || ([NodeKind.CallExpression,NodeKind.MemberCallExpression].includes(this.kindOf(this.calls[callIndex].module,this.calls[callIndex].node)) && genericBase(this.checked.files[this.calls[callIndex].module].types[this.calls[callIndex].node]) == "Promise") ? 1 : 0;
        if (this.calls[callIndex].tasks == 0) continue;
        const call: EffectCall = this.calls[callIndex];
        if (this.helper(call.module,call.node) == "sleep" || this.promiseNew(call.module,call.node)) this.addTask(this.vertex(call.module,call.node),this.vertex(call.module,call.node));
        else if ([NodeKind.CallExpression,NodeKind.MemberCallExpression].includes(this.kindOf(call.module,call.node)) && genericBase(this.checked.files[call.module].types[call.node]) == "Promise") {
          const targets: number[] = this.callTargets(call.module,call.node); let unknown: boolean = targets.length == 0 && !this.builtin(call.module,call.node);
          // const wait = (ms) => sleep(ms): su función aún puede llegar en otra vuelta. Una tarea
          // desconocida no se puede quitar después, así que se espera a que nada más cambie.
          if (unknown && !linked) continue;
          for (const target of targets) if (this.summaries[target].unknown) unknown = true;
          if (unknown) this.addTask(this.vertex(call.module,call.node),-this.binding.symbols.length-this.vertex(call.module,call.node)-1);
          else if (targets.length == 0) this.addTask(this.vertex(call.module,call.node),this.vertex(call.module,call.node));
        }
      }
      // Point sets only grow. Each edge forwards each source entry once;
      // newly discovered call edges start at zero and receive the full set.
      profileEnd("effect-call-linking",linkingProfile,"round="+numberToString(graphPass));
      const propagationProfile=profileBegin();
      denseVisits = denseVisits+this.edges.length;
      this.propagating = true; this.edgeCursor = -1;
      while (this.agenda.values.length > 0) {
        const at: number = this.agenda.pop(); this.edgeCursor = at; this.edgeQueued[at] = false; this.edgeVisits = this.edgeVisits+1;
        let e = this.edges[at];
        if (e.callable) {
          while ((e.tasks) < this.points[e.source].tasks.length) { this.addTask(e.target,this.points[e.source].tasks[e.tasks]); e.tasks = e.tasks+1; }
          while ((e.targets) < this.points[e.source].targets.length) { this.addTarget(e.target,this.points[e.source].targets[e.targets]); e.targets = e.targets+1; }
        }
        while ((e.origins) < this.points[e.source].origins.length) { this.addOrigin(e.target,this.points[e.source].origins[e.origins]); e.origins = e.origins+1; }
        this.edges[at] = e;
      }
      this.propagating = false; this.agenda = this.deferredAgenda; this.deferredAgenda = new EffectAgenda(); if (!this.changed && !linked) { linked = true; this.changed = true; }
      profileEnd("effect-propagation",propagationProfile,"round="+numberToString(graphPass)+" visits="+numberToString(this.edgeVisits));
    }
    profileEnd("effect-graph",graphProfile,"vertices="+numberToString(this.points.length)+" edges="+numberToString(this.edges.length)+" edge_visits="+numberToString(this.edgeVisits)+" rounds="+numberToString(graphPass)+" dense_visits="+numberToString(denseVisits));
    if (this.trace) progressDetail("frontend: effect graph complete, "+numberToString(this.edgeVisits)+" edge visits, "+numberToString(this.edges.length)+" edges, "+numberToString(graphPass)+" rounds, "+numberToString(denseVisits)+" dense baseline visits, "+numberToString(Date.now()-graphStarted)+" ms");
  }
  // Tamaño de los resúmenes de los destinos de una llamada: todos sus campos
  // solo crecen, así que no cambia si y solo si ningún resumen ha cambiado.
  targetsVersion(module: number, id: number): number {
    let total: number = 0;
    for (const target of this.executionTargets(module,id)) {
      total = total+1+this.summaries[target].reads.length+this.summaries[target].writes.length+this.summaries[target].moves.length+this.summaries[target].retains.length+this.summaries[target].invokes.length+this.summaries[target].borrows.length+this.summaries[target].callees.length;
      if (this.summaries[target].unknown) total = total+1; if (this.summaries[target].external) total = total+1;
    }
    return total;
  }
  addEffect(summaryId: number, sid: number, mode: string): void {
    if (summaryId < 0 || sid < 0 || (this.binding.symbols[sid].module) < 0) return;
    if (!["VariableDeclaration","Parameter","receiver"].includes(this.binding.symbols[sid].kind)) return;
    // Update the selected set in place. Copying every summary (including its
    // other effect vectors) for each propagated symbol made closure quadratic
    // in the size of the already accumulated summaries.
    if (mode == "read") { if (!this.summaries[summaryId].reads.includes(sid)) { this.summaries[summaryId].reads.push(sid); this.changed = true; } }
    else if (mode == "write") { if (!this.summaries[summaryId].writes.includes(sid)) { this.summaries[summaryId].writes.push(sid); this.changed = true; } }
    else if (!this.summaries[summaryId].moves.includes(sid)) { this.summaries[summaryId].moves.push(sid); this.changed = true; }
  }
  actualInput(module: number, id: number, parameter: number): number {
    if (this.synchronousCallbacks(module,id).length > 0) { const inputs: number[] = this.callbackInputs(module,id); return parameter < inputs.length ? inputs[parameter] : -1; }
    let position: number = 0;
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Args) { if (argumentParameter(this.checked.files[module],edge.node,position) == parameter) return edge.node; position = position + 1; }
    return -1;
  }
  mapRoot(call: EffectCall, target: number, sid: number): number {
    const parameters: number[] = this.summaries[target].parameters;
    for (let at: number = 0; at < parameters.length; at = at + 1) if (parameters[at] == sid) {
      const signature: string[] = functionParams(this.checked.files[call.module].signatures[call.node]);
      if (!this.borrowedSymbol(sid) && !(at < signature.length && borrowedType(signature[at]))) return -1;
      return this.root(call.module,this.actualInput(call.module,call.node,at));
    }
    if (this.binding.symbols[sid].kind == "receiver") return this.root(call.module,this.childOf(call.module,call.node,EdgeRole.Object));
    if (this.owner(this.binding.symbols[sid].scope) == target) return -1;
    for (const c of this.checked.captures) if (c.module == this.summaries[target].module && c.closure == this.summaries[target].node && c.symbol == sid && c.mode == "value") return -1;
    return sid;
  }
  // Un número o un texto que llega a lo que captura una closure no es algo que se pueda llamar.
  mayHoldFunction(sid: number): boolean { let text: string = memoryValue(this.checked.symbolTypes[sid]); while (text.endsWith("[]")) text = text.slice(0,text.length-2); return !primitiveType(text); }
  retain(summaryId: number, vertex: number): void {
    if (summaryId < 0 || vertex < 0) return;
    for (const origin of this.points[vertex].origins) if (!this.summaries[summaryId].retains.includes(origin)) { this.summaries[summaryId].retains.push(origin); this.changed = true; }
  }
  obligation(summaryId: number, call: number, callback: number, root: number, mode: string): void {
    if (callback < 0 || root < 0) return;
    for (const b of this.summaries[summaryId].borrows) if (b.call == call && b.callback == callback && b.root == root && b.mode == mode) return;
    this.summaries[summaryId].borrows.push(new EffectBorrow(call,callback,root,mode)); this.changed = true;
  }
  canRetain(module: number, id: number, position: number): boolean {
    if (this.synchronousCallbacks(module,id).length > 0) return false;
    const helper: string = this.helper(module,id);
    if ((["setTimeout","setInterval"].includes(helper) && position == 0) || this.promiseChain(module,id)) return true;
    if (this.kindOf(module,id) == NodeKind.MemberCallExpression && this.receiver(module,id) == "Server" && ["get","post","put","patch","delete"].includes(this.attributeOf(module,id,AttributeKind.Method)) && position == 1) return true;
    if (this.kindOf(module,id) == NodeKind.MemberCallExpression && this.attributeOf(module,id,AttributeKind.Method) == "on" && ["ProcessReadable","ChildProcess"].includes(this.receiver(module,id)) && position == 1) return true;
    if (this.helper(module,id) == "spawn") return true;
    if (this.builtin(module,id)) return false;
    let sourcePosition: number = 0;
    for (const e of this.node(module,id).edges) if (e.role == EdgeRole.Args) { if (sourcePosition == position) { position = argumentParameter(this.checked.files[module],e.node,position); break; } sourcePosition = sourcePosition + 1; }
    const targets: number[] = this.callTargets(module,id); if (targets.length == 0) return true;
    for (const target of targets) {
      if (this.asynchronous(target) && !this.summaries[target].unknown) continue;
      if ((this.summaries[target].unknown && !this.implemented(this.summaries[target].module,this.summaries[target].node)) || (position < this.summaries[target].parameters.length && this.summaries[target].retains.includes(this.summaries[target].parameters[position]))) return true;
    } return false;
  }
  // Las funciones que se guardan los argumentos en un objeto que les llega: this.lista.push(f), o
  // r.lista.push(f) con un rc<R>. Aparte de retains, que es un error si la closure toma prestado algo.
  keepArguments(): void {
    this.kept = []; for (const summary of this.summaries) this.kept.push([]);
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let id: number = 0; id < this.checked.files[m].types.length; id = id + 1) {
      const kind: NodeKind = this.kindOf(m,id); if (kind != NodeKind.AssignmentExpression && !(kind == NodeKind.MemberCallExpression && ["push","set","add","unshift"].includes(this.attributeOf(m,id,AttributeKind.Method)))) continue;
      const scope: number = this.binding.files[m].nodeScopes[id]; if (scope < 0) continue; const owner: number = this.executionOwner(m,id); if (owner < 0) continue;
      const target: number = this.childOf(m,id,kind == NodeKind.AssignmentExpression ? EdgeRole.Target : EdgeRole.Object); const root: number = this.root(m,target); if (root < 0) continue;
      const holder: string = this.binding.symbols[root].kind; if (holder != "receiver" && !(holder == "Parameter" && ["ref","rc"].includes(memoryMode(this.checked.symbolTypes[root])))) continue;
      for (const e of this.graph.modules[m].cached.result.ast.nodes[id].edges) if (e.role == EdgeRole.Value || e.role == EdgeRole.Args) this.keep(owner,this.vertex(m,e.node));
    }
    this.changed = true;
    while (this.changed) { this.changed = false; for (const call of this.calls) if (call.owner >= 0) { let at: number = 0; for (const e of this.node(call.module,call.node).edges) if (e.role == EdgeRole.Args) { if (this.keepsArgument(call.module,call.node,at)) this.keep(call.owner,this.vertex(call.module,e.node)); at = at + 1; } } }
  }
  keep(owner: number, vertex: number): void { for (const origin of this.points[vertex].origins) if (this.summaries[owner].parameters.includes(origin) && !this.kept[owner].includes(origin)) { this.kept[owner].push(origin); this.changed = true; } }
  keepsArgument(module: number, id: number, position: number): boolean {
    if (this.kindOf(module,id) != NodeKind.CallExpression && this.kindOf(module,id) != NodeKind.MemberCallExpression) return false; if (this.synchronousCallbacks(module,id).length > 0 || this.builtin(module,id)) return false;
    let at: number = 0; let parameter: number = position; for (const e of this.node(module,id).edges) if (e.role == EdgeRole.Args) { if (at == position) { parameter = argumentParameter(this.checked.files[module],e.node,position); break; } at = at + 1; }
    for (const target of this.callTargets(module,id)) if (parameter >= 0 && parameter < this.summaries[target].parameters.length && this.kept[target].includes(this.summaries[target].parameters[parameter])) return true;
    return false;
  }
  analyze(): void {
    if (this.trace) progressDetail("frontend: effects graph");
    this.build();
    const summariesProfile=profileBegin();
    if (this.trace) progressDetail("frontend: effects summaries");
    for (let m: number = 0; m < this.checked.files.length; m = m+1) for (let id: number = 0; id < this.checked.files[m].types.length; id = id+1) this.checked.files[m].taskSources[id] = this.taskSources(m,id);
    // Clases por símbolo declarado: antes cada `new` recorría todos los símbolos (#344).
    let classes: Map<number,number[]> = new Map<number,number[]>();
    for (let sid: number = 0; sid < this.binding.symbols.length; sid = sid+1) if (this.binding.symbols[sid].kind == "ClassDeclaration") {
      const declared: number = this.binding.files[this.binding.symbols[sid].module].declarations[this.binding.symbols[sid].node];
      const found: Optional<number[]> = classes.get(declared); let list: number[] = found.isPresent() ? found.value() : []; list.push(sid); classes.set(declared,list);
    }
    for (let m: number = 0; m < this.graph.modules.length; m = m + 1) for (let id: number = 0; id < this.checked.files[m].types.length; id = id + 1) {
      const scope: number = this.binding.files[m].nodeScopes[id]; if (scope < 0) continue; const owner: number = this.executionOwner(m,id); if (owner < 0) continue;
      // Sin copiar el nodo: solo se lee su clase, atributos e hijos (#344).
      const kind: NodeKind = this.kindOf(m,id);
      const helper: string = this.helper(m,id);
      if (helper != "" && helper != "numberToString" && nativeBuiltinSignatures(helper).length > 0) this.summaries[owner].external = true;
      if (helper != "" && ["print","printError","write","writeError","spawn"].includes(helper)) this.summaries[owner].external = true;
      if (kind == NodeKind.MemberCallExpression) {
        const receiver: string = this.receiver(m,id);
        if (["Server","Response","Request","Timer","HttpClientResponse"].includes(receiver)) this.summaries[owner].external = true;
        if (receiver == "Console" || receiver == "!Date" || (receiver == "!Math" && this.attributeOf(m,id,AttributeKind.Method) == "random")) this.summaries[owner].external = true;
      }
      if (kind == NodeKind.NewExpression) for (const sid of this.constructed(newClasses(classes,canonicalSymbol(this.checked.files[m].types[id])))) for (const e of this.node(this.binding.symbols[sid].module,this.binding.symbols[sid].node).edges) if (e.role == EdgeRole.Fields) {
        const value: number = this.childOf(this.binding.symbols[sid].module,e.node,EdgeRole.DefaultValue); if (value >= 0 && !this.inertValue(this.binding.symbols[sid].module,value)) this.summaries[owner].unknown = true;
      }
      if (kind == NodeKind.IdentifierExpression || kind == NodeKind.CallExpression) {
        const parent: number = this.binding.files[m].parents[id]; let writeOnly: boolean = false;
        if (parent >= 0) writeOnly = this.kindOf(m,parent) == NodeKind.AssignmentExpression && this.childOf(m,parent,EdgeRole.Target) == id;
        if (!writeOnly) this.addEffect(owner,this.reference(m,id),"read");
      }
      if (kind == NodeKind.CallExpression || kind == NodeKind.MemberCallExpression) {
        const params: string[] = functionParams(this.checked.files[m].signatures[id]); let at: number = 0;
        for (const edge of this.graph.modules[m].cached.result.ast.nodes[id].edges) if (edge.role == EdgeRole.Args) { const p: number = argumentParameter(this.checked.files[m],edge.node,at); if (p < params.length && memoryMode(params[p]) == "ref") this.addEffect(owner,this.root(m,edge.node),"write"); at = at+1; }
      }
      if (kind == NodeKind.AssignmentExpression || kind == NodeKind.CompoundAssignmentExpression || kind == NodeKind.UpdateExpression || kind == NodeKind.DeleteStatement) this.addEffect(owner,this.root(m,this.childOf(m,id,EdgeRole.Target)),"write");
      if (this.suspensionNode(m,id)) {
        this.addEffect(owner,this.root(m,this.taskOperand(m,id)),"move");
        for (const source of this.taskSources(m,this.taskOperand(m,id))) if (source >= 0) { const sourceModule: number = this.sourceModule(source); if (this.helper(sourceModule,source-this.offsets[sourceModule]) == "sleep") this.summaries[owner].external = true; }
      }
      if (helper == "move") this.addEffect(owner,this.root(m,this.childOf(m,id,EdgeRole.Args)),"move");
      if (kind == NodeKind.MemberCallExpression && (["push","pop","sort","shift","unshift","reverse","fill","splice","setLength","set","add","delete","clear"].includes(this.attributeOf(m,id,AttributeKind.Method)) || (this.attributeOf(m,id,AttributeKind.Method) == "take" && genericBase(memoryValue(this.checked.files[m].types[this.childOf(m,id,EdgeRole.Object)])) == "Optional"))) this.addEffect(owner,this.root(m,this.childOf(m,id,EdgeRole.Object)),"write");
      if (kind == NodeKind.ReturnStatement) { const value: number = this.childOf(m,id,EdgeRole.Value); if (value >= 0) for (const origin of this.points[this.vertex(m,value)].origins) if (!this.summaries[owner].returned.includes(origin)) this.summaries[owner].returned.push(origin); }
      if (kind == NodeKind.VariableDeclaration || kind == NodeKind.UsingDeclaration) {
        const sid: number = this.binding.files[m].declarations[id]; const init: number = this.childOf(m,id,EdgeRole.Initializer);
        if (sid >= 0 && this.owner(this.binding.symbols[sid].scope) != owner && init >= 0) this.retain(owner,this.vertex(m,init));
      }
      if (kind == NodeKind.AssignmentExpression || (kind == NodeKind.MemberCallExpression && ["push","set","add"].includes(this.attributeOf(m,id,AttributeKind.Method)))) {
        const root: number = this.root(m,this.childOf(m,id,kind == NodeKind.AssignmentExpression ? EdgeRole.Target : EdgeRole.Object));
        // Un primitivo se copia: escribirlo a través de un ref<T> no retiene nada.
        if (root >= 0 && (this.owner(this.binding.symbols[root].scope) != owner || borrowedType(this.checked.symbolTypes[root]))) for (const e of this.graph.modules[m].cached.result.ast.nodes[id].edges) if ((e.role == EdgeRole.Value || e.role == EdgeRole.Args) && !primitiveType(memoryValue(this.checked.files[m].types[e.node]))) this.retain(owner,this.vertex(m,e.node));
      }
    }
    for (const call of this.calls) if (call.owner >= 0 && !this.builtin(call.module,call.node)) {
      for (const origin of this.callOrigins(call.module,call.node)) if (this.mayHoldFunction(origin) && this.summaries[call.owner].parameters.includes(origin) && !this.summaries[call.owner].invokes.includes(origin)) this.summaries[call.owner].invokes.push(origin);
      for (const callback of this.callOrigins(call.module,call.node)) if (this.summaries[call.owner].parameters.includes(callback)) for (const parameter of this.summaries[call.owner].parameters) if (borrowedType(this.checked.symbolTypes[parameter])) this.obligation(call.owner,call.node,callback,parameter,memoryMode(this.checked.symbolTypes[parameter]));
      if (this.arrayCallback(call.module,call.node) >= 0) for (const callback of this.callOrigins(call.module,call.node)) if (this.summaries[call.owner].parameters.includes(callback)) this.obligation(call.owner,call.node,callback,this.root(call.module,this.childOf(call.module,call.node,EdgeRole.Object)),"constRef");
      const targets: number[] = this.executionTargets(call.module,call.node);
      // await de una promesa de C++ (@cpp_native o un envoltorio suyo): sin efectos.
      const awaitsNative: boolean = this.kindOf(call.module,call.node) == NodeKind.AwaitExpression && this.awaitsNative(call.module,call.node);
      if (targets.length == 0 && this.callOrigins(call.module,call.node).length == 0 && !awaitsNative) this.summaries[call.owner].unknown = true;
      for (const lease of this.checked.borrows) if (lease.end > lease.begin && lease.module == call.module && lease.owner == this.vertex(this.summaries[call.owner].module,this.summaries[call.owner].node) && (lease.begin) <= nodeBegin(this.node(call.module,call.node)) && (nodeBegin(this.node(call.module,call.node))) <= lease.end) {
        for (const parameter of this.callOrigins(call.module,call.node)) if (this.summaries[call.owner].parameters.includes(parameter)) this.obligation(call.owner,call.node,parameter,lease.root,lease.mode);
      }
    }
    for (let summaryId: number = 0; summaryId < this.summaries.length; summaryId = summaryId + 1) this.summaries[summaryId].returned = this.points[this.returnVertex(summaryId)].origins;
    this.changed = true;
    while (this.changed) {
      this.changed = false;
      for (let callIndex: number = 0; callIndex < this.calls.length; callIndex = callIndex+1) if (this.calls[callIndex].owner >= 0) {
        // Todo lo que hace una llamada depende solo de los resúmenes de sus
        // destinos, que solo crecen: si ninguno ha cambiado desde la última vez,
        // volver a procesarla no añade nada (#344).
        const version: number = this.targetsVersion(this.calls[callIndex].module,this.calls[callIndex].node);
        if (version == this.calls[callIndex].version) continue;
        this.calls[callIndex].version = version;
        const call: EffectCall = this.calls[callIndex];
        for (const target of this.executionTargets(call.module,call.node)) {
          const callee = this.summaries[target];
          for (const b of callee.borrows) {
            let callbackOrigins: number[] = []; let position: number = 0;
            for (const parameter of callee.parameters) {
              if (parameter == b.callback) { const input: number = this.actualInput(call.module,call.node,position); if (input >= 0) callbackOrigins = this.points[this.vertex(call.module,input)].origins; }
              position = position + 1;
            }
            if (!callee.parameters.includes(b.callback)) callbackOrigins.push(b.callback);
            for (const callback of callbackOrigins) if (this.summaries[call.owner].parameters.includes(callback)) this.obligation(call.owner,call.node,callback,this.mapRoot(call,target,b.root),b.mode);
          }
          for (const invoked of callee.invokes) {
            let origins: number[] = []; let argumentPosition: number = 0;
            for (const parameter of callee.parameters) {
              if (parameter == invoked) { const input: number = this.actualInput(call.module,call.node,argumentPosition); if (input >= 0) origins = this.points[this.vertex(call.module,input)].origins; }
              argumentPosition = argumentPosition + 1;
            }
            if (!callee.parameters.includes(invoked)) origins.push(invoked);
            for (const origin of origins) if (this.summaries[call.owner].parameters.includes(origin)) for (const lease of this.checked.borrows) if (lease.module == call.module && lease.owner == this.vertex(this.summaries[call.owner].module,this.summaries[call.owner].node) && (lease.begin) <= nodeBegin(this.node(call.module,call.node)) && (nodeBegin(this.node(call.module,call.node))) <= lease.end && lease.end > lease.begin) this.obligation(call.owner,call.node,origin,lease.root,lease.mode);
            for (const origin of origins) if (this.summaries[call.owner].parameters.includes(origin) && !this.summaries[call.owner].invokes.includes(origin)) { this.summaries[call.owner].invokes.push(origin); this.changed = true; }
          }
          if (this.synchronousCallbacks(call.module,call.node).length > 0) for (let p: number = 0; p < callee.parameters.length; p = p + 1) if (callee.retains.includes(callee.parameters[p])) {
            const input: number = this.actualInput(call.module,call.node,p); if (input >= 0) this.retain(call.owner,this.vertex(call.module,input));
          }
          for (const retained of callee.retains) if (!callee.parameters.includes(retained) && !this.summaries[call.owner].retains.includes(retained)) { this.summaries[call.owner].retains.push(retained); this.changed = true; }
          if (!this.summaries[call.owner].callees.includes(target)) { this.summaries[call.owner].callees.push(target); this.changed = true; }
          for (const sid of callee.reads) this.addEffect(call.owner,this.mapRoot(call,target,sid),"read");
          for (const sid of callee.writes) this.addEffect(call.owner,this.mapRoot(call,target,sid),"write");
          for (const sid of callee.moves) this.addEffect(call.owner,this.mapRoot(call,target,sid),"move");
          if (callee.unknown && !this.summaries[call.owner].unknown) { this.summaries[call.owner].unknown = true; this.changed = true; }
          if (callee.external && !this.summaries[call.owner].external) { this.summaries[call.owner].external = true; this.changed = true; }
        }
        let opaque: boolean = this.executionTargets(call.module,call.node).length == 0; for (const target of this.executionTargets(call.module,call.node)) if (this.summaries[target].unknown) opaque = true;
        if (opaque && !this.builtin(call.module,call.node)) {
          const receiver: number = this.childOf(call.module,call.node,EdgeRole.Object); if (receiver >= 0) this.retain(call.owner,this.vertex(call.module,receiver));
        }
        let at: number = 0;
        for (const e of this.node(call.module,call.node).edges) if (e.role == EdgeRole.Args) { if (this.canRetain(call.module,call.node,at)) this.retain(call.owner,this.vertex(call.module,e.node)); at = at + 1; }
      }
    }
    for (let start: number = 0; start < this.summaries.length; start = start + 1) {
      let pending: number[] = this.summaries[start].callees; let seen: number[] = [];
      for (let at: number = 0; at < pending.length; at = at + 1) { const target: number = pending[at]; if (target == start) this.summaries[start].recursive = true; if (!seen.includes(target)) { seen.push(target); for (const next of this.summaries[target].callees) pending.push(next); } }

    }
    this.keepArguments();
    profileEnd("effect-summaries",summariesProfile,"functions="+numberToString(this.summaries.length)+" calls="+numberToString(this.calls.length));
  }
}
