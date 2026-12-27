import { NodeKind, EdgeRole, AttributeKind, AstNode, isCallableNodeKind } from "../parser/index";
import { ModuleGraph } from "../modules/index";
import { BindingResult, bindingChild } from "../binder/index";

// Qué funciones de los módulos con excepciones pueden lanzar (estatic_ts#533). Solo hace falta
// si el programa mezcla los dos modos: al llamarlas desde código sin excepciones, el
// resultado es un Result<T, Error>. Se mira el árbol, antes de saber los tipos: un método se
// reconoce por su nombre, así que puede sobrar algún Result, pero no faltar.
// ¿Hay módulos del usuario con excepciones y otros sin ellas?
export function mixedModes(graph: constRef<ModuleGraph>): boolean {
  let on: boolean = false; let off: boolean = false;
  for (let m: number = 0; m < graph.modules.length; m = m + 1) {
    const file: string = graph.modules[m].file; if (graph.modules[m].exceptions) on = true;
    else if (!graph.prelude.includes(file) && !(graph.library != "" && file.startsWith(graph.library + "/"))) off = true;
  }
  return on && off;
}
export class Throwers {
  // constructors: algún constructor puede lanzar (para super(…) y para una clase que hereda el suyo).
  graph: ModuleGraph; binding: BindingResult; functions: Set<string>; methods: Set<string>; constructors: boolean;
  constructor(graph: ModuleGraph, binding: BindingResult) {
    this.graph = graph; this.binding = binding; this.functions = new Set<string>(); this.methods = new Set<string>(); this.constructors = false;
    let changed: boolean = true;
    while (changed) {
      const before: number = this.length();
      for (let m: number = 0; m < this.graph.modules.length; m = m + 1) if (this.graph.modules[m].exceptions) {
        const count: number = this.graph.modules[m].cached.result.ast.nodes.length;
        for (let id: number = 0; id < count; id = id + 1) if (isCallableNodeKind(this.node(m,id).kind) && !this.functions.has(this.key(m,id))) this.inspect(m,id);
      }
      changed = this.length() != before;
    }
  }
  length(): number { return this.functions.size + this.methods.size; }
  inherited(name: string): string { return name.startsWith("$super.") ? name.slice(7,name.length) : name; }
  key(module: number, id: number): string { return numberToString(module) + ":" + numberToString(id); }
  node(module: number, id: number): rc<AstNode> { return this.graph.modules[module].cached.result.ast.nodes[id]; }
  inspect(module: number, id: number): void {
    const n: rc<AstNode> = this.node(module,id); const body: number = bindingChild(n,EdgeRole.Body); if (body < 0 || !this.throws(module,body)) return;
    this.functions.add(this.key(module,id)); if (n.kind == NodeKind.ClassMethod && n.get(AttributeKind.Name) == "constructor") this.constructors = true;
    if (n.kind == NodeKind.ClassMethod && n.get(AttributeKind.Name) != "constructor") this.methods.add(n.get(AttributeKind.Name));
  }
  throws(module: number, id: number): boolean {
    const n: rc<AstNode> = this.node(module,id); if (n.kind == NodeKind.ThrowStatement) return true; if (isCallableNodeKind(n.kind)) return false;
    if (n.kind == NodeKind.NewExpression && n.get(AttributeKind.ClassName).startsWith("Promise")) for (const edge of n.edges) if (edge.role == EdgeRole.Args && isCallableNodeKind(this.node(module,edge.node).kind)) {
      // Con reject, o si lanza la propia función, la promesa puede fallar.
      const body: number = bindingChild(this.node(module,edge.node),EdgeRole.Body); let count: number = 0; for (const child of this.node(module,edge.node).edges) if (child.role == EdgeRole.Params) count = count + 1;
      if (count > 1 || (body >= 0 && this.throws(module,body))) return true;
    }
    const caught: boolean = n.kind == NodeKind.TryStatement && bindingChild(n,EdgeRole.Handler) >= 0;
    if ([NodeKind.CallExpression,NodeKind.MemberCallExpression,NodeKind.NewExpression].includes(n.kind) && this.reaches(module,id,-1,-1)) return true;
    for (const edge of n.edges) if (!(caught && edge.role == EdgeRole.Body) && this.throws(module,edge.node)) return true;
    return false;
  }
  // ¿Puede lanzar esta llamada? selected es la función ya resuelta por el checker, o -1.
  reaches(module: number, id: number, selectedModule: number, selected: number): boolean {
    const n: rc<AstNode> = this.node(module,id); if (selected >= 0 && selectedModule >= 0 && !this.graph.modules[selectedModule].exceptions) return false;
    if (selected >= 0 && selectedModule >= 0 && this.functions.has(this.key(selectedModule,selected))) return true;
    if (n.kind == NodeKind.MemberCallExpression) {
      if (n.get(AttributeKind.Method) == "$super." && this.constructors) return true;
      if (this.methods.has(this.inherited(n.get(AttributeKind.Method))) && (selected >= 0 || this.graph.modules[module].exceptions)) return true;
    }
    const symbol: number = this.binding.files[module].valueTargets[id]; if (symbol < 0 || this.binding.symbols[symbol].module < 0) return false;
    return this.declared(this.binding.symbols[symbol].module,this.binding.symbols[symbol].node);
  }
  declared(module: number, id: number): boolean {
    if (id < 0 || !this.graph.modules[module].exceptions) return false; const n: rc<AstNode> = this.node(module,id);
    if (n.kind == NodeKind.VariableDeclaration) { const value: number = bindingChild(n,EdgeRole.Initializer); return value >= 0 && this.functions.has(this.key(module,value)); }
    if (n.kind != NodeKind.ClassDeclaration) return this.functions.has(this.key(module,id));
    for (const edge of n.edges) if (edge.role == EdgeRole.Methods && this.node(module,edge.node).get(AttributeKind.Name) == "constructor" && this.functions.has(this.key(module,edge.node))) return true;
    if (this.graph.modules[module].inheritance && n.get(AttributeKind.Extends) != "" && this.constructors) return true;
    return false;
  }
}
