import { AttributeKind, EdgeRole, NodeKind } from "../parser/index";
import { ModuleGraph } from "../modules/index";
import { BindingResult } from "../binder/index";
import { CheckResult } from "./model";
import { canonicalSymbol, genericArguments, genericBase, replaceType } from "./types";

function bare(text: string): string {
  const b: string = genericBase(text);
  return (b == "rc" || b == "constRc" || b == "ref" || b == "constRef" || b == "readonly") ? bare(genericArguments(text)[0]) : text;
}
// Las clases que extienden a otra (--inheritance, #535). El checker deja en el tipo del nodo de cada
// clase hija el de su padre, con los parámetros de tipo de la hija: Base<@T>.
export class ClassTree {
  graph: ModuleGraph; binding: BindingResult; checked: CheckResult;
  parents: Map<number,string>; any: boolean;
  // Método → los que lo redefinen en clases más abajo, a cualquier distancia.
  overriders: Map<number,number[]>;
  constructor(graph: ModuleGraph, binding: BindingResult, checked: CheckResult) {
    this.graph = graph; this.binding = binding; this.checked = checked; this.parents = new Map<number,string>(); this.any = false; this.overriders = new Map<number,number[]>();
    for (let m: number = 0; m < graph.modules.length; m = m + 1) if (graph.modules[m].inheritance) this.any = true;
    if (!this.any) return;
    for (let sid: number = 0; sid < binding.symbols.length; sid = sid + 1) {
      const s = binding.symbols[sid]; if (s.kind != "ClassDeclaration" || s.module < 0 || s.node < 0 || !graph.modules[s.module].inheritance) continue;
      if (graph.modules[s.module].cached.result.ast.nodes[s.node].kind != NodeKind.ClassDeclaration || graph.modules[s.module].cached.result.ast.nodes[s.node].get(AttributeKind.Extends) == "") continue;
      const text: string = bare(checked.files[s.module].types[s.node]); if (canonicalSymbol(text) >= 0) this.parents.set(sid,text);
    }
    for (let sid: number = 0; sid < binding.symbols.length; sid = sid + 1) if (this.parents.has(sid)) {
      const own: number[] = this.methods(sid); let at: number = this.above(sid); let steps: number = 0;
      while (at >= 0 && steps < 64) {
        for (const method of this.methods(at)) for (const mine of own) if (binding.symbols[mine].name == binding.symbols[method].name) { let list: number[] = this.overriders.get(method) ?? []; if (!list.includes(mine)) list.push(mine); this.overriders.set(method,list); }
        at = this.above(at); steps = steps + 1;
      }
    }
  }
  above(sid: number): number { const text: Optional<string> = this.parents.get(sid); return text.isPresent() ? canonicalSymbol(text.value()) : -1; }
  // Los métodos de instancia de la propia clase.
  methods(sid: number): number[] {
    const s = this.binding.symbols[sid]; let result: number[] = [];
    for (const edge of this.graph.modules[s.module].cached.result.ast.nodes[s.node].edges) if (edge.role == EdgeRole.Methods) {
      const node = this.graph.modules[s.module].cached.result.ast.nodes[edge.node]; const symbol: number = this.binding.files[s.module].declarations[edge.node];
      if (symbol >= 0 && node.get(AttributeKind.IsStatic) != "true" && node.get(AttributeKind.Name) != "constructor") result.push(symbol);
    }
    return result;
  }
  // El padre de Caja<string>: Base<string>. "" si no tiene.
  base(text: string): string {
    if (!this.any) return ""; const value: string = bare(text); const sid: number = canonicalSymbol(value); if (sid < 0) return "";
    const found: Optional<string> = this.parents.get(sid); if (!found.isPresent()) return ""; let result: string = found.value(); const s = this.binding.symbols[sid]; const actuals: string[] = genericArguments(value); let at: number = 0;
    for (const edge of this.graph.modules[s.module].cached.result.ast.nodes[s.node].edges) if (edge.role == EdgeRole.TypeParameters && at < actuals.length) { result = replaceType(result,"@"+numberToString(this.binding.files[s.module].declarations[edge.node]),actuals[at]); at = at + 1; }
    return result;
  }
  // La clase de la cadena de `text` que declara ese nodo (un método); `text` si no es ninguna.
  owner(text: string, module: number, node: number): string {
    if (!this.any) return text; const parent: number = this.binding.files[module].parents[node]; let at: string = bare(text); let steps: number = 0;
    while (at != "" && steps < 64) { const s: number = canonicalSymbol(at); if (s >= 0 && this.binding.symbols[s].module == module && this.binding.symbols[s].node == parent) return at; at = this.base(at); steps = steps + 1; }
    return bare(text);
  }
  overridden(member: number): boolean { return this.any && this.overriders.has(member); }
}
