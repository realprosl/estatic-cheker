import { isIdentifierStartCode, isIdentifierPartCode, utf8CodePoint, utf8Width } from "../lexer/index";
import { AttributeKind, EdgeRole, AstNode } from "../parser/index";
import { ModuleGraph } from "../modules/index";
import { BindingResult, BindingSymbol } from "../binder/index";
import { canonicalSymbol, functionClose, functionParams, functionReturn, genericArguments, genericBase, literalKind, literalType, literalValue, memoryInner, memoryMode, bytesType, primitiveType, replaceType, semanticElement, semanticTuple, splitTypes } from "./types";
import { CheckResult } from "./model";

function identifier(text: string): boolean {
  if (text == "") return false;
  let at: number = 0;
  while (at < text.length) {
    const code: number = utf8CodePoint(text, at);
    if (at == 0 ? !isIdentifierStartCode(code) : !isIdentifierPartCode(code)) return false;
    at = at + utf8Width(text.charCodeAt(at));
  }
  return true;
}
function quoted(text: string): string {
  let result: string = "\"";
  for (let at: number = 0; at < text.length; at = at + 1) { const c: string = text.charAt(at); if (c == "\n") result = result + "\\n"; else if (c == "\r") result = result + "\\r"; else if (c == "\t") result = result + "\\t"; else if (c == "\"" || c == "\\") result = result + "\\" + c; else result = result + c; }
  return result + "\"";
}
// Escribe un tipo del checker ("#12[]", "Optional<@3>") como código fuente que se pueda volver a
// leer en ese punto de ese módulo (etsc migrate). "" si no se puede: un tipo interno, o uno cuyo
// nombre no se ve desde ahí.
export class TypeWriter {
  graph: ModuleGraph; binding: BindingResult; checked: CheckResult; module: number; scope: number; inner: number;
  constructor(graph: ModuleGraph, binding: BindingResult, checked: CheckResult) { this.graph = graph; this.binding = binding; this.checked = checked; this.module = -1; this.scope = -1; this.inner = -1; }
  // declaration: la función; body: su cuerpo, desde donde se ven sus parámetros de tipo.
  returnType(module: number, declaration: number, body: number, text: string): string {
    // Un nombre declarado dentro de la función no se ve en su firma.
    const outside: number = this.binding.files[module].parents[declaration]; this.module = module; this.scope = this.binding.files[module].nodeScopes[outside < 0 ? declaration : outside]; this.inner = this.binding.files[module].nodeScopes[body]; return this.write(text,[]);
  }
  origin(sid: number): number {
    let current: number = sid; let remaining: number = this.binding.symbols.length;
    while (current >= 0 && this.binding.symbols[current].target >= 0 && remaining > 0) { current = this.binding.symbols[current].target; remaining = remaining - 1; } return current;
  }
  visible(scope: number, name: string, sid: number): boolean {
    let current: number = scope;
    while (current >= 0) {
      for (const found of this.binding.scopes[current].symbols) if (this.binding.symbols[found].name == name && this.binding.symbols[found].types) return this.origin(found) == sid;
      current = this.binding.scopes[current].parent;
    } return false;
  }
  // Un tipo dentro de otro: con paréntesis si es una función, o una unión donde haría falta.
  grouped(text: string, unions: boolean, seen: string[]): string {
    const written: string = this.write(text,seen); if (written == "") return "";
    return functionClose(text) >= 0 || (unions && (genericBase(text) == "Optional" || splitTypes(text,"|").length > 1)) ? "(" + written + ")" : written;
  }
  list(parts: string[], seen: string[]): string {
    let written: string[] = []; for (const part of parts) { const item: string = this.write(part,seen); if (item == "") return ""; written.push(item); } return written.join(", ");
  }
  write(text: string, seen: string[]): string {
    if (text == "" || text.startsWith("!") || seen.length > 12) return "";
    if (primitiveType(text) || bytesType(text)) return text;
    if (functionClose(text) >= 0) {
      let params: string[] = []; const inputs: string[] = functionParams(text);
      for (let at: number = 0; at < inputs.length; at = at + 1) {
        // Un parámetro rest no se puede escribir en un tipo función.
        if (inputs[at].startsWith("...")) return ""; const input: string = this.write(inputs[at],seen); if (input == "") return ""; params.push("a" + numberToString(at) + ": " + input);
      }
      const returns: string = this.write(functionReturn(text),seen); return returns == "" ? "" : "(" + params.join(", ") + ") => " + returns;
    }
    if (literalType(text) && splitTypes(text,"|").length == 1) return literalKind(text) == "string" ? quoted(literalValue(text)) : literalValue(text);
    const parts: string[] = splitTypes(text,"|");
    if (parts.length > 1) { let written: string[] = []; for (const part of parts) { const item: string = this.grouped(part,false,seen); if (item == "") return ""; written.push(item); } return written.join(" | "); }
    if (splitTypes(text,"&").length > 1) return "";
    if (genericBase(text) == "Optional") { const inside: string = genericArguments(text)[0]; const value: string = functionClose(inside) >= 0 ? this.grouped(inside,false,seen) : this.write(inside,seen); return value == "" ? "" : value + " | undefined"; }
    if (text.endsWith("[]")) { const element: string = this.grouped(semanticElement(text),true,seen); return element == "" ? "" : element + "[]"; }
    if (semanticTuple(text)) { if (text.includes("...")) return ""; const items: string = this.list(splitTypes(text.slice(1,text.length - 1),","),seen); return items == "" ? "" : "[" + items + "]"; }
    if (memoryMode(text) != "") { const value: string = this.write(memoryInner(text),seen); return value == "" ? "" : memoryMode(text) + "<" + value + ">"; }
    if (text.startsWith("@")) return this.named(canonicalSymbol("#" + text.slice(1,text.length)),this.inner);
    const base: string = genericBase(text);
    if (text.startsWith("#")) {
      const sid: number = canonicalSymbol(text); if (sid < 0 || sid >= this.binding.symbols.length) return ""; const symbol: rc<BindingSymbol> = this.binding.symbols[sid];
      if (symbol.name.startsWith("__Lit") || symbol.name.startsWith("__Obj_")) return this.shape(symbol,text,seen);
      const name: string = this.named(sid,this.scope); if (name == "" || base == "") return name;
      const args: string = this.list(genericArguments(text),seen); return args == "" ? "" : name + "<" + args + ">";
    }
    if (["Promise","Map","Set","Result","Generator","AsyncGenerator","weak","WeakMap","WeakSet","IteratorResult"].includes(base)) { const args: string = this.list(genericArguments(text),seen); return args == "" ? "" : base + "<" + args + ">"; }
    // Los demás tipos del lenguaje sin argumentos (JsonValue, Timer…) se llaman como se escriben.
    return identifier(text) ? text : "";
  }
  named(sid: number, scope: number): string {
    if (sid < 0 || sid >= this.binding.symbols.length) return ""; const name: string = this.binding.symbols[sid].name;
    return identifier(name) && !name.startsWith("__") && this.visible(scope,name,sid) ? name : "";
  }
  // Un objeto sin nombre: { id: number; title: string }.
  shape(symbol: constRef<BindingSymbol>, text: string, seen: string[]): string {
    if (seen.includes(text)) return ""; let inside: string[] = seen; inside.push(text); let fields: string[] = []; let params: string[] = []; const args: string[] = genericArguments(text);
    const owner: rc<AstNode> = this.graph.modules[symbol.module].cached.result.ast.nodes[symbol.node];
    for (const edge of owner.edges) if (edge.role == EdgeRole.TypeParameters) params.push("@" + numberToString(this.binding.files[symbol.module].declarations[edge.node]));
    for (const edge of owner.edges) {
      if (edge.role == EdgeRole.TypeParameters) continue; if (edge.role != EdgeRole.Fields) return "";
      const field: rc<AstNode> = this.graph.modules[symbol.module].cached.result.ast.nodes[edge.node]; const name: string = field.get(AttributeKind.Name); if (!identifier(name)) return "";
      let value: string = this.checked.symbolTypes[this.binding.files[symbol.module].declarations[edge.node]]; const optional: boolean = field.get(AttributeKind.Optional) == "true";
      for (let at: number = 0; at < params.length && at < args.length; at = at + 1) value = replaceType(value,params[at],args[at]);
      if (optional && genericBase(value) == "Optional") value = genericArguments(value)[0];
      const written: string = this.write(value,inside); if (written == "") return ""; fields.push(name + (optional ? "?: " : ": ") + written);
    }
    return fields.length == 0 ? "" : "{ " + fields.join("; ") + " }";
  }
}
