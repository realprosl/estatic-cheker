import { AttributeKind, EdgeRole } from "../parser/index";
import { ModuleGraph } from "../modules/index";
import { BindingResult } from "../binder/index";
import { CheckResult } from "./model";
import { sharedType, memoryMode, memoryInner, ownedType, borrowedType, splitTypes, genericBase, genericArguments, functionClose, functionParams, semanticTuple, semanticElement, fixedArraySize, fixedArrayElement, replaceType, canonicalSymbol } from "./types";

// A structural property of canonical types, independent of expression syntax.
// Borrowed views do not own their referents. Callable signatures describe calls,
// not their environments; closure capture ownership is checked separately.
// Campos de instancia por declaración ("módulo:nodo"), en orden de símbolo.
// resourceType recorría todos los símbolos en cada tipo nominal (#344).
export class ResourceFields {
  owners: Map<string,number[]>; built: boolean;
  constructor() { this.owners = new Map<string,number[]>(); this.built = false; }
}
export function resourceFields(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>): ResourceFields {
  let fields: ResourceFields = new ResourceFields(); fields.built = true;
  for (let member: number = 0; member < binding.symbols.length; member = member + 1) {
    const kind: string = binding.symbols[member].kind; if (!["ClassField","InterfaceField","UnionVariant"].includes(kind)) continue;
    const module: number = binding.symbols[member].module; const scope: number = binding.symbols[member].scope; const node: number = binding.symbols[member].node;
    if (module < 0 || scope < 0) continue;
    if (graph.modules[module].cached.result.ast.nodes[node].get(AttributeKind.IsStatic) == "true") continue;
    const owner: number = kind == "UnionVariant" ? binding.files[module].parents[node] : binding.scopes[scope].node;
    const key: string = numberToString(module) + ":" + numberToString(owner);
    const found: Optional<number[]> = fields.owners.get(key); let list: number[] = found.isPresent() ? found.value() : []; list.push(member); fields.owners.set(key,list);
  }
  return fields;
}
function fieldsOf(fields: constRef<ResourceFields>, module: number, node: number): number[] {
  const found: Optional<number[]> = fields.owners.get(numberToString(module) + ":" + numberToString(node)); return found.isPresent() ? found.value() : [];
}
export function resourceType(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, checked: constRef<CheckResult>, fields: constRef<ResourceFields>, text: string, history: string[]): boolean {
  if (ownedType(text) || text == "Server") return true;
  if (borrowedType(text) || sharedType(text) || functionClose(text) >= 0) return false;
  if (memoryMode(text) != "") return resourceType(graph,binding,checked,fields,memoryInner(text),history);
  if (genericBase(text) == "Promise") return true;
  if (history.includes(text)) return false;
  if (history.length > 128) return true;
  let next: string[] = history; next.push(text);
  if (fixedArraySize(text) >= 0) return resourceType(graph,binding,checked,fields,fixedArrayElement(text),next);
  if (text.endsWith("[]")) return resourceType(graph,binding,checked,fields,semanticElement(text),next);
  if (semanticTuple(text)) { for (const item of splitTypes(text.slice(1,text.length-1),",")) if (resourceType(graph,binding,checked,fields,item,next)) return true; return false; }
  for (const separator of ["|","&"]) {
    const parts: string[] = splitTypes(text,separator);
    if (parts.length > 1) { for (const part of parts) if (resourceType(graph,binding,checked,fields,part,next)) return true; return false; }
  }
  if (genericBase(text) == "variant") return resourceType(graph,binding,checked,fields,genericArguments(text)[0],next);
  const arguments: string[] = genericArguments(text);
  if (["Optional","Result","Map","Set","pack"].includes(genericBase(text))) { for (const item of arguments) if (resourceType(graph,binding,checked,fields,item,next)) return true; return false; }
  const sid: number = canonicalSymbol(text);
  if (sid >= 0 && sid < binding.symbols.length) {
    const owner = binding.symbols[sid]; const declaration = graph.modules[owner.module].cached.result.ast.nodes[owner.node]; let tokens: string[] = [];
    for (const edge of declaration.edges) if (edge.role == EdgeRole.TypeParameters) tokens.push("@" + numberToString(binding.files[owner.module].declarations[edge.node]));
    for (const member of fieldsOf(fields,owner.module,owner.node)) {
      const field = binding.symbols[member];
      let value: string = checked.symbolTypes[member];
      for (let at: number = 0; at < tokens.length && at < arguments.length; at = at + 1) value = replaceType(value,tokens[at],arguments[at]);
      if (field.kind == "UnionVariant") { for (const payload of functionParams(value)) if (resourceType(graph,binding,checked,fields,payload,next)) return true; }
      else if (resourceType(graph,binding,checked,fields,value,next)) return true;
    }
  }
  return false;
}

export function resourceSubstitution(pattern: string, actual: string, token: string): string {
  if (pattern.startsWith("...")) pattern = pattern.slice(3,pattern.length);
  if (actual.startsWith("...")) actual = actual.slice(3,actual.length);
  if (pattern == token) return actual;
  // Un tipo función que devuelve un array ((T[]) => T[]) también termina en [].
  if (pattern.endsWith("[]") && actual.endsWith("[]") && functionClose(pattern) < 0 && functionClose(actual) < 0) return resourceSubstitution(semanticElement(pattern),semanticElement(actual),token);
  if (memoryMode(pattern) != "" && memoryMode(pattern) == memoryMode(actual)) return resourceSubstitution(memoryInner(pattern),memoryInner(actual),token);
  let patterns: string[] = []; let values: string[] = [];
  if (genericBase(pattern) != "" && genericBase(pattern) == genericBase(actual)) { patterns = genericArguments(pattern); values = genericArguments(actual); }
  else if (semanticTuple(pattern) && semanticTuple(actual)) { patterns = splitTypes(pattern.slice(1,pattern.length-1),","); values = splitTypes(actual.slice(1,actual.length-1),","); }
  else if (functionClose(pattern) >= 0 && functionClose(actual) >= 0) { patterns = functionParams(pattern); values = functionParams(actual); patterns.push(pattern.slice(functionClose(pattern)+3,pattern.length)); values.push(actual.slice(functionClose(actual)+3,actual.length)); }
  if (patterns.length != values.length) return ""; let inferred: string = "";
  for (let at: number = 0; at < patterns.length; at = at+1) {
    const value: string = resourceSubstitution(patterns[at],values[at],token);
    if (value != "") { if (inferred != "" && inferred != value) return "!conflicting-inference"; inferred = value; }
  }
  return inferred;
}
