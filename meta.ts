// Utilidades compartidas de metaprogramación en compilación (estatic:meta, #449).
// Las usan el checker, el evaluador comptime/@etsgen y el lowering a IR.

import { AttributeKind, EdgeRole, NodeKind, AstNode, isCallableNodeKind } from "../parser/index";
import { ModuleGraph } from "../modules/index";
import { BindingResult, BindingSymbol, bindingChild } from "../binder/index";
import { CheckResult, TypedFile, getMetaNodeIndex } from "./model";
import { nativeNumericLiteral } from "./numeric";
import { canonicalSymbol, literalKind, literalType, literalTypePrefix, literalValue, memoryInner, memoryMode, memoryValue, replaceType, splitTypes } from "./types";

const metaIntrinsics: string[] = [
  "nameof", "typeName", "funcInfo", "paramNames",
  "currentFunction", "currentParams",
  "callerName", "callerLine", "argText",
  "fieldNames", "fieldsOf", "methodsOf", "enumValues",
  "hasField", "isSameType", "forEachField",
  "staticAssert", "compileError", "compileWarning",
  "embedText", "embedBytes", "buildEnv"
];

export function isMetaModuleFile(file: string): boolean {
  return file.endsWith("runtime/lib/meta.ts") || file.endsWith("runtime\\lib\\meta.ts");
}

export function metaOrigin(binding: constRef<BindingResult>, sid: number): number {
  let current: number = sid;
  let remaining: number = binding.symbols.length;
  while (current >= 0 && binding.symbols[current].target >= 0 && remaining > 0) {
    current = binding.symbols[current].target;
    remaining = remaining - 1;
  }
  return current;
}

export function metaIntrinsicName(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, sid: number): string {
  const origin: number = metaOrigin(binding, sid);
  if (origin < 0 || origin >= binding.symbols.length) return "";
  const sym: rc<BindingSymbol> = binding.symbols[origin];
  if (sym.module < 0 || sym.module >= graph.modules.length) return "";
  if (!isMetaModuleFile(graph.modules[sym.module].file)) return "";
  return metaIntrinsics.includes(sym.name) ? sym.name : "";
}

export function metaClassSymbol(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, className: string): number {
  for (let sid: number = 0; sid < binding.symbols.length; sid = sid + 1) {
    const sym: rc<BindingSymbol> = binding.symbols[sid];
    if (sym.kind == "ClassDeclaration" && sym.name == className && sym.module >= 0 && sym.module < graph.modules.length && isMetaModuleFile(graph.modules[sym.module].file)) {
      return sid;
    }
  }
  return -1;
}

// Formatea Optional<X> como "X | undefined".
function formatOptionalDisplay(text: string): string {
  let result: string = text;
  let at: number = result.indexOf("Optional<", 0);
  while (at >= 0) {
    let depth: number = 0;
    let end: number = -1;
    for (let k: number = at + 8; k < result.length; k = k + 1) {
      const c: string = result.charAt(k);
      if (c == "<") depth = depth + 1;
      if (c == ">" && result.charAt(k - 1) != "=") {
        depth = depth - 1;
        if (depth == 0) { end = k; break; }
      }
    }
    if (end < 0) break;
    const inner: string = result.slice(at + 9, end);
    const shown: string = inner.indexOf("|", 0) >= 0 || inner.indexOf("=>", 0) >= 0 ? "(" + inner + ")" : inner;
    result = result.slice(0, at) + shown + " | undefined" + result.slice(end + 1, result.length);
    at = result.indexOf("Optional<", 0);
  }
  return result;
}

// Desenvuelve envoltorios internos de memoria (rc<T>, constRc<T>, ref<T>, constRef<T>) en un tipo para mostrarlo legible.
function stripMemoryWrappers(text: string): string {
  let result: string = text;
  while (["rc", "constRc"].includes(memoryMode(result))) result = memoryInner(result);
  for (const wrapper of ["rc<", "constRc<"]) {
    let at: number = result.indexOf(wrapper, 0);
    while (at >= 0) {
      let depth: number = 0;
      let end: number = -1;
      for (let k: number = at + wrapper.length - 1; k < result.length; k = k + 1) {
        const c: string = result.charAt(k);
        if (c == "<") depth = depth + 1;
        if (c == ">" && result.charAt(k - 1) != "=") {
          depth = depth - 1;
          if (depth == 0) { end = k; break; }
        }
      }
      if (end < 0) break;
      result = result.slice(0, at) + result.slice(at + wrapper.length, end) + result.slice(end + 1, result.length);
      at = result.indexOf(wrapper, 0);
    }
  }
  return result;
}

// Forma legible de un tipo interno ("#42[]" -> "User[]", "Optional<number>" -> "number | undefined").
export function formatMetaType(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, checked: constRef<CheckResult>, input: string): string {
  let result: string = stripMemoryWrappers(input);
  result = formatOptionalDisplay(result);
  if (result.indexOf("$dict<", 0) >= 0 || result.indexOf("$obj", 0) >= 0 || result.indexOf("$some", 0) >= 0) {
    result = result.split("$dict<").join("Record<string, ").split("$obj").join("object").split("$some").join("unknown");
  }
  if (result.indexOf(literalTypePrefix(), 0) >= 0) {
    for (const part of splitTypes(result, "|")) {
      if (!literalType(part)) continue;
      const kind: string = literalKind(part);
      const value: string = literalValue(part);
      const shown: string = kind == "string" ? "\"" + value + "\"" : value;
      result = replaceType(result, part, shown);
    }
  }
  if (result.indexOf("#", 0) < 0 && result.indexOf("@", 0) < 0) return result;
  let out: string = "";
  let at: number = 0;
  while (at < result.length) {
    const ch: string = result.charAt(at);
    if ((ch == "#" || ch == "@") && at + 1 < result.length && result.charCodeAt(at + 1) >= 48 && result.charCodeAt(at + 1) <= 57) {
      let sid: number = 0;
      let end: number = at + 1;
      while (end < result.length && result.charCodeAt(end) >= 48 && result.charCodeAt(end) <= 57) {
        sid = sid * 10 + (result.charCodeAt(end) - 48);
        end = end + 1;
      }
      if (sid >= 0 && sid < binding.symbols.length && binding.symbols[sid].name != "") {
        const sym: rc<BindingSymbol> = binding.symbols[sid];
        if (sym.name.startsWith("__Lit")) {
          // Mostrar campos de un objeto literal sintético.
          let fields: string[] = [];
          if (sym.module >= 0 && sym.node >= 0) {
            for (let m: number = 0; m < binding.symbols.length; m = m + 1) {
              const f: rc<BindingSymbol> = binding.symbols[m];
              if (f.module == sym.module && f.scope >= 0 && binding.scopes[f.scope].node == sym.node && f.kind == "InterfaceField" && f.name != "") {
                fields.push(f.name + ": " + formatMetaType(graph, binding, checked, checked.symbolTypes[m]));
              }
            }
          }
          out = out + (fields.length == 0 ? "{}" : "{ " + fields.join("; ") + " }");
        } else {
          out = out + sym.name;
        }
        at = end;
        continue;
      }
    }
    out = out + ch;
    at = at + 1;
  }
  return out;
}

// Nombre portable del módulo para FuncInfo.module (sin rutas absolutas de /tmp ni de máquina).
export function formatMetaModuleName(graph: constRef<ModuleGraph>, targetModule: number): string {
  if (targetModule < 0 || targetModule >= graph.modules.length) return "<unknown>";
  const file: string = graph.modules[targetModule].file;
  if (graph.library != "" && file.startsWith(graph.library + "/")) {
    const rel: string = file.slice(graph.library.length + 1, file.length);
    return "estatic:" + (rel.endsWith(".ts") ? rel.slice(0, rel.length - 3) : rel);
  }
  if (graph.modules.length > 0) {
    const entry: string = graph.modules[0].file;
    const slash: number = entry.lastIndexOf("/");
    if (slash >= 0) {
      const dir: string = entry.slice(0, slash + 1);
      if (file.startsWith(dir)) return file.slice(dir.length, file.length);
    }
  }
  const lastSlash: number = file.lastIndexOf("/");
  return lastSlash >= 0 ? file.slice(lastSlash + 1, file.length) : file;
}

export class MetaEnclosing {
  name: string;
  params: string[];
  callableNode: number;
  constructor(name: string, params: string[], callableNode: number) {
    this.name = name; this.params = params; this.callableNode = callableNode;
  }
}

// Información del callable que contiene `id`: nombre (con variable para arrows asignadas) y parámetros.
export function enclosingCallableInfo(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, module: number, id: number): MetaEnclosing {
  const nodes = graph.modules[module].cached.result.ast.nodes;
  let scope: number = binding.files[module].nodeScopes[id];
  let nearestCallable: number = -1;
  let nearestParams: string[] = [];
  let resolvedName: string = "";

  while (scope >= 0) {
    const s = binding.scopes[scope];
    if (s.module == module && s.node >= 0 && s.node < nodes.length && isCallableNodeKind(nodes[s.node].kind)) {
      const fnNode: rc<AstNode> = nodes[s.node];
      if (nearestCallable < 0) {
        nearestCallable = s.node;
        for (const edge of fnNode.edges) if (edge.role == EdgeRole.Params) {
          nearestParams.push(nodes[edge.node].get(AttributeKind.Name));
        }
      }
      if (resolvedName == "") {
        if (fnNode.kind == NodeKind.FunctionDeclaration || fnNode.kind == NodeKind.ClassMethod) {
          const fnName: string = fnNode.get(AttributeKind.Name);
          if (fnName != "") resolvedName = fnName;
        } else if (fnNode.kind == NodeKind.ArrowFunctionExpression) {
          const parent: number = binding.files[module].parents[s.node];
          if (parent >= 0 && nodes[parent].kind == NodeKind.VariableDeclaration && bindingChild(nodes[parent], EdgeRole.Initializer) == s.node) {
            const varName: string = nodes[parent].get(AttributeKind.Name);
            if (varName != "") resolvedName = varName;
          } else if (parent >= 0 && nodes[parent].kind == NodeKind.AssignmentExpression && bindingChild(nodes[parent], EdgeRole.Value) == s.node) {
            const target: number = bindingChild(nodes[parent], EdgeRole.Target);
            if (target >= 0 && nodes[target].kind == NodeKind.IdentifierExpression) {
              const varName: string = nodes[target].get(AttributeKind.Name);
              if (varName != "") resolvedName = varName;
            }
          }
        }
      }
      if (resolvedName != "") break;
    }
    scope = s.parent;
  }

  if (resolvedName == "") resolvedName = "<module>";
  return new MetaEnclosing(resolvedName, nearestParams, nearestCallable);
}

// Convierte offset en unidades UTF-16 (lexer) a índice de bytes UTF-8 (std::string en nativo).
function utf16ByteIndex(text: string, units: number): number {
  let index: number = 0;
  let count: number = 0;
  while (index < text.length && count < units) {
    const c: number = text.charCodeAt(index);
    index = index + 1;
    if (c >= 128 && c < 192) continue;
    count = count + (c >= 240 ? 2 : 1);
  }
  while (index < text.length) {
    const c: number = text.charCodeAt(index);
    if (c < 128 || c >= 192) break;
    index = index + 1;
  }
  return index;
}

// Texto fuente exacto del nodo `id` en `module` (soporta ficheros normales, Unicode y expansiones @etsgen).
export function sourceSliceOf(graph: constRef<ModuleGraph>, module: number, id: number, fileText: string): string {
  if (module < 0 || module >= graph.modules.length || id < 0) return "";
  const nodes = graph.modules[module].cached.result.ast.nodes;
  if (id >= nodes.length) return "";
  const n: rc<AstNode> = nodes[id];
  if (n.generatedId != "") {
    for (const gs of graph.generatedSources) {
      if (gs.id == n.generatedId) {
        const start: number = n.generatedStart.offset;
        const end: number = n.generatedEnd.endOffset;
        if (start >= 0 && end >= start) {
          const bStart: number = utf16ByteIndex(gs.source, start);
          const bEnd: number = utf16ByteIndex(gs.source, end);
          if (bEnd <= gs.source.length) return gs.source.slice(bStart, bEnd);
        }
      }
    }
  }
  const start: number = n.start.offset;
  const end: number = n.end.endOffset;
  if (fileText != "" && start >= 0 && end >= start) {
    const bStart: number = utf16ByteIndex(fileText, start);
    const bEnd: number = utf16ByteIndex(fileText, end);
    if (bEnd <= fileText.length) return fileText.slice(bStart, bEnd);
  }
  // Respaldo con tokens si el archivo no está disponible en disco.
  const tokens = graph.modules[module].cached.result.tokens;
  let out: string = "";
  let prevEnd: number = -1;
  for (const tok of tokens) {
    if (tok.offset < start) continue;
    if (tok.endOffset > end) break;
    if (prevEnd >= 0 && tok.offset > prevEnd) out = out + " ";
    out = out + tok.lexeme;
    prevEnd = tok.endOffset;
  }
  return out;
}

export class MetaFieldInfo {
  name: string;
  symbol: number;
  fieldType: string;
  optional: boolean;
  isReadonly: boolean;
  visibility: string;
  hasDefault: boolean;
  constructor(
    name: string,
    symbol: number,
    fieldType: string,
    optional: boolean = false,
    isReadonly: boolean = false,
    visibility: string = "public",
    hasDefault: boolean = false
  ) {
    this.name = name; this.symbol = symbol; this.fieldType = fieldType;
    this.optional = optional; this.isReadonly = isReadonly; this.visibility = visibility; this.hasDefault = hasDefault;
  }
}

export class MetaMethodInfo {
  name: string;
  symbol: number;
  returnType: string;
  paramCount: number;
  isAsync: boolean;
  isStatic: boolean;
  visibility: string;
  constructor(
    name: string,
    symbol: number,
    returnType: string,
    paramCount: number,
    isAsync: boolean,
    isStatic: boolean,
    visibility: string
  ) {
    this.name = name; this.symbol = symbol; this.returnType = returnType;
    this.paramCount = paramCount; this.isAsync = isAsync; this.isStatic = isStatic; this.visibility = visibility;
  }
}

function parentClassOf(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  checked: constRef<CheckResult>,
  sid: number
): number {
  if (sid < 0 || sid >= binding.symbols.length) return -1;
  const s: rc<BindingSymbol> = binding.symbols[sid];
  if (s.kind != "ClassDeclaration" || s.module < 0 || s.node < 0) return -1;
  if (s.module >= checked.files.length || s.node >= checked.files[s.module].types.length) return -1;
  const n: rc<AstNode> = graph.modules[s.module].cached.result.ast.nodes[s.node];
  if (n.kind != NodeKind.ClassDeclaration || n.get(AttributeKind.Extends) == "") return -1;
  const parentType: string = memoryValue(checked.files[s.module].types[s.node]);
  const parentSid: number = canonicalSymbol(parentType);
  return parentSid != sid ? parentSid : -1;
}

function classDerives(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  checked: constRef<CheckResult>,
  derivedSid: number,
  baseSid: number
): boolean {
  let cur: number = derivedSid;
  let guard: number = 64;
  while (cur >= 0 && guard > 0) {
    if (cur == baseSid) return true;
    cur = parentClassOf(graph, binding, checked, cur);
    guard = guard - 1;
  }
  return false;
}

// Comprueba si un miembro (`ClassField`/`InterfaceField`/`ClassMethod`/`InterfaceMethod`) es visible desde `(callModule, callNode)`.
function isMemberVisibleFrom(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  checked: constRef<CheckResult>,
  callModule: number,
  callNode: number,
  memberSym: number,
  allowStatic: boolean
): boolean {
  const s: rc<BindingSymbol> = binding.symbols[memberSym];
  if (s.module < 0 || s.node < 0) return true;
  const n: rc<AstNode> = graph.modules[s.module].cached.result.ast.nodes[s.node];
  if (!allowStatic && n.get(AttributeKind.IsStatic) == "true") return false;
  const access: string = n.get(AttributeKind.Access);
  if (access != "private" && access != "protected") return true;
  const ownerNode: number = s.scope >= 0 ? binding.scopes[s.scope].node : -1;
  let scope: number = binding.files[callModule].nodeScopes[callNode];
  while (scope >= 0) {
    if (binding.scopes[scope].module == s.module && binding.scopes[scope].node == ownerNode) return true;
    scope = binding.scopes[scope].parent;
  }
  if (access == "protected" && ownerNode >= 0) {
    const parentClass: number = binding.files[s.module].declarations[ownerNode];
    scope = binding.files[callModule].nodeScopes[callNode];
    while (scope >= 0) {
      if (binding.scopes[scope].kind == "ClassDeclaration") {
        const insideClass: number = binding.files[callModule].declarations[binding.scopes[scope].node];
        if (insideClass >= 0 && parentClass >= 0 && classDerives(graph, binding, checked, insideClass, parentClass)) return true;
      }
      scope = binding.scopes[scope].parent;
    }
  }
  return false;
}

// Sustituye los parámetros de tipo de `classOrIfaceType` ("#42<number>") en un tipo de campo.
function instantiateFieldType(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  ownerSid: number,
  typeText: string,
  fieldType: string
): string {
  const lt: number = typeText.indexOf("<", 0);
  if (lt < 0 || !typeText.endsWith(">")) return fieldType;
  const inner: string = typeText.slice(lt + 1, typeText.length - 1);
  const args: string[] = splitTypes(inner, ",");
  const owner: rc<BindingSymbol> = binding.symbols[ownerSid];
  let result: string = fieldType;
  let at: number = 0;
  for (const edge of graph.modules[owner.module].cached.result.ast.nodes[owner.node].edges) {
    if (edge.role == EdgeRole.TypeParameters) {
      if (at < args.length) {
        const paramSid: number = binding.files[owner.module].declarations[edge.node];
        result = replaceType(result, "@" + numberToString(paramSid), args[at]);
      }
      at = at + 1;
    }
  }
  return result;
}

function inheritanceChainOf(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  checked: constRef<CheckResult>,
  ownerSid: number
): number[] {
  const owner: rc<BindingSymbol> = binding.symbols[ownerSid];
  let chain: number[] = [];
  if (owner.kind == "ClassDeclaration") {
    let cur: number = ownerSid;
    let guard: number = 64;
    while (cur >= 0 && guard > 0) {
      chain.push(cur);
      cur = parentClassOf(graph, binding, checked, cur);
      guard = guard - 1;
    }
    let reversed: number[] = [];
    for (let i: number = chain.length - 1; i >= 0; i = i - 1) reversed.push(chain[i]);
    return reversed;
  }
  chain.push(ownerSid);
  return chain;
}

// Campos de instancia visibles de una clase o interfaz (en orden: base -> derivada, sin duplicados).
export function collectVisibleFields(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  checked: constRef<CheckResult>,
  callModule: number,
  callNode: number,
  typeText: string
): MetaFieldInfo[] {
  const plain: string = memoryValue(typeText);
  const ownerSid: number = canonicalSymbol(plain);
  if (ownerSid < 0 || ownerSid >= binding.symbols.length) return [];
  const owner: rc<BindingSymbol> = binding.symbols[ownerSid];
  if (owner.kind != "ClassDeclaration" && owner.kind != "InterfaceDeclaration") return [];

  const chain: number[] = inheritanceChainOf(graph, binding, checked, ownerSid);
  let seen: string[] = [];
  let fields: MetaFieldInfo[] = [];
  for (const clsSid of chain) {
    const cls: rc<BindingSymbol> = binding.symbols[clsSid];
    if (cls.module < 0 || cls.node < 0) continue;
    const clsNode: rc<AstNode> = graph.modules[cls.module].cached.result.ast.nodes[cls.node];
    for (const edge of clsNode.edges) {
      if (edge.role != EdgeRole.Fields) continue;
      const fieldSid: number = binding.files[cls.module].declarations[edge.node];
      if (fieldSid < 0 || fieldSid >= binding.symbols.length) continue;
      const fSym: rc<BindingSymbol> = binding.symbols[fieldSid];
      if (fSym.name == "" || fSym.name.startsWith("__priv_") || fSym.name == "#resto") continue;
      if (seen.includes(fSym.name)) continue;
      if (!isMemberVisibleFrom(graph, binding, checked, callModule, callNode, fieldSid, false)) continue;
      seen.push(fSym.name);
      const fNode: rc<AstNode> = graph.modules[cls.module].cached.result.ast.nodes[edge.node];
      const rawType: string = fieldSid < checked.symbolTypes.length ? checked.symbolTypes[fieldSid] : "";
      const instType: string = clsSid == ownerSid ? instantiateFieldType(graph, binding, ownerSid, plain, rawType) : rawType;
      const access: string = fNode.get(AttributeKind.Access);
      const vis: string = access != "" ? access : "public";
      const opt: boolean = fNode.get(AttributeKind.Optional) == "true";
      const ro: boolean = fNode.get(AttributeKind.Readonly) == "true" || fNode.get(AttributeKind.Mutable) == "false";
      const hasDef: boolean = bindingChild(fNode, EdgeRole.DefaultValue) >= 0;
      fields.push(new MetaFieldInfo(fSym.name, fieldSid, instType, opt, ro, vis, hasDef));
    }
    // También campos declarados como parameter properties en el constructor (constructor(public x: number)).
    if (cls.kind == "ClassDeclaration") {
      for (const edge of clsNode.edges) {
        if (edge.role != EdgeRole.Methods) continue;
        const mNode: rc<AstNode> = graph.modules[cls.module].cached.result.ast.nodes[edge.node];
        if (mNode.get(AttributeKind.Name) != "constructor") continue;
        for (const pEdge of mNode.edges) {
          if (pEdge.role != EdgeRole.Params) continue;
          const pNode: rc<AstNode> = graph.modules[cls.module].cached.result.ast.nodes[pEdge.node];
          if (pNode.get(AttributeKind.ParameterProperty) != "true") continue;
          const pName: string = pNode.get(AttributeKind.Name);
          if (pName == "" || seen.includes(pName)) continue;
          let fieldSid: number = -1;
          for (let sid: number = 0; sid < binding.symbols.length; sid = sid + 1) {
            const cand: rc<BindingSymbol> = binding.symbols[sid];
            if (cand.kind == "ClassField" && cand.module == cls.module && cand.node == pEdge.node && cand.name == pName) { fieldSid = sid; break; }
          }
          if (fieldSid < 0) continue;
          if (!isMemberVisibleFrom(graph, binding, checked, callModule, callNode, fieldSid, false)) continue;
          seen.push(pName);
          const rawType: string = fieldSid < checked.symbolTypes.length ? checked.symbolTypes[fieldSid] : "";
          const instType: string = clsSid == ownerSid ? instantiateFieldType(graph, binding, ownerSid, plain, rawType) : rawType;
          const access: string = pNode.get(AttributeKind.Access);
          const vis: string = access != "" ? access : "public";
          const opt: boolean = pNode.get(AttributeKind.Optional) == "true";
          const ro: boolean = pNode.get(AttributeKind.Readonly) == "true";
          const hasDef: boolean = bindingChild(pNode, EdgeRole.DefaultValue) >= 0;
          fields.push(new MetaFieldInfo(pName, fieldSid, instType, opt, ro, vis, hasDef));
        }
      }
    }
  }
  return fields;
}

// Métodos visibles de una clase o interfaz (excluye constructor, sin duplicados por nombre en herencia).
export function collectVisibleMethods(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  checked: constRef<CheckResult>,
  callModule: number,
  callNode: number,
  typeText: string
): MetaMethodInfo[] {
  const plain: string = memoryValue(typeText);
  const ownerSid: number = canonicalSymbol(plain);
  if (ownerSid < 0 || ownerSid >= binding.symbols.length) return [];
  const owner: rc<BindingSymbol> = binding.symbols[ownerSid];
  if (owner.kind != "ClassDeclaration" && owner.kind != "InterfaceDeclaration") return [];

  const chain: number[] = inheritanceChainOf(graph, binding, checked, ownerSid);
  let seen: string[] = [];
  let methods: MetaMethodInfo[] = [];
  for (const clsSid of chain) {
    const cls: rc<BindingSymbol> = binding.symbols[clsSid];
    if (cls.module < 0 || cls.node < 0) continue;
    const clsNode: rc<AstNode> = graph.modules[cls.module].cached.result.ast.nodes[cls.node];
    for (const edge of clsNode.edges) {
      if (edge.role != EdgeRole.Methods) continue;
      const mNode: rc<AstNode> = graph.modules[cls.module].cached.result.ast.nodes[edge.node];
      const mName: string = mNode.get(AttributeKind.Name);
      if (mName == "" || mName == "constructor" || mName.startsWith("__")) continue;
      const mSid: number = binding.files[cls.module].declarations[edge.node];
      if (mSid < 0 || mSid >= binding.symbols.length) continue;
      if (!isMemberVisibleFrom(graph, binding, checked, callModule, callNode, mSid, true)) continue;
      if (seen.includes(mName)) continue;
      seen.push(mName);
      let paramCount: number = 0;
      for (const pe of mNode.edges) if (pe.role == EdgeRole.Params) paramCount = paramCount + 1;
      const sig: string = mSid < checked.symbolTypes.length ? checked.symbolTypes[mSid] : "";
      const arrowIdx: number = sig.lastIndexOf("=>");
      const rawRet: string = arrowIdx >= 0 ? sig.slice(arrowIdx + 2, sig.length).trim() : "void";
      const instRet: string = clsSid == ownerSid ? instantiateFieldType(graph, binding, ownerSid, plain, rawRet) : rawRet;
      const access: string = mNode.get(AttributeKind.Access);
      const vis: string = access != "" ? access : "public";
      const isAsync: boolean = mNode.get(AttributeKind.Async) == "true";
      const isStatic: boolean = mNode.get(AttributeKind.IsStatic) == "true";
      methods.push(new MetaMethodInfo(mName, mSid, formatMetaType(graph, binding, checked, instRet), paramCount, isAsync, isStatic, vis));
    }
  }
  return methods;
}

// Nombres de los miembros de un enum o tags de una union discriminada en orden de declaración.
export function collectEnumOrUnionValues(
  graph: constRef<ModuleGraph>,
  binding: constRef<BindingResult>,
  typeText: string
): string[] {
  const plain: string = memoryValue(typeText);
  const ownerSid: number = canonicalSymbol(plain);
  if (ownerSid < 0 || ownerSid >= binding.symbols.length) return [];
  const owner: rc<BindingSymbol> = binding.symbols[ownerSid];
  if (owner.module < 0 || owner.node < 0) return [];
  const decl: rc<AstNode> = graph.modules[owner.module].cached.result.ast.nodes[owner.node];
  let out: string[] = [];
  if (owner.kind == "EnumDeclaration") {
    for (const edge of decl.edges) {
      if (edge.role != EdgeRole.Members) continue;
      const mNode: rc<AstNode> = graph.modules[owner.module].cached.result.ast.nodes[edge.node];
      const name: string = mNode.get(AttributeKind.Name);
      if (name != "") out.push(name);
    }
  } else if (owner.kind == "UnionDeclaration") {
    for (const edge of decl.edges) {
      if (edge.role != EdgeRole.Variants) continue;
      const vNode: rc<AstNode> = graph.modules[owner.module].cached.result.ast.nodes[edge.node];
      const name: string = vNode.get(AttributeKind.Name);
      if (name != "") out.push(name);
    }
  }
  return out;
}

// Resuelve el nodo inicializador de una constante `const` del mismo módulo; -1 si no es constante.
function constInitInSameModule(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, module: number, id: number): number {
  if (id < 0 || module < 0 || module >= binding.files.length) return -1;
  const targets = binding.files[module].valueTargets;
  if (id >= targets.length) return -1;
  let sid: number = targets[id];
  while (sid >= 0 && sid < binding.symbols.length && binding.symbols[sid].target >= 0) sid = binding.symbols[sid].target;
  if (sid < 0 || sid >= binding.symbols.length) return -1;
  const sym: rc<BindingSymbol> = binding.symbols[sid];
  if (sym.module != module || sym.node < 0 || sym.kind != "VariableDeclaration") return -1;
  const decl: rc<AstNode> = graph.modules[module].cached.result.ast.nodes[sym.node];
  if (decl.get(AttributeKind.Mutable) == "true") return -1;
  return bindingChild(decl, EdgeRole.Initializer);
}

// Lee un string literal, const string, concatenación constante o intrínseco estatic:meta ("string"); "!meta:nonconst" si no es constante.
export function evalMetaStaticString(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, file: constRef<TypedFile>, module: number, id: number, depth: number = 0): string {
  if (id < 0 || depth > 8) return "!meta:nonconst";
  const n: rc<AstNode> = graph.modules[module].cached.result.ast.nodes[id];
  if (n.kind == NodeKind.LiteralExpression && n.get(AttributeKind.LiteralType) == "string") return n.get(AttributeKind.Value);
  const mIdx: number = getMetaNodeIndex(file, id);
  if (mIdx >= 0 && file.metaNodes[mIdx].kind == "string") return file.metaNodes[mIdx].text;
  if (n.kind == NodeKind.IdentifierExpression) {
    const init: number = constInitInSameModule(graph, binding, module, id);
    if (init >= 0) return evalMetaStaticString(graph, binding, file, module, init, depth + 1);
  }
  if (n.kind == NodeKind.BinaryExpression && n.get(AttributeKind.Operator) == "+") {
    const ls: string = evalMetaStaticString(graph, binding, file, module, bindingChild(n, EdgeRole.Left), depth + 1);
    const rs: string = evalMetaStaticString(graph, binding, file, module, bindingChild(n, EdgeRole.Right), depth + 1);
    if (ls != "!meta:nonconst" && rs != "!meta:nonconst") return ls + rs;
  }
  return "!meta:nonconst";
}

// Evalúa un número constante en compilación (literales, const, aritmética +/-/* y .length de meta arrays/strings).
// Devuelve NaN si no es constante (comprobado con `v == v`).
function evalMetaStaticNumber(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, file: constRef<TypedFile>, module: number, id: number, depth: number = 0): number {
  const nanVal: number = 0.0 / 0.0;
  if (id < 0 || depth > 8) return nanVal;
  const n: rc<AstNode> = graph.modules[module].cached.result.ast.nodes[id];
  if (n.kind == NodeKind.LiteralExpression && n.get(AttributeKind.LiteralType) == "number") {
    return nativeNumericLiteral(n.get(AttributeKind.Raw) == "" ? n.get(AttributeKind.Value) : n.get(AttributeKind.Raw)).value;
  }
  if (n.kind == NodeKind.IdentifierExpression) {
    const init: number = constInitInSameModule(graph, binding, module, id);
    if (init >= 0) return evalMetaStaticNumber(graph, binding, file, module, init, depth + 1);
  }
  if (n.kind == NodeKind.UnaryExpression && n.get(AttributeKind.Operator) == "-") {
    const inner: number = evalMetaStaticNumber(graph, binding, file, module, bindingChild(n, EdgeRole.Operand), depth + 1);
    return inner == inner ? -inner : nanVal;
  }
  if (n.kind == NodeKind.MemberExpression && n.get(AttributeKind.Member) == "length") {
    const objId: number = bindingChild(n, EdgeRole.Object);
    if (objId >= 0) {
      const mIdx: number = getMetaNodeIndex(file, objId);
      if (mIdx >= 0) {
        const meta = file.metaNodes[mIdx];
        if (meta.kind == "stringArray") return meta.items.length;
        if (meta.kind == "byteArray") return meta.byteValues.length;
        if (meta.kind == "fieldsOf") return meta.fieldInfos.length;
        if (meta.kind == "methodsOf") return meta.methodInfos.length;
        if (meta.kind == "string") return meta.text.length;
      }
      const sv: string = evalMetaStaticString(graph, binding, file, module, objId, depth + 1);
      if (sv != "!meta:nonconst") return sv.length;
    }
  }
  if (n.kind == NodeKind.BinaryExpression) {
    const op: string = n.get(AttributeKind.Operator);
    if (op == "+" || op == "-" || op == "*") {
      const lv: number = evalMetaStaticNumber(graph, binding, file, module, bindingChild(n, EdgeRole.Left), depth + 1);
      const rv: number = evalMetaStaticNumber(graph, binding, file, module, bindingChild(n, EdgeRole.Right), depth + 1);
      if (lv == lv && rv == rv) return op == "+" ? lv + rv : op == "-" ? lv - rv : lv * rv;
    }
  }
  return nanVal;
}

// Evalúa una expresión booleana constante en compilación (1 = true, 0 = false, -1 = no constante).
export function evalMetaStaticBool(graph: constRef<ModuleGraph>, binding: constRef<BindingResult>, file: constRef<TypedFile>, module: number, id: number, depth: number = 0): number {
  if (id < 0 || depth > 8) return -1;
  const n: rc<AstNode> = graph.modules[module].cached.result.ast.nodes[id];
  if (n.kind == NodeKind.LiteralExpression && n.get(AttributeKind.LiteralType) == "boolean") {
    return n.get(AttributeKind.Value) == "true" ? 1 : 0;
  }
  const mIdx: number = getMetaNodeIndex(file, id);
  if (mIdx >= 0) {
    const meta = file.metaNodes[mIdx];
    if (meta.kind == "bool") return meta.boolValue ? 1 : 0;
    if (meta.kind == "isSameType" && !meta.typeExpr.includes("@") && !meta.typeExprB.includes("@")) return meta.boolValue ? 1 : 0;
  }
  if (n.kind == NodeKind.IdentifierExpression) {
    const init: number = constInitInSameModule(graph, binding, module, id);
    if (init >= 0) return evalMetaStaticBool(graph, binding, file, module, init, depth + 1);
  }
  if (n.kind == NodeKind.UnaryExpression && n.get(AttributeKind.Operator) == "!") {
    const inner: number = evalMetaStaticBool(graph, binding, file, module, bindingChild(n, EdgeRole.Operand), depth + 1);
    return inner < 0 ? -1 : (inner == 1 ? 0 : 1);
  }
  if (n.kind == NodeKind.BinaryExpression) {
    const op: string = n.get(AttributeKind.Operator);
    const left: number = bindingChild(n, EdgeRole.Left);
    const right: number = bindingChild(n, EdgeRole.Right);
    if (op == "&&") {
      const l: number = evalMetaStaticBool(graph, binding, file, module, left, depth + 1);
      const r: number = evalMetaStaticBool(graph, binding, file, module, right, depth + 1);
      if (l == 0 || r == 0) return 0;
      if (l == 1 && r == 1) return 1;
      return -1;
    }
    if (op == "||") {
      const l: number = evalMetaStaticBool(graph, binding, file, module, left, depth + 1);
      const r: number = evalMetaStaticBool(graph, binding, file, module, right, depth + 1);
      if (l == 1 || r == 1) return 1;
      if (l == 0 && r == 0) return 0;
      return -1;
    }
    if (op == "==" || op == "===" || op == "!=" || op == "!==") {
      const ls: string = evalMetaStaticString(graph, binding, file, module, left, depth + 1);
      const rs: string = evalMetaStaticString(graph, binding, file, module, right, depth + 1);
      if (ls != "!meta:nonconst" && rs != "!meta:nonconst") {
        const eq: boolean = ls == rs;
        return (op == "==" || op == "===") ? (eq ? 1 : 0) : (eq ? 0 : 1);
      }
      const lb: number = evalMetaStaticBool(graph, binding, file, module, left, depth + 1);
      const rb: number = evalMetaStaticBool(graph, binding, file, module, right, depth + 1);
      if (lb >= 0 && rb >= 0) {
        const eq: boolean = lb == rb;
        return (op == "==" || op == "===") ? (eq ? 1 : 0) : (eq ? 0 : 1);
      }
      const lv: number = evalMetaStaticNumber(graph, binding, file, module, left, depth + 1);
      const rv: number = evalMetaStaticNumber(graph, binding, file, module, right, depth + 1);
      if (lv == lv && rv == rv) {
        const eq: boolean = lv == rv;
        return (op == "==" || op == "===") ? (eq ? 1 : 0) : (eq ? 0 : 1);
      }
    }
    if (op == ">" || op == ">=" || op == "<" || op == "<=") {
      const lv: number = evalMetaStaticNumber(graph, binding, file, module, left, depth + 1);
      const rv: number = evalMetaStaticNumber(graph, binding, file, module, right, depth + 1);
      if (lv == lv && rv == rv) {
        const ok: boolean = op == ">" ? lv > rv : op == ">=" ? lv >= rv : op == "<" ? lv < rv : lv <= rv;
        return ok ? 1 : 0;
      }
    }
  }
  return -1;
}

// True si la condición contiene un intrínseco estatic:meta dependiente de parámetros genéricos (@) que se decidirá al monomorfizar.
export function containsGenericMeta(graph: constRef<ModuleGraph>, file: constRef<TypedFile>, module: number, id: number): boolean {
  if (id < 0) return false;
  const mIdx: number = getMetaNodeIndex(file, id);
  if (mIdx >= 0) {
    const meta = file.metaNodes[mIdx];
    if (meta.kind == "isSameType" && (meta.typeExpr.includes("@") || meta.typeExprB.includes("@"))) return true;
  }
  const n: rc<AstNode> = graph.modules[module].cached.result.ast.nodes[id];
  if (n.kind == NodeKind.UnaryExpression) return containsGenericMeta(graph, file, module, bindingChild(n, EdgeRole.Operand));
  if (n.kind == NodeKind.BinaryExpression) {
    return containsGenericMeta(graph, file, module, bindingChild(n, EdgeRole.Left)) || containsGenericMeta(graph, file, module, bindingChild(n, EdgeRole.Right));
  }
  return false;
}


