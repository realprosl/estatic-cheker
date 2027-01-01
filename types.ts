// Canonical semantic types. Nominals and type variables use binding identity,
// so identically named declarations from separate modules never coincide.
export function splitTypes(text: string, separator: string): string[] {
  if ((separator == "|" || separator == "&") && functionClose(text) >= 0) { let callable: string[] = [text]; return callable; }
  // Lo normal es que no haya separador: sin recorrer el texto con la pila de paréntesis.
  if (text != "" && text.indexOf(separator,0) < 0) { let whole: string[] = [separator == "|" || separator == "&" ? ungroupElement(text.trim()) : text.trim()]; return whole; }
  let result: string[] = []; let round: number = 0; let square: number = 0; let angle: number = 0; let start: number = 0;
  // Códigos en vez de charAt: sin un string por carácter (#344). El separador
  // es siempre de un carácter ("|", "&", ",").
  const separatorCode: number = separator.length == 1 ? separator.charCodeAt(0) : -1;
  for (let i: number = 0; i < text.length; i = i + 1) {
    const c: number = text.charCodeAt(i);
    if (c == 40) round = round + 1; else if (c == 41) round = round - 1;
    else if (c == 91) square = square + 1; else if (c == 93) square = square - 1;
    else if (c == 60) angle = angle + 1; else if (c == 62 && (i == 0 || text.charCodeAt(i - 1) != 61)) angle = angle - 1;
    else if (c == separatorCode && round == 0 && square == 0 && angle == 0) { result.push(separator == "|" || separator == "&" ? ungroupElement(text.slice(start, i).trim()) : text.slice(start, i).trim()); start = i + 1; }
  }
  if (start < text.length) result.push(separator == "|" || separator == "&" ? ungroupElement(text.slice(start, text.length).trim()) : text.slice(start, text.length).trim()); return result;
}
export function joinTypes(parts: string[], separator: string): string {
  if (parts.length == 1) return parts[0];
  let values: string[] = [];
  for (const part of parts) values.push(functionClose(part) >= 0 ? "(" + part + ")" : part);
  return values.join(separator);
}
export function functionClose(text: string): number {
  if (!text.startsWith("(")) return -1; let depth: number = 0;
  for (let i: number = 0; i < text.length; i = i + 1) {
    const c: number = text.charCodeAt(i);
    if (c == 40) depth = depth + 1;
    if (c == 41) { depth = depth - 1; if (depth == 0 && i + 2 < text.length && text.charCodeAt(i + 1) == 61 && text.charCodeAt(i + 2) == 62) return i; }
  } return -1;
}
export function functionParams(text: string): string[] { const close: number = functionClose(text); if (close < 0) { let empty: string[] = []; return empty; } return splitTypes(text.slice(1, close), ","); }
export function functionReturn(text: string): string { const close: number = functionClose(text); return close < 0 ? "!error" : text.slice(close + 3, text.length); }
export function restPosition(text: string): number {
  const params: string[] = functionParams(text);
  for (let at: number = 0; at < params.length; at = at + 1) if (params[at].startsWith("...")) return at;
  return -1;
}
export function argumentType(text: string, spread: boolean): string {
  if (!text.startsWith("...")) return text;
  const array: string = text.slice(3,text.length);
  if (!array.endsWith("[]")) return "";
  return spread ? array : semanticElement(array);
}
const numericNames: string[] = ["number","i8","u8","i16","u16","i32","u32","i64","u64","f32","f64"];
export function numericType(text: string): boolean { return text.length <= 6 && numericNames.includes(text); }
// #241: los typed arrays y su tipo de elemento en el dialecto.
const typedArrayNames: string[] = ["Int8Array","Uint8Array","Int16Array","Uint16Array","Int32Array","Uint32Array","Float32Array","Float64Array"];
const typedArrayElements: string[] = ["i8","u8","i16","u16","i32","u32","f32","f64"];
const dataViewNames: string[] = ["Int8","Uint8","Int16","Uint16","Int32","Uint32","Float32","Float64"];
export function typedArrayElement(text: string): string {
  if (text.length < 9 || !text.endsWith("Array")) return "";
  for (let at: number = 0; at < typedArrayNames.length; at = at + 1) if (typedArrayNames[at] == text) return typedArrayElements[at];
  return "";
}
// ArrayBuffer, DataView o un typed array.
export function bytesType(text: string): boolean { return text == "ArrayBuffer" || text == "DataView" || typedArrayElement(text) != ""; }
export function dataViewAccessor(method: string): string {
  if (method.length < 7 || (!method.startsWith("get") && !method.startsWith("set"))) return "";
  const suffix: string = method.slice(3, method.length);
  for (let at: number = 0; at < dataViewNames.length; at = at + 1) if (dataViewNames[at] == suffix) return suffix;
  return "";
}
// Métodos que escriben en los bytes (requieren un receptor mutable).
export function bytesMutates(receiver: string, method: string): boolean {
  if (typedArrayElement(receiver) != "") return method == "fill" || method == "set";
  return receiver == "DataView" && method.startsWith("set") && dataViewAccessor(method) != "";
}
const primitiveNames: string[] = ["string","boolean","void","symbol","never","bigint"];
export function primitiveType(text: string): boolean { return text.length <= 7 && (numericType(text) || primitiveNames.includes(text)); }

// Un literal usado como tipo se codifica como `$lit:<tipo>=<valor>`. El
// prefijo no puede colisionar con un identificador porque el lexer solo
// admite letras, `_` y digitos.
export function literalTypePrefix(): string { return "$lit:"; }
export function literalType(text: string): boolean { return text.startsWith(literalTypePrefix()); }
export function literalKind(text: string): string {
  if (!literalType(text)) return "";
  const rest: string = text.slice(literalTypePrefix().length, text.length);
  const split: number = rest.indexOf("=", 0);
  return split < 0 ? "" : rest.slice(0, split);
}
export function literalValue(text: string): string {
  if (!literalType(text)) return "";
  const rest: string = text.slice(literalTypePrefix().length, text.length);
  const split: number = rest.indexOf("=", 0);
  return split < 0 ? "" : unescapeLiteralValue(rest.slice(split + 1, rest.length));
}
export function literalTypeText(kind: string, value: string): string { return literalTypePrefix() + kind + "=" + escapeLiteralValue(value); }

// El valor de un literal se escapa para que el texto canónico sobreviva a un
// round-trip: un `|` separaría miembros de una union y un `=` separaría el
// valor del resto del tipo.
export function escapeLiteralValue(value: string): string {
  let result: string = "";
  for (let at: number = 0; at < value.length; at = at + 1) {
    const c: string = value.charAt(at);
    if (c == "\\") result = result + "\\\\";
    else if (c == "|") result = result + "\\p";
    else if (c == "=") result = result + "\\=";
    // Los signos con los que se leen los tipos ("<", ",", "[]"…) van como una letra: nadie los confunde con un tipo.
    else if ("<>()[],&#@".includes(c, 0)) result = result + "\\" + "lgocbdmaht".charAt("<>()[],&#@".indexOf(c, 0));
    else result = result + c;
  }
  return result;
}
export function unescapeLiteralValue(value: string): string {
  let result: string = "";
  for (let at: number = 0; at < value.length; at = at + 1) {
    const c: string = value.charAt(at);
    if (c == "\\" && at + 1 < value.length) {
      const next: string = value.charAt(at + 1);
      if (next == "\\" || next == "|" || next == "=") { result = result + next; at = at + 1; continue; }
      if (next == "p") { result = result + "|"; at = at + 1; continue; }
      const coded: number = "lgocbdmaht".indexOf(next, 0); if (coded >= 0) { result = result + "<>()[],&#@".charAt(coded); at = at + 1; continue; }
    }
    result = result + c;
  }
  return result;
}
// Canonical nominal identities are decimal symbol indices, never source names.
export function canonicalSymbol(text: string): number {
  const open: number = text.indexOf("<",0); const end: number = open >= 0 ? open : text.length;
  if (end < 2 || text.charAt(0) != "#") return -1;
  let result: number = 0;
  for (let at: number = 1; at < end; at = at+1) { const digit: number = text.charCodeAt(at)-48; if (digit < 0 || digit > 9) return -1; result = result*10+digit; if (result > 2147483647) return -1; }
  return result;
}
export function containsReadonlyMemory(text: string): boolean {
  let cur: string = text;
  while (memoryMode(cur) != "") {
    if (readonlyType(cur)) return true;
    cur = memoryInner(cur);
  }
  return false;
}
export function typeCompatible(actual: string, expected: string): boolean {
  if (actual == "!error" || expected == "!error") return true;
  if (actual == expected || (numericType(actual) && numericType(expected))) return true;
  const a: string = memoryMode(actual); const e: string = memoryMode(expected);
  if (e == "readonly") return typeCompatible(memoryInner(actual),memoryInner(expected));
  if (e == "ref" || e == "constRef") {
    if (e == "ref" && containsReadonlyMemory(actual)) return false;
    return actual == memoryInner(expected) || memoryValue(actual) == memoryInner(expected);
  }
  if (a == "ref" || a == "constRef") return typeCompatible(memoryInner(actual),expected);
  // #243: un rc<T> se comparte como constRc<T> (solo lectura), nunca al revés.
  if (e == "constRc" && a == "rc") return memoryInner(actual) == memoryInner(expected);
  const unions: string[] = splitTypes(expected, "|");
  if (unions.length > 1) {
    for (const a of splitTypes(actual, "|")) { let found: boolean = false; for (const b of unions) if (typeCompatible(a, b)) found = true; if (!found) return false; } return true;
  }
  return false;
}
export function replaceType(text: string, from: string, to: string): string {
  // Only replace complete canonical identity tokens, never @1 inside @10.
  if (from == "" || text.indexOf(from, 0) < 0) return text;
  let result: string = ""; let at: number = 0;
  while (at < text.length) {
    const found: number = text.indexOf(from, at);
    if (found < 0) return result + text.slice(at, text.length);
    if (found > at) result = result + text.slice(at, found);
    const afterIdx: number = found + from.length;
    const next: number = afterIdx < text.length ? text.charCodeAt(afterIdx) : 0;
    if (!(next >= 48 && next <= 57)) {
      const beforeCode: number = found > 0 ? text.charCodeAt(found - 1) : 0;
      let replacement: string = to;
      if (next == 91) replacement = aggregateElement(to);
      else if (functionClose(to) >= 0 && (beforeCode == 124 || beforeCode == 38 || next == 124 || next == 38)) replacement = "(" + to + ")";
      result = result + replacement; at = afterIdx; continue;
    }
    result = result + from; at = afterIdx;
  } return result;
}
export function replaceTypesSimultaneous(text: string, fromTokens: string[], toTypes: string[]): string {
  if (fromTokens.length == 0 || toTypes.length == 0) return text;
  if (fromTokens.length == 1 || toTypes.length == 1) return replaceType(text, fromTokens[0], toTypes[0]);
  let hasNonAt: boolean = false;
  for (let k: number = 0; k < fromTokens.length && k < toTypes.length; k = k + 1) {
    if (fromTokens[k].length > 0 && fromTokens[k].charCodeAt(0) != 64) hasNonAt = true;
  }
  if (!hasNonAt && text.indexOf("@", 0) < 0) return text;
  if (hasNonAt && text.indexOf("@", 0) < 0 && text.indexOf("$", 0) < 0) return text;
  let result: string = ""; let at: number = 0;
  while (at < text.length) {
    let bestPos: number = text.indexOf("@", at);
    let bestEnd: number = -1;
    let bestIdx: number = -1;
    if (bestPos >= 0) {
      let end: number = bestPos + 1;
      while (end < text.length) {
        const c: number = text.charCodeAt(end);
        if (c >= 48 && c <= 57) end = end + 1; else break;
      }
      bestEnd = end;
      const token: string = text.slice(bestPos, end);
      for (let k: number = 0; k < fromTokens.length && k < toTypes.length; k = k + 1) {
        if (fromTokens[k] == token) { bestIdx = k; break; }
      }
    }
    if (hasNonAt) {
      for (let k: number = 0; k < fromTokens.length && k < toTypes.length; k = k + 1) {
        const tok: string = fromTokens[k];
        if (tok == "" || tok.charCodeAt(0) == 64) continue;
        const found: number = text.indexOf(tok, at);
        if (found >= 0 && (bestPos < 0 || found < bestPos)) {
          const afterIdx: number = found + tok.length;
          const nextCode: number = afterIdx < text.length ? text.charCodeAt(afterIdx) : 0;
          if (!(nextCode >= 48 && nextCode <= 57)) {
            bestPos = found;
            bestEnd = afterIdx;
            bestIdx = k;
          }
        }
      }
    }
    if (bestPos < 0) return result + text.slice(at, text.length);
    if (bestPos > at) result = result + text.slice(at, bestPos);
    if (bestIdx >= 0) {
      const to: string = toTypes[bestIdx];
      const beforeCode: number = bestPos > 0 ? text.charCodeAt(bestPos - 1) : 0;
      const next: number = bestEnd < text.length ? text.charCodeAt(bestEnd) : 0;
      let replacement: string = to;
      if (next == 91) replacement = aggregateElement(to);
      else if (functionClose(to) >= 0 && (beforeCode == 124 || beforeCode == 38 || next == 124 || next == 38)) replacement = "(" + to + ")";
      result = result + replacement;
      at = bestEnd;
      continue;
    }
    result = result + text.slice(bestPos, bestEnd);
    at = bestEnd;
  }
  return result;
}

const memoryModes: string[] = ["ptr","constPtr","ref","constRef","readonly","rc","constRc"];
export function memoryMode(text: string): string {
  // Se consulta por cada expresión: lo normal es descartarlo con dos caracteres.
  const size: number = text.length; if (size < 4 || text.charCodeAt(size - 1) != 62) return "";
  const first: number = text.charCodeAt(0); if (first != 112 && first != 99 && first != 114) return "";
  const open: number = text.indexOf("<",0); if (open < 2 || open > 8) return "";
  const name: string = text.slice(0,open); if (!memoryModes.includes(name)) return "";
  let depth: number = 0;
  for (let at: number = open; at < size; at = at + 1) {
    const code: number = text.charCodeAt(at);
    if (code == 60) depth = depth + 1;
    if (code == 62 && text.charCodeAt(at-1) != 61) { depth = depth - 1; if (depth == 0) return at == size - 1 ? name : ""; }
  } return "";
}
export function memoryInner(text: string): string { const mode: string = memoryMode(text); return mode == "" ? text : text.slice(mode.length+1,text.length-1); }
export function memoryValue(text: string): string { let result: string = text; while (memoryMode(result) != "") result = memoryInner(result); return result; }
export function ownedType(text: string): boolean { const m: string = memoryMode(text); return m == "ptr" || m == "constPtr"; }
export function borrowedType(text: string): boolean { const m: string = memoryMode(text); return m == "ref" || m == "constRef"; }
export function readonlyType(text: string): boolean { const m: string = memoryMode(text); return m == "readonly" || m == "constRef" || m == "constPtr" || m == "constRc"; }
// #243: rc<T> / constRc<T>: propiedad compartida con conteo de referencias (copiable).
export function sharedType(text: string): boolean { const m: string = memoryMode(text); return m == "rc" || m == "constRc"; }

export function aggregateElement(element: string): string {
  return functionClose(element) >= 0 || splitTypes(element,"|").length > 1 || splitTypes(element,"&").length > 1 ? "(" + element + ")" : element;
}
export function ungroupElement(element: string): string {
  if (element.length >= 2 && element.charCodeAt(0) == 40 && element.charCodeAt(element.length - 1) == 41) {
    let depth: number = 0;
    for (let at: number = 0; at < element.length; at = at+1) {
      const c: number = element.charCodeAt(at);
      if (c == 40) depth = depth+1;
      else if (c == 41) { depth = depth-1; if (depth == 0) return at == element.length-1 ? element.slice(1,element.length-1) : element; }
    }
  }
  return element;
}
export function semanticArray(element: string): string { return aggregateElement(element) + "[]"; }
// #233: el elemento de la cola ...T[] de una tupla [A, B, ...T[]] ("" si no la tiene).
export function tupleRest(text: string): string {
  if (!semanticTuple(text)) return "";
  const parts: string[] = splitTypes(text.slice(1, text.length - 1), ",");
  const last: string = parts.length > 0 ? parts[parts.length - 1].trim() : "";
  return last.startsWith("...") && last.endsWith("[]") ? semanticElement(last.slice(3, last.length)) : "";
}
export function semanticTuple(text: string): boolean {
  if (text.length < 2 || text.charCodeAt(0) != 91) return false;
  let depth: number = 0;
  for (let at: number = 0; at < text.length; at = at + 1) {
    const c: number = text.charCodeAt(at);
    if (c == 91) depth = depth + 1;
    else if (c == 93) { depth = depth - 1; if (depth == 0) return at == text.length - 1; }
  } return false;
}
export function semanticElement(text: string): string {
  const element: string = text.slice(0,text.length-2);
  return ungroupElement(element);
}
export function fixedArraySize(text: string): number {
  if (!text.endsWith("]") || functionClose(text) >= 0) return -1;
  const open: number = text.lastIndexOf("["); if (open <= 0) return -1;
  let size: number = 0;
  if (open + 1 == text.length - 1) return -1;
  for (let at: number = open + 1; at < text.length - 1; at = at + 1) {
    const digit: number = text.charCodeAt(at) - 48; if (digit < 0 || digit > 9) return -1;
    size = size * 10 + digit;
  } return size;
}
export function fixedArrayElement(text: string): string {
  const element: string = text.slice(0,text.lastIndexOf("["));
  return ungroupElement(element);
}
export function semanticFixedArray(element: string, size: number): string {
  return aggregateElement(element) + "[" + numberToString(size) + "]";
}

const memoryModePrefixes: string[] = ["ptr<","constPtr<","ref<","constRef<","readonly<","rc<","constRc<"];
export function containsMemory(text: string): boolean {
  if (text.length < 4 || text.indexOf("<",0) < 0) return false;
  for (let at: number = 0; at < memoryModePrefixes.length; at = at + 1) if (text.indexOf(memoryModePrefixes[at],0) >= 0) return true;
  return false;
}
export function localBinding(kind: string): boolean { return kind == "VariableDeclaration" || kind == "UsingDeclaration" || kind == "ArrayBinding" || kind == "ObjectBinding"; }
export function genericBase(text: string): string {
  if (functionClose(text) >= 0) return "";
  const open: number = text.indexOf("<",0); if (open <= 0 || !text.endsWith(">")) return "";
  let depth: number = 0;
  for (let at: number = open; at < text.length; at = at + 1) {
    const code: number = text.charCodeAt(at);
    if (code == 60) depth = depth + 1;
    if (code == 62 && text.charCodeAt(at-1) != 61) { depth = depth - 1; if (depth == 0 && at != text.length-1) return ""; }
  }
  return depth == 0 ? text.slice(0,open) : "";
}
export function genericArguments(text: string): string[] {
  const base: string = genericBase(text); if (base == "") { let empty: string[] = []; return empty; }
  return splitTypes(text.slice(base.length+1,text.length-1),",");
}

// --any y --unknown (docs/any.md). "any" y "unknown" son ellos mismos; "$obj" es `object`, "$some" un
// unknown que no es null ni undefined, y "$dict<V>" un Record cuyos valores son V: cualquier objeto.
export function looseType(text: string): boolean { return text == "any" || text == "unknown" || text == "$obj" || text == "$some"; }
// ¿Se guarda como un valor con etiqueta? Los suyos, y las colecciones que los contienen: un any[]
// puede ser en realidad un number[], y tiene que seguir siendo el mismo array.
export function dynamicType(input: string): boolean {
  const text: string = input; if (text.length < 3) return false;
  if (text.indexOf("any",0) < 0 && text.indexOf("unknown",0) < 0 && text.indexOf("$obj",0) < 0 && text.indexOf("$some",0) < 0 && text.indexOf("$dict",0) < 0) return false;
  if (looseType(text)) return true; if (functionClose(text) >= 0) return false;
  const parts: string[] = splitTypes(text,"|"); if (parts.length > 1) { for (const part of parts) if (dynamicType(part)) return true; return false; }
  if (literalType(text)) return false; const mode: string = memoryMode(text);
  if (mode == "readonly" || mode == "rc" || mode == "constRc") return dynamicType(memoryInner(text)); if (mode != "") return false;
  const plain: string = ungroupElement(text); if (plain != text) return dynamicType(plain);
  if (text.endsWith("[]")) return dynamicType(semanticElement(text));
  if (semanticTuple(text)) { for (const part of splitTypes(text.slice(1,text.length-1),",")) if (dynamicType(part.startsWith("...") ? part.slice(3,part.length) : part)) return true; return false; }
  const base: string = genericBase(text); if (base == "$dict") return true;
  if (base == "Optional") return dynamicType(genericArguments(text)[0]);
  if (base == "Map" || base == "Set") { for (const part of genericArguments(text)) if (dynamicType(part)) return true; return false; }
  return fixedArraySize(text) >= 0 && dynamicType(fixedArrayElement(text));
}
