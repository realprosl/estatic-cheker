import { SourceDiagnostic } from "../diag/index";
import { BindingResult } from "../binder/index";

// Metadatos resueltos en tiempo de compilación para estatic:meta (#449).
export class MetaParamEntry {
  name: string; typeName: string; index: number; hasDefault: boolean; isRest: boolean;
  constructor(name: string, typeName: string, index: number, hasDefault: boolean, isRest: boolean) {
    this.name = name; this.typeName = typeName; this.index = index; this.hasDefault = hasDefault; this.isRest = isRest;
  }
}

export class MetaFieldEntry {
  name: string; typeName: string; optional: boolean; isReadonly: boolean; visibility: string; hasDefault: boolean;
  constructor(name: string, typeName: string, optional: boolean, isReadonly: boolean, visibility: string, hasDefault: boolean) {
    this.name = name; this.typeName = typeName; this.optional = optional; this.isReadonly = isReadonly; this.visibility = visibility; this.hasDefault = hasDefault;
  }
}

export class MetaMethodEntry {
  name: string; returnType: string; paramCount: number; isAsync: boolean; isStatic: boolean; visibility: string;
  constructor(name: string, returnType: string, paramCount: number, isAsync: boolean, isStatic: boolean, visibility: string) {
    this.name = name; this.returnType = returnType; this.paramCount = paramCount; this.isAsync = isAsync; this.isStatic = isStatic; this.visibility = visibility;
  }
}

export class MetaNode {
  kind: string; text: string; numberValue: number; boolValue: boolean; items: string[]; byteValues: number[];
  // Para funcInfo / fieldNames / fieldsOf / methodsOf / typeName<T> / isSameType / argText / forEachField:
  targetModule: number; targetNode: number; typeExpr: string; typeExprB: string; returnType: string; isAsync: boolean; moduleName: string; line: number;
  params: MetaParamEntry[];
  fieldInfos: MetaFieldEntry[];
  methodInfos: MetaMethodEntry[];
  paramIndex: number;
  objSym: number; objArg: number; stepNodes: number[];
  constructor(kind: string) {
    this.kind = kind; this.text = ""; this.numberValue = 0; this.boolValue = false; this.items = []; this.byteValues = [];
    this.targetModule = -1; this.targetNode = -1; this.typeExpr = ""; this.typeExprB = ""; this.returnType = ""; this.isAsync = false; this.moduleName = ""; this.line = 0;
    this.params = []; this.fieldInfos = []; this.methodInfos = []; this.paramIndex = -1; this.objSym = -1; this.objArg = -1; this.stepNodes = [];
  }
}

export class TypedFile {
  // Llamadas desde código sin excepciones a funciones que pueden lanzar: el tipo que devuelve
  // la función. El de la llamada es su Result<T, Error> (#533).
  settled: Map<number,string>;
  // Intrínsecos de estatic:meta (#449): índice disperso (vacío si no se usa).
  metaIndex: Map<number,number>;
  metaNodes: MetaNode[];
  // Argumentos de tipo resueltos para llamadas genéricas (p. ej. describe<User>(), keysOf<T>()).
  typeArgs: Map<number,string[]>;
  matchCoverage: string[]; receivers: string[]; types: string[]; members: number[]; selected: number[]; selectedModules: number[]; signatures: string[]; states: number[];
  constructionFields: number[][]; constantCodes: string[]; constantStates: string[]; constantValues: string[]; taskSources: number[][]; exactIntegers: string[]; conversions: string[]; caseValues: string[]; argumentParameters: number[]; argumentElements: number[];
  constructor(count: number) {
    this.settled = new Map<number,string>(); this.metaIndex = new Map<number,number>(); this.metaNodes = []; this.typeArgs = new Map<number,string[]>();
    this.matchCoverage = []; this.receivers = []; this.types = []; this.members = []; this.selected = []; this.selectedModules = []; this.signatures = []; this.states = [];
    this.constructionFields = []; this.constantCodes = []; this.constantStates = []; this.constantValues = []; this.taskSources = []; this.exactIntegers = []; this.conversions = []; this.caseValues = []; this.argumentParameters = []; this.argumentElements = [];
    for (let i: number = 0; i < count; i = i + 1) this.grow();
  }
  // Sitio para un nodo más.
  grow(): void {
    { this.constructionFields.push([]); this.constantCodes.push(""); this.constantStates.push(""); this.constantValues.push(""); this.taskSources.push([]); this.matchCoverage.push(""); this.receivers.push(""); this.types.push(""); this.members.push(-1); this.selected.push(-1); this.selectedModules.push(-1); this.signatures.push(""); this.states.push(0); this.exactIntegers.push(""); this.conversions.push(""); this.caseValues.push(""); this.argumentParameters.push(-1); this.argumentElements.push(-1); }
  }
}
export function setMetaNode(file: ref<TypedFile>, id: number, node: MetaNode): void {
  const existing: Optional<number> = file.metaIndex.get(id);
  if (existing.isPresent()) { file.metaNodes[existing.value()] = node; return; }
  file.metaIndex.set(id, file.metaNodes.length);
  file.metaNodes.push(node);
}
export function getMetaNodeIndex(file: constRef<TypedFile>, id: number): number {
  if (file.metaNodes.length == 0) return -1;
  const found: Optional<number> = file.metaIndex.get(id);
  return found.isPresent() ? found.value() : -1;
}
export function argumentParameter(file: constRef<TypedFile>, node: number, position: number): number {
  return file.argumentParameters[node] >= 0 ? file.argumentParameters[node] : position;
}
export class NativeCapture {
  module: number; closure: number; symbol: number; mode: string;
  constructor(module: number, closure: number, symbol: number) { this.module = module; this.closure = closure; this.symbol = symbol; this.mode = "value"; }
}
export class BorrowLease {
  module: number; symbol: number; root: number; owner: number; begin: number; end: number; mode: string;
  constructor(module: number, symbol: number, root: number, owner: number, begin: number, mode: string) {
    this.module = module; this.symbol = symbol; this.root = root; this.owner = owner; this.begin = begin; this.end = begin; this.mode = mode;
  }
}
const effectScan: number = 12;
// Marca el bit y dice si estaba libre.
function effectBit(bits: ref<number[]>, index: number): boolean {
  const word: number = Math.floor(index / 31); const mask: number = 1 << (index - word * 31);
  while (bits.length <= word) bits.push(0);
  if ((bits[word] & mask) != 0) return false;
  bits[word] = bits[word] | mask; return true;
}
export class EffectPoint {
  targets: number[]; origins: number[]; tasks: number[];
  // Pertenencia a `targets` y `origins` por bits; solo se usan a partir de unos
  // pocos elementos (antes basta recorrerlos). Un Map por vértice costaba casi
  // la mitad del grafo de efectos (#344).
  targetBits: number[]; originBits: number[]; originKeys: number[];
  constructor() { this.targets = []; this.origins = []; this.tasks = []; this.targetBits = []; this.originBits = []; this.originKeys = []; }
  // Añaden el valor y dicen si era nuevo. `index` identifica al valor en los bits.
  addTarget(value: number): boolean {
    if (this.targets.length < effectScan) { if (this.targets.includes(value)) return false; }
    else {
      if (this.targetBits.length == 0) { const targets: number[] = this.targets; for (const target of targets) effectBit(this.targetBits,target); }
      if (!effectBit(this.targetBits,value)) return false;
    }
    this.targets.push(value); return true;
  }
  addOrigin(value: number, index: number): boolean {
    if (this.origins.length < effectScan) { if (this.origins.includes(value)) return false; this.originKeys.push(index); }
    else {
      if (this.originBits.length == 0) { const keys: number[] = this.originKeys; for (const key of keys) effectBit(this.originBits,key); this.originKeys = []; }
      if (!effectBit(this.originBits,index)) return false;
    }
    this.origins.push(value); return true;
  }
}
export class EffectBorrow {
  call: number; callback: number; root: number; mode: string;
  constructor(call: number, callback: number, root: number, mode: string) { this.call = call; this.callback = callback; this.root = root; this.mode = mode; }
}
export class EffectSummary {
  phase: string; creation: number; module: number; node: number; parameters: number[]; reads: number[]; writes: number[]; moves: number[];
  invokes: number[]; retains: number[]; returned: number[]; callees: number[]; borrows: EffectBorrow[]; unknown: boolean; recursive: boolean; external: boolean;
  constructor(module: number, node: number) {
    this.phase = "body"; this.creation = -1; this.module = module; this.node = node; this.parameters = []; this.reads = []; this.writes = []; this.moves = [];
    this.invokes = []; this.retains = []; this.returned = []; this.callees = []; this.borrows = []; this.unknown = false; this.recursive = false; this.external = false;
  }
}
export class NativeDecorator {
  module: number; node: number; target: number; name: string; arguments: string[];
  constructor(module: number, node: number, target: number, name: string) { this.module = module; this.node = node; this.target = target; this.name = name; this.arguments = []; }
}
export class NativeTypeQuery {
  module: number; node: number; text: string; typeName: string; symbols: number[];
  constructor(module: number, node: number, text: string, typeName: string, symbols: number[]) { this.module = module; this.node = node; this.text = text; this.typeName = typeName; this.symbols = symbols; }
}
// Una entrada de la interfaz pública de un módulo (#177, `etsc --emit-interface`):
// el nombre exportado, si es tipo o valor, su tipo y el hash de su contrato
// (firma, atributos y efectos inferidos; el cuerpo solo si es genérico/comptime).
export class NativeInterfaceEntry {
  name: string; kind: string; declaration: string; valueType: string; contractHash: string; requiresBody: boolean;
  constructor(name: string, kind: string, declaration: string, valueType: string, contractHash: string, requiresBody: boolean) { this.name = name; this.kind = kind; this.declaration = declaration; this.valueType = valueType; this.contractHash = contractHash; this.requiresBody = requiresBody; }
}
export class NativeModuleRecord {
  file: string; id: string; sourceHash: string; interfaceHash: string; implementationHash: string; semanticKey: string;
  dependencies: string[]; bodyDependencies: string[]; requiresBody: boolean; exports: NativeInterfaceEntry[];
  constructor(file: string, id: string, sourceHash: string) { this.file = file; this.id = id; this.sourceHash = sourceHash; this.interfaceHash = ""; this.implementationHash = ""; this.semanticKey = ""; this.dependencies = []; this.bodyDependencies = []; this.requiresBody = false; this.exports = []; }
}
// Receiver capability is intrinsic to the method, not the first caller's
// mutability. Use the transitive body summary rather than treating every
// this.otherMethod() as a write. Unknown/symbolic effects stay conservative.
export function readonlyMethodReceiver(binding: constRef<BindingResult>, checked: constRef<CheckResult>, module: number, node: number): boolean {
  // Borrow the containing record: stage zero cannot index constRef<T[]>.
  // Reference captures currently carry mutable receiver handles in the IR.
  // Do not silently reinterpret such a closure as a readonly capture.
  for (let at: number = 0; at < checked.captures.length; at = at+1) {
    const symbol = binding.symbols[checked.captures[at].symbol];
    if (symbol.kind == "receiver" && symbol.module == module && symbol.scope >= 0 && binding.scopes[symbol.scope].node == node) return false;
  }
  for (let at: number = 0; at < checked.effects.length; at = at+1) {
    if (checked.effects[at].module != module || checked.effects[at].node != node || checked.effects[at].phase != "body") continue;
    const summary = checked.effects[at];
    // Unknown, external or callback-driven effects keep the receiver mutable.
    if (summary.unknown || summary.external || summary.invokes.length > 0) return false;
    // Retained values and mutable borrows can outlive the caller's view.
    if (summary.retains.length > 0) return false;
    for (const borrow of summary.borrows) if (borrow.mode == "ref") return false;
    for (const sid of summary.writes.concat(summary.moves)) {
      if (sid < 0 || sid >= binding.symbols.length) return false;
      const symbol = binding.symbols[sid];
      if (symbol.kind == "receiver" && symbol.module == module && symbol.scope >= 0 && binding.scopes[symbol.scope].node == node) return false;
    }
    return true;
  }
  return false;
}

export class CheckResult {
  // Las constantes escritas `: any` que se quedan con el tipo de su valor (docs/any.md).
  spared: number[];
  // Archivos incrustados con embedText() y variables leídas con buildEnv() (para invalidación incremental).
  embeddedFiles: string[];
  envDeps: string[];
  moduleRecords: NativeModuleRecord[]; symbolIds: string[]; queries: NativeTypeQuery[]; decorators: NativeDecorator[]; files: rc<TypedFile>[]; keyed: boolean; symbolTypes: string[]; captures: NativeCapture[]; borrows: BorrowLease[]; effects: EffectSummary[]; diagnostics: SourceDiagnostic[]; success: boolean;
  constructor() { this.spared = []; this.embeddedFiles = []; this.envDeps = []; this.moduleRecords = []; this.symbolIds = []; this.queries = []; this.decorators = []; this.files = []; this.keyed = false; this.symbolTypes = []; this.captures = []; this.borrows = []; this.effects = []; this.diagnostics = []; this.success = false; }
}
