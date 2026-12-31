import { environment, progressDetail, contentHash } from "../platform/index";
import { profileBegin, profileEnd } from "../analysis/index";
import { AttributeKind, EdgeRole, NodeKind, AstNode, AstEdge, AstAttribute, copyNode } from "../parser/index";
import { ModuleGraph, claimGraph, ownModule, ownNode, LoadedFile, GeneratedSource, CachedSource, FileRecord } from "../modules/index";
import { diagnosticAt, parseSource, SourceDiagnostic } from "../diag/index";
import { bindProject, BindingResult, bindingChild, expandDerivedTypes } from "../binder/index";
import { NativeChecker, finishCheck } from "./checker";
import { CheckResult, TypedFile } from "./model";
import { NativeComptime } from "./comptime";

export class FrontendProject {
  graph: ModuleGraph; binding: BindingResult; checked: CheckResult;
  constructor(graph: ModuleGraph, binding: BindingResult, checked: CheckResult) { this.graph = graph; this.binding = binding; this.checked = checked; }
}
// Expansion owns a value copy of the graph. Cached source arenas are immutable.
export class NativeExpansion {
  graph: ModuleGraph; binding: BindingResult; count: number;
  constructor(graph: ModuleGraph) { this.graph = graph; claimGraph(this.graph); this.binding = new BindingResult(); this.count = 0; }
  node(module: number, id: number): rc<AstNode> { return this.graph.modules[module].cached.result.ast.nodes[id]; }
  decorated(module: number, id: number, name: string): boolean {
    for (const edge of this.node(module,id).edges) if (edge.role == EdgeRole.Decorators && this.node(module,edge.node).get(AttributeKind.Name) == name) return true;
    return false;
  }
  report(module: number, id: number, code: string, message: string): void {
    const diagnostic = diagnosticAt("checker",code+": "+message,this.graph.modules[module].file,this.node(module,id)); this.graph.diagnostics.push(diagnostic); this.graph.success = false;
  }
  origin(sid: number): number { while (sid >= 0 && this.binding.symbols[sid].target >= 0) sid = this.binding.symbols[sid].target; return sid; }
  target(module: number, id: number): number {
    return id < 0 ? -1 : this.origin(this.binding.files[module].valueTargets[id]);
  }
  lookup(scope: number, name: string): number {
    while (scope >= 0) {
      for (const sid of this.binding.scopes[scope].symbols) if (this.binding.symbols[sid].name == name && this.binding.symbols[sid].values) return sid;
      scope = this.binding.scopes[scope].parent;
    } return -1;
  }
  generator(sid: number): boolean {
    if (sid < 0) return false; const s = this.binding.symbols[sid];
    if ((s.module) < 0 || s.kind != "FunctionDeclaration") return false;
    for (const declaration of s.declarations) if (this.decorated(s.module,declaration,"etsgen")) return true;
    return false;
  }
  set(n: rc<AstNode>, key: AttributeKind, value: string): void {
    for (let a: number = 0; a < n.attributes.length; a = a+1) if (n.attributes[a].name == key) { n.attributes[a].value = value; return; }
    n.attr(key,value);
  }
  markers(parsed: ref<ModuleGraph>, module: number, call: number, generatorModule: number): boolean {
    for (let id: number = 0; id < parsed.modules[0].cached.result.ast.nodes.length; id = id+1) {
      let n = parsed.modules[0].cached.result.ast.nodes[id]; if (n.kind != NodeKind.CallExpression || !["etsCapture","etsDefinition"].includes(n.get(AttributeKind.Callee))) continue;
      let args: number[] = []; for (const edge of n.edges) if (edge.role == EdgeRole.Args) args.push(edge.node);
      if (args.length == 0 || (n.get(AttributeKind.Callee) == "etsCapture" && args.length != 1)) { this.report(module,call,"ETSGEN_GENERATED_HYGIENE","Aridad incorrecta del marcador de captura"); return false; }
      const nameNode = parsed.modules[0].cached.result.ast.nodes[args[0]]; const name: string = nameNode.get(AttributeKind.Value);
      if (nameNode.kind != NodeKind.LiteralExpression || nameNode.get(AttributeKind.LiteralType) != "string") { this.report(module,call,"ETSGEN_GENERATED_HYGIENE","La captura requiere un identificador literal"); return false; }
      const definition: boolean = n.get(AttributeKind.Callee) == "etsDefinition";
      const scope: number = definition ? this.binding.files[generatorModule].scope : this.binding.files[module].nodeScopes[call];
      const sid: number = this.lookup(scope,name);
      if (sid < 0) { this.report(module,call,"ETSGEN_GENERATED_HYGIENE","Captura no declarada: "+name); return false; }
      const s = this.binding.symbols[this.origin(sid)]; const invoke: boolean = definition && args.length > 1;
      let replacement: rc<AstNode> = new AstNode(invoke ? NodeKind.CallExpression : NodeKind.IdentifierExpression,n.start,n.end);
      replacement.attr(invoke ? AttributeKind.Callee : AttributeKind.Name,name); replacement.attr(AttributeKind.GeneratedExternal,"true");
      if (definition) replacement.attr(AttributeKind.GeneratedDefinition,this.graph.modules[generatorModule].file);
      for (let a: number = 1; a < args.length; a = a+1) replacement.edge(EdgeRole.Args,args[a]);
      parsed.modules[0].cached.result.ast.nodes[id] = replacement;
    } return true;
  }
  rename(text: string, names: string[], replacements: string[]): string {
    let output: string = ""; let at: number = 0;
    while (at < text.length) {
      if (text.startsWith("$lit:", at)) {
        const begin: number = at;
        while (at < text.length) {
          const ch: string = text.charAt(at);
          if (ch == "|" || ch == "," || ch == ">" || ch == "]" || ch == ")" || ch == " ") break;
          at = at + 1;
        }
        output = output + text.slice(begin, at);
        continue;
      }
      const code: number = text.charCodeAt(at);
      if ((code >= 65 && code <= 90) || (code >= 97 && code <= 122) || code == 95 || code == 36 || code >= 128) {
        const begin: number = at; at = at+1;
        while (at < text.length) { const c: number = text.charCodeAt(at); if (!((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c == 95 || c == 36 || c >= 128)) break; at = at+1; }
        const word: string = text.slice(begin,at); let emitted: string = word;
        for (let p: number = 0; p < names.length; p = p+1) if (word == names[p]) emitted = replacements[p]; output = output+emitted;
      } else { output = output+text.charAt(at); at = at+1; }
    } return output;
  }
  hygiene(fragment: ref<ModuleGraph>, module: number, call: number, generatorModule: number, sourceId: string): boolean {
    const root: number = fragment.modules[0].cached.result.ast.root; let published: number[] = [];
    for (let id: number = 0; id < fragment.modules[0].cached.result.ast.nodes.length; id = id+1) {
      let n = copyNode(fragment.modules[0].cached.result.ast.nodes[id]); let edges: AstEdge[] = [];
      if ([NodeKind.ImportDeclaration,NodeKind.ExportNamedDeclaration,NodeKind.ExportAllDeclaration,NodeKind.ExportDefaultDeclaration,NodeKind.ModuleHeaderDeclaration,NodeKind.RawCppExpression].includes(n.kind) || n.get(AttributeKind.Exported) == "true") { this.report(module,call,"ETSGEN_GENERATED_HYGIENE","El fragmento no admite imports, exports, cabeceras ni C++ opaco"); return false; }
      for (const edge of n.edges) {
        const decorator = fragment.modules[0].cached.result.ast.nodes[edge.node];
        const decName: string = edge.role == EdgeRole.Decorators ? decorator.get(AttributeKind.Name) : "";
        if (["cpp_native","cppgen","dlexport","include","link","cpp_name","cpp_type","cpp_header","cpp_link","cpp_include"].includes(decName)) {
          this.report(module,call,"ETSGEN_GENERATED_HYGIENE","El fragmento generado no admite el decorador @" + decName);
          return false;
        }
        if (edge.role == EdgeRole.Decorators && decName == "etsPublish") {
          let direct: boolean = false; for (const item of fragment.modules[0].cached.result.ast.nodes[root].edges) if (item.node == id) direct = true;
          if (!direct || ![NodeKind.VariableDeclaration,NodeKind.FunctionDeclaration,NodeKind.ClassDeclaration,NodeKind.InterfaceDeclaration].includes(n.kind) || n.get(AttributeKind.Pattern) != "" || decorator.edges.length != 0) { this.report(module,call,"ETSGEN_GENERATED_HYGIENE","@etsPublish requiere una declaración directa simple y no recibe argumentos"); return false; }
          published.push(id);
        } else edges.push(edge);
      }
      n.edges = edges; fragment.modules[0].cached.result.ast.nodes[id] = n;
    }
    const local: BindingResult = bindProject(fragment);
    for (const diagnostic of local.diagnostics) if (diagnostic.message.includes("duplicad",0)) { this.report(module,call,"ETSGEN_GENERATED_HYGIENE",diagnostic.message); return false; }
    let emitted: string[] = [];
    for (let sid: number = 0; sid < local.symbols.length; sid = sid+1) {
      const s = local.symbols[sid]; let name: string = s.name;
      if (s.kind == "FunctionDeclaration") for (const declaration of s.declarations) if (published.includes(declaration) != published.includes(s.node)) { this.report(module,call,"ETSGEN_GENERATED_HYGIENE","Las sobrecargas deben compartir la publicación @etsPublish"); return false; }
      if (s.module >= 0 && ["VariableDeclaration","UsingDeclaration","ArrayBinding","ObjectBinding","FunctionDeclaration","ClassDeclaration","InterfaceDeclaration","TypeAliasDeclaration","EnumDeclaration","UnionDeclaration"].includes(s.kind) && !published.includes(s.node)) name = "__etsgen_"+sourceId+"_"+numberToString(sid);
      emitted.push(name);
    }
    for (let id: number = 0; id < fragment.modules[0].cached.result.ast.nodes.length; id = id+1) {
      let n = copyNode(fragment.modules[0].cached.result.ast.nodes[id]); let names: string[] = []; let replacements: string[] = [];
      const declaration: number = local.files[0].declarations[id];
      if (declaration >= 0 && emitted[declaration] != local.symbols[declaration].name) { this.set(n,AttributeKind.Name,emitted[declaration]); n.attr(AttributeKind.GeneratedOriginalName,local.symbols[declaration].name); }
      if (n.get(AttributeKind.GeneratedExternal) != "true") for (const ref of local.references) if (ref.module == 0 && ref.node == id && ref.target >= 0) {
        names.push(ref.name); replacements.push(emitted[ref.target]);
        if (ref.space == "value" && n.kind == NodeKind.CallExpression) this.set(n,AttributeKind.Callee,emitted[ref.target]);
        if (ref.space == "value" && [NodeKind.IdentifierExpression,NodeKind.GenericIdentifierExpression].includes(n.kind)) this.set(n,AttributeKind.Name,emitted[ref.target]);
      }
      for (let a: number = 0; a < n.attributes.length; a = a+1) if ([AttributeKind.Type,AttributeKind.DeclaredType,AttributeKind.ReturnType,AttributeKind.Constraint,AttributeKind.TargetType,AttributeKind.TypeArgument,AttributeKind.Payload,AttributeKind.ClassName].includes(n.attributes[a].name) || (n.kind == NodeKind.TypeParameter && n.attributes[a].name == AttributeKind.Default)) n.attributes[a].value = this.rename(n.attributes[a].value,names,replacements);
      fragment.modules[0].cached.result.ast.nodes[id] = n;
    }
    return this.markers(fragment,module,call,generatorModule);
  }
  rootSource(id: string): string {
    let root: string = id;
    while (true) { let parent: string = ""; for (const source of this.graph.generatedSources) if (source.id == root) parent = source.parentId; if (parent == "") return root; root = parent; }
  }
  expand(module: number, call: number, sid: number): boolean {
    const symbol = this.binding.symbols[sid]; let checker = new NativeChecker(this.graph,this.binding);
    for (const s of this.binding.symbols) { checker.result.symbolTypes.push(""); checker.symbolStates.push(0); }
    for (const m of this.graph.modules) checker.result.files.push(new TypedFile(m.cached.result.ast.nodes.length));
    for (const edge of this.node(symbol.module,this.graph.modules[symbol.module].cached.result.ast.root).edges) if (edge.role == EdgeRole.Statements && this.node(symbol.module,edge.node).kind == NodeKind.ClassDeclaration) checker.statement(symbol.module,edge.node,"",0);
    for (const declaration of symbol.declarations) checker.statement(symbol.module,declaration,"",0);
    checker.expression(module,call,"");
    for (let m: number = 0; m < checker.result.files.length; m = m+1) for (let id: number = 0; id < checker.result.files[m].types.length; id = id+1) if (checker.result.files[m].types[id] != "" && checker.result.files[m].types[id] != "!meta-unrolled" && this.node(m,id).kind == NodeKind.ArrowFunctionExpression) checker.statement(m,id,"",0);
    if (checker.result.diagnostics.length > 0) { for (const d of checker.result.diagnostics) this.graph.diagnostics.push(d); this.graph.success = false; return false; }
    const selected: number = checker.result.files[module].selected[call];
    if (selected < 0 || !this.decorated(symbol.module,selected,"etsgen")) { this.report(module,call,"ETSGEN_INVALID_GENERATOR","La sobrecarga elegida no declara @etsgen"); return false; }
    let evaluator = new NativeComptime(this.graph,this.binding,checker.result); evaluator.instructionLimit = 100000; evaluator.evaluate(module,call,true);
    if (evaluator.failure != "") { this.report(module,call,evaluator.failureCode,evaluator.failure); return false; }
    const value = evaluator.values[evaluator.lastValue];
    if (value.kind != "string") { this.report(module,call,"ETSGEN_INVALID_GENERATOR","El generador debe devolver string"); return false; }
    const parent: string = this.node(module,call).get(AttributeKind.GeneratedSource); let depth: number = 0; let bytes: number = value.text.length; let ancestor: string = parent;
    while (ancestor != "") { let next: string = ""; for (const source of this.graph.generatedSources) if (source.id == ancestor) { next = source.parentId; bytes = bytes+source.source.length; } ancestor = next; depth = depth+1; }
    let expansions: number = 0; bytes = value.text.length;
    if (parent != "") { const root: string = this.rootSource(parent); for (const source of this.graph.generatedSources) if (this.rootSource(source.id) == root) { expansions = expansions+1; bytes = bytes+source.source.length; } }
    if (depth >= 64 || expansions >= 1000 || bytes > 1048576) { this.report(module,call,depth >= 64 ? "ETSGEN_RECURSION_LIMIT" : bytes > 1048576 ? "ETSGEN_GENERATED_LIMIT" : "ETSGEN_EXPANSION_LIMIT","Límite de expansión excedido"); return false; }
    const sourceId: string = contentHash(this.graph.modules[module].file+":"+numberToString(call)+":"+parent);
    const parsed = parseSource(value.text,"etsgen:"+sourceId); let fragment = new ModuleGraph(parsed.file);
    fragment.modules.push(new LoadedFile(parsed.file,new CachedSource(parsed,new FileRecord(parsed.file,contentHash(value.text),"",""),false)));
    const site = this.node(module,call);
    this.graph.generatedSources.push(new GeneratedSource(sourceId,module,call,symbol.module,selected,parent,value.text,site.start,site.end));
    if (environment("ESTATIC_DUMP_ETSGEN") == "1") {
      printError("// @etsgen " + this.graph.modules[module].file + ":" + numberToString(site.start.line) + " (" + sourceId + ")\n" + value.text + "\n// end @etsgen " + sourceId);
    }
    if (!parsed.success) {
      for (const d of parsed.diagnostics) { let diagnostic = new SourceDiagnostic("checker","ETSGEN_GENERATED_PARSE: "+d.message,this.graph.modules[module].file,site.start); diagnostic.generatedId = sourceId; diagnostic.endToken = site.end; diagnostic.generatedToken = d.token; diagnostic.generatedEndToken = d.endToken; this.graph.diagnostics.push(diagnostic); }
      this.graph.success = false; return false;
    }
    if (!this.hygiene(fragment,module,call,symbol.module,sourceId)) return false;
    const statement: number = this.binding.files[module].parents[call]; const container: number = this.binding.files[module].parents[statement];
    ownModule(this.graph,module);
    const offset: number = this.graph.modules[module].cached.result.ast.nodes.length;
    for (const original of fragment.modules[0].cached.result.ast.nodes) {
      let n = copyNode(original); n.generatedId = sourceId; n.generatedStart = original.start; n.generatedEnd = original.end; n.attr(AttributeKind.GeneratedSource,sourceId); n.attr(AttributeKind.GeneratedOffset,numberToString(original.start.offset)); n.attr(AttributeKind.GeneratedEndOffset,numberToString(original.end.endOffset)); n.attr(AttributeKind.GeneratedLine,numberToString(original.start.line)); n.attr(AttributeKind.GeneratedColumn,numberToString(original.start.column));
      n.start = site.start; n.end = site.end;
      for (let e: number = 0; e < n.edges.length; e = e+1) n.edges[e].node = n.edges[e].node+offset;
      this.graph.modules[module].cached.result.ast.nodes.push(n);
    }
    let node = copyNode(this.node(module,container)); let edges: AstEdge[] = [];
    for (const edge of node.edges) {
      if (edge.node != statement) edges.push(edge);
      else for (const generated of fragment.modules[0].cached.result.ast.nodes[parsed.ast.root].edges) edges.push(new AstEdge(edge.role,generated.node+offset));
    }
    node.edges = edges; this.graph.modules[module].cached.result.ast.nodes[container] = node;
    this.count = this.count+1; return true;
  }
  order(module: number, id: number, cursor: number, depth: number): number {
    if (depth > 256) { this.report(module,id,"ETSGEN_GENERATED_LIMIT","Profundidad del AST expandido excedida"); return cursor; }
    ownNode(this.graph,module,id);
    this.graph.modules[module].cached.result.ast.nodes[id].analysisStart = cursor; cursor = cursor+1;
    for (const edge of this.node(module,id).edges) cursor = this.order(module,edge.node,cursor,depth+1);
    this.graph.modules[module].cached.result.ast.nodes[id].analysisEnd = cursor; return cursor+1;
  }
  // Enlazar el proyecto solo sirve aquí para encontrar llamadas a generadores.
  generators(): boolean {
    for (let m: number = 0; m < this.graph.modules.length; m = m+1) for (let id: number = 0; id < this.graph.modules[m].cached.result.ast.nodes.length; id = id+1) if (this.decorated(m,id,"etsgen")) return true;
    return false;
  }
  run(): ModuleGraph {
    if (!this.graph.success || !this.generators()) return this.graph;
    while (this.graph.success) {
      this.binding = bindProject(this.graph); let foundModule: number = -1; let foundCall: number = -1; let foundSymbol: number = -1;
      for (let m: number = 0; m < this.graph.modules.length && foundCall < 0; m = m+1) for (let id: number = 0; id < this.graph.modules[m].cached.result.ast.nodes.length && foundCall < 0; id = id+1) {
        if (this.binding.files[m].nodeScopes[id] < 0 || ![NodeKind.CallExpression,NodeKind.MemberCallExpression].includes(this.node(m,id).kind)) continue;
        let parent: number = this.binding.files[m].parents[id]; let inGenerator: boolean = false;
        while (parent >= 0) { if (this.decorated(m,parent,"etsgen")) inGenerator = true; parent = this.binding.files[m].parents[parent]; }
        const sid: number = this.target(m,id); if (inGenerator || !this.generator(sid)) continue;
        const statement: number = this.binding.files[m].parents[id]; const container: number = statement >= 0 ? this.binding.files[m].parents[statement] : -1;
        if (statement < 0 || this.node(m,statement).kind != NodeKind.ExpressionStatement || container < 0 || ![NodeKind.Program,NodeKind.BlockStatement,NodeKind.CaseClause,NodeKind.DefaultClause].includes(this.node(m,container).kind)) { this.report(m,id,"ETSGEN_INVALID_CONTEXT","La expansión requiere una sentencia en una lista de statements"); return this.graph; }
        foundModule = m; foundCall = id; foundSymbol = sid;
      }
      if (foundCall < 0) break;
      if (!this.expand(foundModule,foundCall,foundSymbol)) break;
    }
    if (this.graph.generatedSources.length > 0) for (let m: number = 0; m < this.graph.modules.length; m = m+1) this.order(m,this.graph.modules[m].cached.result.ast.root,0,0);
    return this.graph;
  }
}

function hasAnyDerive(graph: constRef<ModuleGraph>): boolean {
  for (let m: number = 0; m < graph.modules.length; m = m+1) {
    const nodes = graph.modules[m].cached.result.ast.nodes;
    for (let id: number = 0; id < nodes.length; id = id+1) {
      if (nodes[id].kind == NodeKind.Decorator && nodes[id].get(AttributeKind.Name) == "derive") return true;
    }
  }
  return false;
}

function stripOptionalType(fieldType: string): string {
  const parts: string[] = fieldType.split("|");
  let kept: string[] = [];
  for (const part of parts) {
    const t: string = part.trim();
    if (t != "" && t != "undefined") kept.push(t);
  }
  return kept.join(" | ");
}

function isOptionalFieldType(fieldType: string, optionalAttr: boolean): boolean {
  if (optionalAttr) return true;
  const parts: string[] = fieldType.split("|");
  for (const part of parts) if (part.trim() == "undefined") return true;
  return false;
}

function deriveJsonValExpr(varExpr: string, baseType: string, jsonClasses: constRef<string[]>): string {
  const plain: string = baseType.trim();
  if (plain == "string") {
    return "\"\\\"\" + " + varExpr + ".split(\"\\\\\").join(\"\\\\\\\\\").split(\"\\\"\").join(\"\\\\\\\"\") + \"\\\"\"";
  }
  if (plain == "number" || plain == "boolean" || plain == "i32" || plain == "i64" || plain == "u32" || plain == "u64" || plain == "f32" || plain == "f64") {
    return "String(" + varExpr + ")";
  }
  const lt: number = plain.indexOf("<");
  const head: string = lt >= 0 ? plain.slice(0,lt).trim() : plain;
  if (jsonClasses.includes(head)) {
    return varExpr + ".toJson()";
  }
  return "\"\\\"\" + String(" + varExpr + ").split(\"\\\\\").join(\"\\\\\\\\\").split(\"\\\"\").join(\"\\\\\\\"\") + \"\\\"\"";
}

function reorderDerivedModule(graph: ref<ModuleGraph>, module: number, id: number, cursor: number, depth: number): number {
  if (depth > 256) return cursor;
  ownNode(graph,module,id);
  graph.modules[module].cached.result.ast.nodes[id].analysisStart = cursor; cursor = cursor+1;
  const edges = graph.modules[module].cached.result.ast.nodes[id].edges;
  for (const edge of edges) cursor = reorderDerivedModule(graph,module,edge.node,cursor,depth+1);
  graph.modules[module].cached.result.ast.nodes[id].analysisEnd = cursor; return cursor+1;
}

// Expande @derive(Debug, Eq, Clone, Json, Hash) en clases generando métodos Estatic antes del binder/checker.
function expandClassDerives(input: ModuleGraph): ModuleGraph {
  if (!input.success || !hasAnyDerive(input)) return input;
  let graph: ModuleGraph = input;
  claimGraph(graph);
  const dump: boolean = environment("ESTATIC_DUMP_ETSGEN") == "1";
  for (let m: number = 0; m < graph.modules.length; m = m+1) {
    let moduleModified: boolean = false;
    const initialCount: number = graph.modules[m].cached.result.ast.nodes.length;
    // Pre-escaneo de clases del módulo que disponen de toJson() / equals() (por @derive o método explícito).
    let jsonClasses: string[] = [];
    let eqClasses: string[] = [];
    for (let cid: number = 0; cid < initialCount; cid = cid+1) {
      const cn: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[cid];
      if (cn.kind != NodeKind.ClassDeclaration) continue;
      const cname: string = cn.get(AttributeKind.Name);
      if (cname == "") continue;
      let hasJson: boolean = false;
      let hasEq: boolean = false;
      for (const edge of cn.edges) {
        if (edge.role == EdgeRole.Decorators) {
          const dec: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[edge.node];
          if (dec.get(AttributeKind.Name) != "derive") continue;
          for (const ae of dec.edges) {
            if (ae.role != EdgeRole.Args) continue;
            const argNode: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[ae.node];
            const tn: string = argNode.kind == NodeKind.IdentifierExpression ? argNode.get(AttributeKind.Name) : (argNode.kind == NodeKind.LiteralExpression ? argNode.get(AttributeKind.Value) : "");
            if (tn == "Json") hasJson = true;
            if (tn == "Eq") hasEq = true;
          }
        } else if (edge.role == EdgeRole.Methods) {
          const mn: string = graph.modules[m].cached.result.ast.nodes[edge.node].get(AttributeKind.Name);
          if (mn == "toJson") hasJson = true;
          if (mn == "equals") hasEq = true;
        }
      }
      if (hasJson && !jsonClasses.includes(cname)) jsonClasses.push(cname);
      if (hasEq && !eqClasses.includes(cname)) eqClasses.push(cname);
    }

    for (let clsId: number = 0; clsId < initialCount; clsId = clsId+1) {
      const clsNode: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[clsId];
      if (clsNode.kind != NodeKind.ClassDeclaration) continue;
      let traits: string[] = [];
      let normalizeIds: number[] = [];
      let normalizeVals: string[] = [];
      for (const edge of clsNode.edges) {
        if (edge.role != EdgeRole.Decorators) continue;
        const dec: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[edge.node];
        if (dec.get(AttributeKind.Name) != "derive") continue;
        for (const ae of dec.edges) {
          if (ae.role != EdgeRole.Args) continue;
          const argNode: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[ae.node];
          let traitName: string = "";
          if (argNode.kind == NodeKind.IdentifierExpression) {
            traitName = argNode.get(AttributeKind.Name);
            normalizeIds.push(ae.node);
            normalizeVals.push(traitName);
          } else if (argNode.kind == NodeKind.LiteralExpression && argNode.get(AttributeKind.LiteralType) == "string") {
            traitName = argNode.get(AttributeKind.Value);
          } else {
            const diag = diagnosticAt("checker","DERIVE_INVALID: @derive requiere nombres de traits (Debug, Eq, Clone, Json)",graph.modules[m].file,argNode);
            graph.diagnostics.push(diag); graph.success = false; continue;
          }
          if (traitName != "Debug" && traitName != "Eq" && traitName != "Clone" && traitName != "Json" && traitName != "Hash") {
            const diag = diagnosticAt("checker","DERIVE_UNKNOWN: @derive no reconoce '" + traitName + "' (soportados: Debug, Eq, Clone, Json, Hash)",graph.modules[m].file,argNode);
            graph.diagnostics.push(diag); graph.success = false; continue;
          }
          if (!traits.includes(traitName)) traits.push(traitName);
        }
      }
      // Normalizar IdentifierExpression -> LiteralExpression("string") en @derive(...) para que el binder no busque variables.
      if (normalizeIds.length > 0) {
        ownModule(graph,m);
        for (let k: number = 0; k < normalizeIds.length; k = k+1) {
          const aid: number = normalizeIds[k];
          const orig: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[aid];
          let lit: rc<AstNode> = new AstNode(NodeKind.LiteralExpression,orig.start,orig.end);
          lit.attr(AttributeKind.LiteralType,"string");
          lit.attr(AttributeKind.Value,normalizeVals[k]);
          graph.modules[m].cached.result.ast.nodes[aid] = lit;
        }
        moduleModified = true;
      }
      if (traits.length == 0 || !graph.success) continue;

      const clsName: string = clsNode.get(AttributeKind.Name);
      let tparams: string[] = [];
      let fieldNames: string[] = [];
      let fieldTypes: string[] = [];
      let fieldOptionals: boolean[] = [];
      let existingMethods: string[] = [];
      let ctorParams: number = -1;

      // Recolectar campos heredados si extiende una clase del mismo módulo (base -> derivada).
      let baseChain: number[] = [];
      let curExt: string = clsNode.get(AttributeKind.Extends);
      let extGuard: number = 0;
      while (curExt != "" && extGuard < 16) {
        extGuard = extGuard + 1;
        const lt: number = curExt.indexOf("<");
        const baseName: string = lt >= 0 ? curExt.slice(0,lt).trim() : curExt.trim();
        let foundBase: number = -1;
        for (let bid: number = 0; bid < initialCount; bid = bid+1) {
          const bn: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[bid];
          if (bn.kind == NodeKind.ClassDeclaration && bn.get(AttributeKind.Name) == baseName) { foundBase = bid; break; }
        }
        if (foundBase < 0 || baseChain.includes(foundBase)) break;
        baseChain.push(foundBase);
        curExt = graph.modules[m].cached.result.ast.nodes[foundBase].get(AttributeKind.Extends);
      }
      for (let bi: number = baseChain.length - 1; bi >= 0; bi = bi - 1) {
        const bNode: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[baseChain[bi]];
        for (const edge of bNode.edges) {
          const child: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[edge.node];
          if (edge.role == EdgeRole.Fields) {
            if (child.get(AttributeKind.IsStatic) == "true" || child.get(AttributeKind.Access) == "private") continue;
            const fn: string = child.get(AttributeKind.Name);
            if (fn == "" || fn.startsWith("__priv_") || fieldNames.includes(fn)) continue;
            const ft: string = child.get(AttributeKind.Type);
            fieldNames.push(fn); fieldTypes.push(ft);
            fieldOptionals.push(isOptionalFieldType(ft, child.get(AttributeKind.Optional) == "true"));
          } else if (edge.role == EdgeRole.Methods && child.get(AttributeKind.Name) == "constructor") {
            for (const pe of child.edges) {
              if (pe.role != EdgeRole.Params) continue;
              const pNode: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[pe.node];
              if (pNode.get(AttributeKind.ParameterProperty) == "true" && pNode.get(AttributeKind.Access) != "private") {
                const pn: string = pNode.get(AttributeKind.Name);
                if (pn != "" && !fieldNames.includes(pn)) {
                  const pt: string = pNode.get(AttributeKind.Type);
                  fieldNames.push(pn); fieldTypes.push(pt);
                  fieldOptionals.push(isOptionalFieldType(pt, pNode.get(AttributeKind.Optional) == "true"));
                }
              }
            }
          }
        }
      }

      for (const edge of clsNode.edges) {
        const child: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[edge.node];
        if (edge.role == EdgeRole.TypeParameters) {
          const tp: string = child.get(AttributeKind.Name);
          if (tp != "") tparams.push(tp);
        } else if (edge.role == EdgeRole.Fields) {
          if (child.get(AttributeKind.IsStatic) == "true") continue;
          const fn: string = child.get(AttributeKind.Name);
          if (fn == "" || fn.startsWith("__priv_") || fieldNames.includes(fn)) continue;
          const ft: string = child.get(AttributeKind.Type);
          fieldNames.push(fn);
          fieldTypes.push(ft);
          fieldOptionals.push(isOptionalFieldType(ft, child.get(AttributeKind.Optional) == "true"));
        } else if (edge.role == EdgeRole.Methods) {
          const mn: string = child.get(AttributeKind.Name);
          if (mn == "constructor") {
            let pc: number = 0;
            for (const pe of child.edges) {
              if (pe.role != EdgeRole.Params) continue;
              pc = pc + 1;
              const pNode: rc<AstNode> = graph.modules[m].cached.result.ast.nodes[pe.node];
              if (pNode.get(AttributeKind.ParameterProperty) == "true") {
                const pn: string = pNode.get(AttributeKind.Name);
                if (pn != "" && !fieldNames.includes(pn)) {
                  const pt: string = pNode.get(AttributeKind.Type);
                  fieldNames.push(pn);
                  fieldTypes.push(pt);
                  fieldOptionals.push(isOptionalFieldType(pt, pNode.get(AttributeKind.Optional) == "true"));
                }
              }
            }
            ctorParams = pc;
          } else if (mn != "") {
            existingMethods.push(mn);
          }
        }
      }

      const clsType: string = tparams.length > 0 ? clsName + "<" + tparams.join(", ") + ">" : clsName;
      let methodsCode: string[] = [];

      if (traits.includes("Debug") && !existingMethods.includes("toString")) {
        if (fieldNames.length == 0) {
          methodsCode.push("  toString(): string { return \"" + clsName + " {}\"; }");
        } else {
          let parts: string[] = [];
          for (let i: number = 0; i < fieldNames.length; i = i+1) {
            const sep: string = i == 0 ? clsName + " { " : ", ";
            parts.push("\"" + sep + fieldNames[i] + ": \" + String(this." + fieldNames[i] + ")");
          }
          methodsCode.push("  toString(): string { return " + parts.join(" + ") + " + \" }\"; }");
        }
      }

      if (traits.includes("Eq") && !existingMethods.includes("equals")) {
        if (fieldNames.length == 0) {
          methodsCode.push("  equals(other: " + clsType + "): boolean { return true; }");
        } else {
          let eqStmts: string[] = [];
          for (let i: number = 0; i < fieldNames.length; i = i+1) {
            const fn: string = fieldNames[i];
            const base: string = stripOptionalType(fieldTypes[i]);
            const lt: number = base.indexOf("<");
            const head: string = lt >= 0 ? base.slice(0,lt).trim() : base;
            if (eqClasses.includes(head)) {
              if (fieldOptionals[i]) {
                eqStmts.push("if (this." + fn + " === undefined) { if (other." + fn + " !== undefined) return false; } else if (other." + fn + " === undefined || !this." + fn + ".equals(other." + fn + ")) return false;");
              } else {
                eqStmts.push("if (!this." + fn + ".equals(other." + fn + ")) return false;");
              }
            } else {
              eqStmts.push("if (this." + fn + " != other." + fn + ") return false;");
            }
          }
          eqStmts.push("return true;");
          methodsCode.push("  equals(other: " + clsType + "): boolean { " + eqStmts.join(" ") + " }");
        }
      }

      if (traits.includes("Clone") && !existingMethods.includes("clone")) {
        if (ctorParams == fieldNames.length && ctorParams > 0) {
          let argsList: string[] = [];
          for (const fn of fieldNames) argsList.push("this." + fn);
          methodsCode.push("  clone(): " + clsType + " { return new " + clsType + "(" + argsList.join(", ") + "); }");
        } else if (ctorParams <= 0) {
          let lines: string[] = ["let __c: " + clsType + " = new " + clsType + "();"];
          for (const fn of fieldNames) lines.push("__c." + fn + " = this." + fn + ";");
          lines.push("return __c;");
          methodsCode.push("  clone(): " + clsType + " { " + lines.join(" ") + " }");
        } else {
          const diag = diagnosticAt("checker","DERIVE_CLONE_CTOR: @derive(Clone) en '" + clsName + "' requiere constructor sin parámetros o con tantos parámetros como campos (" + numberToString(fieldNames.length) + ")",graph.modules[m].file,clsNode);
          graph.diagnostics.push(diag); graph.success = false; continue;
        }
      }

      if (traits.includes("Json") && !existingMethods.includes("toJson")) {
        if (fieldNames.length == 0) {
          methodsCode.push("  toJson(): string { return \"{}\"; }");
        } else {
          let jStmts: string[] = ["let __j: string = \"{\";"];
          for (let i: number = 0; i < fieldNames.length; i = i+1) {
            const fn: string = fieldNames[i];
            const keyPrefix: string = (i == 0 ? "" : ",") + "\\\"" + fn + "\\\":";
            const base: string = stripOptionalType(fieldTypes[i]);
            if (fieldOptionals[i]) {
              jStmts.push("if (this." + fn + " === undefined) { __j = __j + \"" + keyPrefix + "null\"; } else { __j = __j + \"" + keyPrefix + "\" + " + deriveJsonValExpr("this." + fn, base, jsonClasses) + "; }");
            } else {
              jStmts.push("__j = __j + \"" + keyPrefix + "\" + " + deriveJsonValExpr("this." + fn, base, jsonClasses) + ";");
            }
          }
          jStmts.push("return __j + \"}\";");
          methodsCode.push("  toJson(): string { " + jStmts.join(" ") + " }");
        }
      }

      if (traits.includes("Hash") && !existingMethods.includes("hash")) {
        let hLines: string[] = ["let __h: number = 2166136261;"];
        for (let i: number = 0; i < fieldNames.length; i = i+1) {
          const fn: string = fieldNames[i];
          const ft: string = fieldTypes[i].trim();
          if (ft == "string") {
            hLines.push("for (let __i: number = 0; __i < this." + fn + ".length; __i = __i + 1) { __h = ((__h ^ this." + fn + ".charCodeAt(__i)) * 16777619) >>> 0; }");
          } else if (ft == "boolean") {
            hLines.push("__h = ((__h ^ (this." + fn + " ? 1 : 0)) * 16777619) >>> 0;");
          } else if (["number","i32","i64","u32","u64","f32","f64"].includes(ft)) {
            hLines.push("__h = ((__h ^ (this." + fn + " | 0)) * 16777619) >>> 0;");
          } else {
            hLines.push("const __s" + numberToString(i) + ": string = String(this." + fn + "); for (let __i: number = 0; __i < __s" + numberToString(i) + ".length; __i = __i + 1) { __h = ((__h ^ __s" + numberToString(i) + ".charCodeAt(__i)) * 16777619) >>> 0; }");
          }
        }
        hLines.push("return __h;");
        methodsCode.push("  hash(): number { " + hLines.join(" ") + " }");
      }

      if (methodsCode.length == 0) continue;
      const bodyText: string = methodsCode.join("\n");
      const wrapperText: string = "class " + clsType + " {\n" + bodyText + "\n}\n";
      const sourceId: string = contentHash(graph.modules[m].file + ":derive:" + clsName + ":" + numberToString(clsId));
      if (dump) {
        printError("// @derive " + clsName + " (" + graph.modules[m].file + ":" + numberToString(clsNode.start.line) + ")\n" + bodyText + "\n// end @derive " + clsName);
      }
      const parsed = parseSource(wrapperText,"derive:" + clsName);
      if (!parsed.success) {
        for (const d of parsed.diagnostics) {
          const diag = diagnosticAt("checker","DERIVE_PARSE: " + d.message,graph.modules[m].file,clsNode);
          graph.diagnostics.push(diag);
        }
        graph.success = false; continue;
      }
      graph.generatedSources.push(new GeneratedSource(sourceId,m,clsId,m,clsId,"",wrapperText,clsNode.start,clsNode.end));
      ownModule(graph,m);
      const offset: number = graph.modules[m].cached.result.ast.nodes.length;
      for (const original of parsed.ast.nodes) {
        let n = copyNode(original);
        n.generatedId = sourceId; n.generatedStart = original.start; n.generatedEnd = original.end;
        n.attr(AttributeKind.GeneratedSource,sourceId);
        n.attr(AttributeKind.GeneratedOffset,numberToString(original.start.offset));
        n.attr(AttributeKind.GeneratedEndOffset,numberToString(original.end.endOffset));
        n.attr(AttributeKind.GeneratedLine,numberToString(original.start.line));
        n.attr(AttributeKind.GeneratedColumn,numberToString(original.start.column));
        n.start = clsNode.start; n.end = clsNode.end;
        for (let e: number = 0; e < n.edges.length; e = e+1) n.edges[e].node = n.edges[e].node + offset;
        graph.modules[m].cached.result.ast.nodes.push(n);
      }
      const rootNode: rc<AstNode> = parsed.ast.nodes[parsed.ast.root];
      const synthClsId: number = bindingChild(rootNode, EdgeRole.Statements);
      if (synthClsId >= 0) {
        const synthCls: rc<AstNode> = parsed.ast.nodes[synthClsId];
        let updatedCls = copyNode(graph.modules[m].cached.result.ast.nodes[clsId]);
        for (const me of synthCls.edges) {
          if (me.role == EdgeRole.Methods) updatedCls.edges.push(new AstEdge(EdgeRole.Methods, me.node + offset));
        }
        graph.modules[m].cached.result.ast.nodes[clsId] = updatedCls;
        moduleModified = true;
      }
    }
    if (moduleModified) { const rootId: number = graph.modules[m].cached.result.ast.root; reorderDerivedModule(graph,m,rootId,0,0); }
  }
  return graph;
}

export function analyzeProject(graph: ModuleGraph, trace: boolean = false): FrontendProject {
  if (trace) progressDetail("frontend: expansion and binding");
  const expansionProfile = profileBegin(); let expansion = new NativeExpansion(graph); const generated: ModuleGraph = expandClassDerives(expansion.run()); profileEnd("expansion",expansionProfile);
  // Partial/Pick/Omit/Required y { a, ...resto }: sus campos, antes de enlazar.
  const derivedProfile = profileBegin(); const expanded: ModuleGraph = expandDerivedTypes(generated); profileEnd("derived-types",derivedProfile);
  const bindingProfile = profileBegin(); const binding: BindingResult = bindProject(expanded); profileEnd("binding",bindingProfile);
  let checker: NativeChecker = new NativeChecker(expanded,binding); const checked: CheckResult = finishCheck(checker,expanded,binding,trace);
  // Si el checker ha añadido nodos, el resto del compilador trabaja con su árbol.
  return checker.patched ? new FrontendProject(checker.graph,checker.binding,checked) : new FrontendProject(expanded,binding,checked);
}
