// #200: operadores definidos en clases ("+"(o: T): T). El checker convierte el
// nodo del operador en la llamada object."op"(args) y la tipa como tal; así los
// efectos, los préstamos y el IR ven una llamada a método normal. El checker
// trabaja sobre su copia del grafo: el IR repite la conversión en el suyo a partir
// de lo que resolvió el checker (members[id]).
import { AttributeKind, EdgeRole, NodeKind, AstAttribute, AstEdge } from "../parser/index";
import { ModuleGraph, ownNode } from "../modules/index";

// return p() en una función async: el valor (role) pasa a ser `await` de sí mismo, con el nodo que dejó
// el parser. El checker lo hace al ver que es una promesa; el IR, donde ese nodo tiene tipo.
export function awaitReturned(graph: ref<ModuleGraph>, module: number, owner: number, role: EdgeRole): number {
  ownNode(graph, module, owner); let value: number = -1; let spare: number = -1;
  for (const edge of graph.modules[module].cached.result.ast.nodes[owner].edges) { if (edge.role == role) value = edge.node; if (edge.role == EdgeRole.Operand) spare = edge.node; }
  if (value < 0 || spare < 0) return -1;
  let edges: AstEdge[] = []; for (const edge of graph.modules[module].cached.result.ast.nodes[owner].edges) if (edge.role != EdgeRole.Operand) edges.push(edge.role == role ? new AstEdge(role, spare) : edge);
  graph.modules[module].cached.result.ast.nodes[owner].edges = edges; ownNode(graph, module, spare);
  graph.modules[module].cached.result.ast.nodes[spare].kind = NodeKind.AwaitExpression; graph.modules[module].cached.result.ast.nodes[spare].attributes = [];
  graph.modules[module].cached.result.ast.nodes[spare].edges = [new AstEdge(EdgeRole.Operand, value)]; return spare;
}

// El nodo `id` pasa a ser la llamada object."op"(args).
export function rewriteOperatorCall(graph: ref<ModuleGraph>, module: number, id: number, op: string, object: number, args: number[]): void {
  ownNode(graph, module, id);
  let edges: AstEdge[] = [new AstEdge(EdgeRole.Object, object)]; for (const arg of args) edges.push(new AstEdge(EdgeRole.Args, arg));
  graph.modules[module].cached.result.ast.nodes[id].kind = NodeKind.MemberCallExpression;
  graph.modules[module].cached.result.ast.nodes[id].attributes = [new AstAttribute(AttributeKind.Method, op), new AstAttribute(AttributeKind.Optional, "false")];
  graph.modules[module].cached.result.ast.nodes[id].edges = edges;
}
