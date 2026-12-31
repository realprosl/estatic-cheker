// API pública de compiler/checker/ (#177): lo único que pueden importar las demás capas.
// Generado a partir de los imports reales; añade aquí lo que otra capa necesite.

export { ClassTree } from "./classes";
export { NativeComptime } from "./comptime";
export { constantIntegerText } from "./constant";
export { analyzeProject } from "./expansion";
export { formatModuleInterface } from "./format";
export { CheckResult, MetaNode, MetaParamEntry, MetaFieldEntry, MetaMethodEntry, getMetaNodeIndex, readonlyMethodReceiver } from "./model";
export { MetaEnclosing, MetaFieldInfo, MetaMethodInfo, collectVisibleFields, collectVisibleMethods, collectEnumOrUnionValues, enclosingCallableInfo, formatMetaModuleName, formatMetaType, metaClassSymbol, sourceSliceOf } from "./meta";
export { TypeWriter } from "./writer";
export { rewriteOperatorCall, awaitReturned } from "./operators";
export { nativeBinaryPromotion, nativeInteger64, nativeNumericLiteral, nativeUnaryPromotion } from "./numeric";
export { resourceSubstitution, resourceType, resourceFields, ResourceFields } from "./ownership";
export { semanticArray, literalTypeText, dynamicType, looseType, restPosition, tupleRest, typedArrayElement, bytesType, dataViewAccessor, canonicalSymbol, fixedArrayElement, fixedArraySize, functionClose, functionParams, functionReturn, genericArguments, genericBase, joinTypes, literalKind, literalType, literalValue, numericType, primitiveType, replaceType, replaceTypesSimultaneous, semanticElement, semanticTuple, splitTypes } from "./types";
