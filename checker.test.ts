import {assertDiagnostic} from "../diag/diagnostic-contract.ts";
import {createHash} from "node:crypto";
import {test,before,after} from "node:test";
import assert from "node:assert/strict";
import {mkdtempSync,mkdirSync,writeFileSync,rmSync,readFileSync,readdirSync} from "node:fs";
import {dirname,join} from "node:path";
import {spawnSync} from "node:child_process";
import {buildLoader,root} from "../modules/build.ts";
const directory=mkdtempSync(join(root,"build-checker-test-")); let binary:string;
before(async()=>{binary=process.env.ESTATIC_CHECKER_BINARY??await buildLoader(join(directory,"binary"),"compiler/checker/demo.ts",true);});
after(()=>rmSync(directory,{recursive:true,force:true}));
function fixture(source:string,files:Record<string,string>={}){const dir=mkdtempSync(join(directory,"project-"));for(const[name,text]of Object.entries({"main.ets":source,...files})){mkdirSync(dirname(join(dir,name)),{recursive:true});writeFileSync(join(dir,name),text);}return{entry:join(dir,"main.ets"),cache:join(dir,"cache")};}
function run(f:ReturnType<typeof fixture>,status=0){const p=spawnSync(binary,[f.entry,"--cache",f.cache],{encoding:"utf8",timeout:60000,maxBuffer:64*1024*1024});assert.ifError(p.error);assert.equal(p.status,status,p.stderr+p.stdout.slice(-3000));if(process.env.ESTATIC_TEST_COMPARE_JOBS==="1") {
 const reference=spawnSync(binary,[f.entry,"--cache",f.cache,"--jobs","1"],{encoding:"utf8",timeout:60000,maxBuffer:64*1024*1024});
 assert.ifError(reference.error);assert.equal(reference.status,p.status,reference.stderr);assert.equal(p.stdout,reference.stdout,"parallel checker changed checked tables or diagnostic order");
}const g=JSON.parse(p.stdout);g.diagnostics.forEach(assertDiagnostic);g.binding.diagnostics.forEach(assertDiagnostic);assert.equal(g.success,status===0);return g;}
function check(source:string,files:Record<string,string>={}){return run(fixture(source,files));}
function error(source:string,pattern:RegExp,files:Record<string,string>={}){const g=run(fixture(source,files),1);assert.ok(g.diagnostics.some((d:any)=>d.phase==="checker"&&pattern.test(`${d.code}: ${d.message}`)),JSON.stringify(g.diagnostics));return g;}
// Se acepta porque la closure comparte la variable con su función (#534).
function shares(source:string){const g=check(source);assert.ok(g.captures.some((c:any)=>c.mode==="shared"),JSON.stringify(g.captures));}
function types(g:any,kind:string){return g.files.flatMap((f:any)=>f.ast.nodes.map((n:any,i:number)=>n.kind===kind?f.types[i]:null).filter((x:any)=>x!==null));}
const valid:Record<string,string>={
 updates:'let i=0;i++;++i;i--;--i;for(let j=0;j<3;j++){}let xs=[1];xs[0]++;class C{x:number=0;inc():number{return ++this.x;}}let c=new C();c.inc();',
 updateReferences:'function inc(n:ref<number>):number{return n++;}let n=0;inc(n);',
 updateNumericTypes:'let small:i8=1;const old:i8=small++;const next:i8=++small;let exact:u64=9007199254740993;const saved:u64=exact++;let single:f32=1;single++;',
 empty:"",
 primitives:'const n=1; const s="x"; const b=true; print(n); print(s); print(b);',
 arithmetic:'let x:number=1; x=x+2*3; x-=1; print(x);',
 strings:'const s="x"+2; print(s.toUpperCase()); print(s.charAt(0)); print(s.length);',
 condition:'let n=0; if(true){n=1;}else{n=2;} while(n<5){n+=1;}',
 loop:'for(let i=0;i<3;i=i+1){if(i==1)continue; break;}',
 function:'function f(x:number):number{return x+1;} const n=f(2);',
 forward:'const n=f(2); function f(x:number):number{return x;}',
 recursive:'function f(n:number):number{if(n==0)return 1; return n*f(n-1);} print(f(4));',
 returns:'function f(b:boolean):string{if(b)return "yes";else return "no";}',
 void:'function f():void{return;} f();',
 parameters:'function f(x:number=2,y?:string):number{return x;} print(f()); print(f(1)); print(f(1,"a"));',
 arrows:'const f=(n:number)=>n+1; print(f(2));',
 arrowBlock:'const f=(n:number):number=>{return n;}; print(f(2));',
 arrays:'let a:number[]=[]; a.push(1); a[0]=2; print(a[0]); print(a.length);',
 inferredArray:'const a=[1,2,3]; print(a[1]);',
 tuple:'const t:[number,string]=[1,"x"]; print(t[1]);',
 inferredTuple:'const t=[1,"x"]; print(t[0]);',
 arrayAlias:'const a:Array<number> =[1]; print(a[0]);',
 alias:'type N=number; type NN=N; const n:NN=1; print(n);',
 literalTypeAlias:'type option = "Hola" | "Adios"; function printSaludo(saludo:option):void{print(saludo);} printSaludo("Hola");',
 literalTypeNumber:'type count = 1 | 2; const n:count = 1; print(n);',
 literalTypeBoolean:'type flag = true | false; const f:flag = true; print(f);',
 literalTypeBooleanMember:'type flag = true | false; const f:flag = false; print(f);',
 literalTypeSingle:'type only = "Hola"; const s:only = "Hola"; print(s);',
 literalTypeWidening:'type option = "Hola" | "Adios"; const s:string = "Hola"; print(s);',
 literalTypeUnionAssign:'type option = "Hola" | "Adios"; let s:option = "Hola"; s = "Adios"; print(s);',
 typeof:'const n=1; type N=typeof n; const x:N=2;',
 union:'let x:number|string=1; x="a";',
 ternary:'const x=true?1:2;',
 satisfies:'const n=1 satisfies number;',
 cast:'const s=1 as string;',
 template:'const n=1; const s=`hello ${n+1}`;',
 interface:'interface I{x:number; y?:string;} const i:I={x:1}; print(i.x);',
 contextualCall:'interface I{x:number;} function f(i:I):number{return i.x;} print(f({x:1}));',
 contextualArrayCall:'function f(a:number[]):number{return a.length;} print(f([]));',
 class:'class C{x:number=1; get():number{return this.x;}} let c=new C(); print(c.get()); c.x=2;',
 constructor:'class C{constructor(public x:number){}} let c=new C(2); print(c.x);',
 static:'class C{static x:number=1; static get():number{return C.x;}} print(C.get()); C.x=2;',
 privateInside:'class C{private x:number=1; get():number{return this.x;}} let c=new C(); print(c.get());',
 generic:'function id<T>(x:T):T{return x;} const n=id(2); const s=id<string>("x");',
 genericArray:'function first<T>(x:T[]):T{return x[0];} print(first([1,2]));',
 overload:'function f(x:number):number{return x;} function f(x:string):string{return x;} const n=f(1); const s=f("x");',
 numeric:'let x:i8=127; let y:u16=65535; x=-128; print(x+y);',
};
for(const[name,source]of Object.entries(valid))test(`checker accepts ${name}`,()=>{const g=check(source);assert.equal(g.diagnostics.length,0);});
const invalid:[string,string,RegExp][]=[
 ['update constant','const n=0;n++;',/inmutable/],
 ['update prefix constant','const n=0;++n;',/inmutable/],
 ['update string','let n="s";n++;',/destino numérico/],
 ['update boolean','let n=true;--n;',/destino numérico/],
 ['update readonly field','class C{readonly x:number=1;}let c=new C();c.x++;',/inmutable|readonly/],
 ['update const reference','function f(n:constRef<number>):void{n++;}',/readonly|inmutable/],
 ['update borrowed array','function f(xs:constRef<number[]>):void{xs[0]++;}',/readonly|inmutable/],
 ['variable','const n:number="x";',/incompatible/],
 ['assignment','let n=1; n="x";',/incompatible/],
 ['constant','const n=1; n=2;',/inmutable/],
 ['condition','if(print(2))print(1);',/no sirve como condición/],
 ['return','function f():number{return "x";}',/incompatible/],
 ['bareReturn','function f():number{return;}',/incompatible/],
 ['missingReturn','function f(b:boolean):number{if(b)return 1;}',/rutas/],
 ['topReturn','return 1;',/fuera/],
 ['arity','function f(n:number):number{return n;} f();',/firma/],
 ['argument','function f(n:number):number{return n;} f("x");',/firma/],
 ['notCallable','const x=1; x();',/invocable/],
 ['member','const x="s"; print(x.unknown);',/miembro/],
 ['methodArgument','print("x".charAt("a"));',/incompatible/],
 ['array','const a:number[]=["x"];',/incompatible/],
 ['emptyArray','const a=[];',/anotación/],
 ['tuple','const a:[number,string]=[1,2];',/incompatible/],
 ['tupleBounds','const a=[1,"x"]; print(a[2]);',/rango/],
 ['index','const a=[1]; print(a["s"]);',/incompatible/],
 ['interfaceMissing','interface I{x:number;} const i:I={};',/Falta/],
 ['interfaceExtra','interface I{x:number;} const i:I={x:1,y:2};',/desconocido/],
 ['interfaceField','interface I{x:number;} const i:I={x:"a"};',/incompatible/],
 ['private','class C{private x:number=1;} const c=new C(); print(c.x);',/privado/],
 ['readonly','class C{readonly x:number=1;} let c=new C(); c.x=2;',/inmutable/],
 ['staticReceiver','class C{static x:number=1;} const c=new C(); print(c.x);',/Receptor/],
 ['constructorArity','class C{} new C(1);',/constructor/],
 ['constructorType','class C{constructor(public x:number){}} new C("x");',/firma/],
 ['tdz','print(x); let x=1;',/antes de inicializar/],
 ['circular','const x=x;',/circular/],
 ['aliasCircular','type A=B; type B=A; const a:A=1;',/circular/],
 ['literalTypeMismatch','type option = "Hola" | "Adios"; const s:option = "Chao";',/no pertenece/],
 ['literalTypeMismatchNumber','type count = 1 | 2; const n:count = 3;',/no pertenece/],
 ['literalTypeMismatchBoolean','type flag = true | false; const f:flag = "true"; print(f);',/no pertenece/],
 ['literalTypeMismatchArgument','type option = "Hola" | "Adios"; function f(s:option):void{print(s);} f("Chao");',/no pertenece/],
 ['literalTypeMismatchReturn','type option = "Hola" | "Adios"; function f():option{return "Chao";}',/no pertenece/], ['voidVariable','function f():void{} const x=f();',/void/],
 ['genericMismatch','function id<T>(x:T):T{return x;} id<string>(1);',/firma/],
 ['ambiguous','function f(x:number):number{return x;} function f(x:i32):i32{return x;} f(1);',/ambigua/],
 ['range','const x:u8=256;',/rango/],
 ['signedRange','const x:u8=-1;',/rango/],
 ['callRange','function f(x:i8):void{} f(128);',/rango/],
 ['break','break;',/E3023|dentro de un bucle/],
];
for(const[name,source,pattern]of invalid)test(`checker rejects ${name}`,()=>error(source,pattern));
// #223: un literal sin tipo deduce su forma (antes pedía una interfaz).
test('checker: literal de objeto sin tipo deduce su forma (#223)',()=>check('const x={a:1,b:"s"};const y={b:"t",a:2};let z=x;z=y;print(z.a);'));
test('checker: una forma deducida no admite un campo que no tiene (#223)',()=>error('const x={a:1};print(x.b);',/no declara/));

test('checker: inferred node and symbol types plus selected overload',()=>{const g=check(valid.overload);assert.deepEqual(types(g,'CallExpression'),['number','string']);assert.equal(g.files[0].selected.filter((n:number)=>n>=0).length,2);const symbols=g.binding.symbols;assert.equal(g.symbolTypes[symbols.findIndex((s:any)=>s.name==='n')],'number');});
test('checker: imported function and alias use original types',()=>{const g=check('import {f,N} from "./lib"; const n:N=f(2);',{'lib.ets':'export type N=number; export function f(x:N):N{return x;}'});assert.equal(g.files.length,2);assert.ok(types(g,'CallExpression').includes('number'));});
test('checker: namespace call uses selected origin',()=>check('import * as ns from "./lib"; print(ns.f(1));',{'lib.ets':'export function f(x:number):string{return "x";}'}));
test('checker: imported function rejects wrong type',()=>error('import {f} from "./lib"; f("x");',/firma/,{'lib.ets':'export function f(x:number):number{return x;}'}));
test('checker: module homonyms have distinct nominal types',()=>error('import {C as A} from "./a"; import {C as B} from "./b"; const a:A=new B();',/incompatible/,{'a.ets':'export class C{x:number=1;}','b.ets':'export class C{x:number=1;}'}));
test('checker: reexport default type identity',()=>check('import C from "./barrel"; const c:C=new C(); print(c.x);',{'barrel.ets':'export {default} from "./lib";','lib.ets':'export default class C{x:number=1;}'}));
test('checker: import cannot be reassigned',()=>error('import {x} from "./lib"; x=2;',/import/,{'lib.ets':'export let x=1;'}));
test('checker: type-only typeof query',()=>check('import type {f} from "./lib"; type F=typeof f; const g:F=():number=>1; print(g());',{'lib.ets':'export function f():number{return 1;}'}));
test('checker: upstream errors short circuit type tables',()=>{for(const source of ['import "./absent";','const x=;','print(missing);']){const g=run(fixture(source),1);assert.equal(g.files.length,0);assert.equal(g.symbolTypes.length,0);assert.ok(g.diagnostics.every((d:any)=>d.phase!=='checker'));}});
test('checker: Unicode CRLF positions survive',()=>{const g=error('const s="🙂";\r\nconst n:number="x";',/incompatible/);assert.equal(g.diagnostics[0].line,2);assert.equal(g.diagnostics[0].column,16);assert.equal(g.diagnostics[0].offset,'const s="🙂";\r\nconst n:number='.length);});
test('checker: cold/warm processes preserve complete typed output',()=>{const f=fixture('import {f} from "./lib"; const n=f(1);',{'lib.ets':'export function f(n:number):number{return n+1;}'});const first=run(f);const second=run(f);assert.deepEqual(second,first);writeFileSync(join(dirname(f.entry),'lib.ets'),'export function f(n:number):string{return "x";}');const third=run(f);assert.deepEqual(types(third,'CallExpression'),['string']);});
test('checker: real hello example checks natively',()=>{const g=check(readFileSync(join(root,'examples/hello.ts'),'utf8'));assert.ok(types(g,'CallExpression').includes('number'));});

test('checker: interface construction is stopped by binding',()=>{const g=run(fixture('interface I{x:number;} new I();'),1);assert.equal(g.diagnostics[0].phase,'binder');assert.equal(g.files.length,0);});

test('checker: increment expression is actually checked',()=>error('for(let i=0;i<3;i="x"){}',/incompatible/));
test('checker: receiver writes are checked inside constructor',()=>check('class C{x:number; constructor(x:number){this.x=x;}} let c=new C(1); c.x=2;'));
// #212: como en TypeScript, const y readonly solo impiden reasignar.
for(const [name,source] of Object.entries({
  constField:'class C{x:number=1;} const c=new C(); c.x=2;',
  constIndex:'const a=[1]; a[0]=2;',
  constPush:'const xs:number[]=[]; xs.push(1); print(xs.length);',
  constMap:'const m:Map<string,number> =new Map<string,number>(); m.set("a",1); m.delete("a");',
  constMethod:'class C{x:number=0; set():void{this.x=1;}} const c=new C(); c.set();',
  readonlyFieldContent:'class C{readonly xs:number[]=[]; add():void{this.xs.push(1);}} let c=new C(); c.add(); c.xs.push(2);',
  constOptionalPush:'const o:Optional<number[]> =optionalSome([1]);o?.push(2);',
  constFixedArray:'const a:number[2]=[1,2];a[0]=2;',
  constMapSet:'const m=new Map<string,number>();m.set("s",1);',
  constMapDelete:'const m=new Map<string,number>();delete m["s"];',
  constSort:'const a=[2,1];a.sort();',
  constOptionalMethod:'class C{x:number=1;set():void{this.x=2;}}const o:Optional<C> =optionalSome(new C());o?.set();',
}))test(`checker: const permite modificar el contenido (#212): ${name}`,()=>check(source));
for(const [name,source,pattern] of [
  ['reassign','const xs:number[]=[]; xs=[1];',/inmutable/],
  ['update','const n=0;n+=1;',/inmutable/],
  ['readonlyField','class C{readonly xs:number[]=[];} let c=new C(); c.xs=[1];',/inmutable|readonly/],
  ['refBorrow','function f(xs:ref<number[]>):void{xs=[];}const xs:number[]=[];f(xs);',/inmutable|E4208/],
  ['sharedLoan','const xs:number[]=[1];const r=constRef(xs);xs.push(2);print(r);',/E42/],
  ['readonlyType','function f(xs:constRef<number[]>):void{xs.push(1);}',/readonly|inmutable/],
] as const)test(`checker: const sigue impidiendo reasignar (#212): ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['operatorCompound','class V{x:number=1;"+"(o:constRef<V>):V{return new V();}}let a:V=new V();a+=a;',/no se deriva/],
 ['operatorNotEqual','class V{x:number=1;"=="(o:constRef<V>):boolean{return true;}}const a:V=new V();print(a!=a);',/define '==' pero no '!='/],
 ['operatorArity','class V{x:number=1;"+"():V{return new V();}}',/recibe 1 parámetro/],
 ['operatorBoolean','class V{x:number=1;"<"(o:constRef<V>):number{return 1;}}',/tiene que devolver boolean/],
 ['operatorIndexWrite','class L{"[]"(i:number):number{return i;}}let l:L=new L();l[0]=1;',/no se puede asignar por índice/],
] as const)test(`checker: operadores en clases (#200) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['symbolConcat','const s=Symbol("a");print("x"+s);',/E3001: No se puede concatenar/],
 ['symbolTemplate','const s=Symbol("a");print(`${s}`);',/no se convierte solo a string/],
 ['symbolOrder','print(Symbol()<Symbol());',/solo se comparan con == y !=/],
 ['symbolArgs','const s=Symbol("a","b");',/como mucho una descripción/],
] as const)test(`checker: symbol (#221) rechaza ${name}`,()=>error(source,pattern));
test('checker: array pop returns T | undefined as in TypeScript',()=>{const g=check('let a=[1]; const n=a.pop(); const m:number=a.shift()??0; print(n??m);');assert.ok(types(g,'MemberCallExpression').includes('Optional<number>'));});
// El offset de `includes` es opcional, igual que en JavaScript y TypeScript:
// `includes("b")` y `includes("b",0)` son ambos validos.
test('checker: string includes accepts an optional offset parameter',()=>{check('print("abc".includes("b",0));');check('print("abc".includes("b"));');});
test('checker: join accepts any element type as in TypeScript',()=>{check('const a=[1]; print(a.join(","));');check('const b=[true]; print(b.join());');});
test('checker: no string index writes',()=>error('let s="abc"; s[0]="x";',/string por índice/));
test('checker: class name is not a runtime value',()=>error('class C{} const c=C;',/requiere new/));
test('checker: overload context does not impose the first array element type',()=>{const g=check('function f(x:number[]):number{return 1;} function f(x:string[]):string{return "x";} const s=f(["x"]);');assert.deepEqual(types(g,'CallExpression'),['string']);});
test('checker: dotted typeof resolves an original imported callable',()=>{const g=check('import * as ns from "./lib"; type F=typeof ns.f; const f:F=():number=>1;',{'lib.ets':'export function f():number{return 1;}'});assert.ok(g.symbolTypes.includes('()=>number'));});
test('checker: standalone ownership allocation is supported',()=>check('class C{} const c:ptr<C> = new C();'));
test('checker: reader captures now pass by value',()=>{const g=check('function f():()=>number{const x=1; return ():number=>x;}');assert.equal(g.captures[0].mode,'value');});

for(const name of ['primitives','arithmetic','strings','function','forward','recursive','returns','void','arrays','inferredArray','tuple','alias','satisfies','cast','template','interface','class','constructor','static','generic','numeric'])test(`checker accepts ${name}`,()=>{ check(valid[name]); });
for(const name of ['variable','assignment','constant','return','bareReturn','arity','argument','notCallable','member','array','emptyArray','interfaceMissing','interfaceExtra','private','staticReceiver','constructorType','range','signedRange'])test(`checker rejects ${name}`,()=>{
 const [,source]=invalid.find(([n])=>n===name)!;
 run(fixture(source),1);
});
for(const [source,expected]of [['const x=1+2;','number'],['const x="a"+1;','string'],['const x=true;','boolean'],['const x=[1,2];','number[]'],['const x=(n:number)=>n+1;','(number)=>number']])test(`checker inferred type ${expected}`,()=>{
 const g=check(source);const sid=g.binding.symbols.findIndex((s:any)=>s.name==='x');assert.equal(g.symbolTypes[sid],expected);
});

// Casos que stage 0 no aceptaba (typeof, genericArray) o no rechazaba (readonly, callRange).
for(const name of ['typeof','genericArray'])test(`checker accepts ${name}`,()=>{ check(valid[name]); });
for(const name of ['readonly','callRange'])test(`checker rejects ${name}`,()=>{
 const [,source]=invalid.find(([n])=>n===name)!;run(fixture(source),1);
});
test('checker: qualified homonyms remain distinct in one annotation',()=>{const g=check('import * as a from "./a"; import * as b from "./b"; const c:a.C|b.C=new a.C();',{'a.ets':'export class C{x:number=1;}','b.ets':'export class C{x:number=1;}'});const sid=g.binding.symbols.findIndex((s:any)=>s.name==='c');const union=g.symbolTypes[sid].split('|');assert.equal(union.length,2);assert.notEqual(union[0],union[1]);});

test('checker: instantiated generic signature is preserved for future codegen',()=>{const g=check('function id<T>(x:T):T{return x;} const n=id(1);');const file=g.files[0];const call=file.ast.nodes.findIndex((n:any)=>n.kind==='CallExpression');assert.equal(file.signatures[call],'(number)=>number');assert.equal(file.selectedModules[call],0);});

const box='class Box{value:number=1;} ';
const safetyValid:Record<string,string>={
 move:box+'let p:ptr<Box> = new Box(); const q:ptr<Box> = move(p); print(q.value);',
 reinitialize:box+'let p:ptr<Box> = new Box(); const q=move(p); p=new Box(); print(p.value);',
 branchReturn:box+'function f(p:ptr<Box>,b:boolean):number{if(b){const q=move(p); return q.value;} return p.value;}',
 branchReinit:box+'function f(p:ptr<Box>,b:boolean):number{if(b){const q=move(p); p=new Box();}return p.value;}',
 trueBranch:box+'let p:ptr<Box> = new Box(); if(false){const q=move(p);} print(p.value);',
 loopReinit:box+'let p:ptr<Box> = new Box(); let i=0; while(i<2){const q=move(p);p=new Box();i+=1;}print(p.value);',
 breakOnce:box+'let p:ptr<Box> = new Box(); while(true){const q=move(p);break;}',
 concatPrimitives:'enum E{A="a"} enum N{X,Y} const s:string="x"+1.5+true+E.A+N.Y; print(s);',
 concatOptionalDefault:'let m=new Map<number,string>(); const s:string="x"+(m.get(1)??"none"); print(s);',
 topLevelBlockClosure:'let acc=0;for(let i=0;i<3;i=i+1){let counts:number[]=[0,0];const inc=(k:number):void=>{counts[k]=counts[k]+1;};inc(1);acc=acc+counts[1];} print(acc);',
 topLevelBareBlockClosure:'{let x=0;const g=():number=>{x+=1;return x;};print(g());}',
 moveString:'let s:string="hola"; const t:string=move(s); print(t);',
 moveArray:'let a:number[]=[1,2]; const b=move(a); print(b.length);',
 moveMap:'let m=new Map<string,number>(); const n=move(m); print(n.size);',
 moveClass:box+'let b=new Box(); const c=move(b); print(c.value);',
 moveParameter:'function f(s:string):string{return move(s);} print(f("x"));',
 moveReinitialize:'let s:string="a"; const t=move(s); s="b"; print(s+t);',
 moveBranchReinit:'function f(b:boolean):string{let s="a"; if(b){const t=move(s); s="b";} return s;}',
 borrowedParameter:box+'function f(b:ref<Box>):void{b.value=2;} let b=new Box();f(b);',
 sharedParameter:box+'function f(b:constRef<Box>):number{return b.value;} const b=new Box();print(f(b));',
 localBorrow:box+'function f():void{let b=new Box(); const r:ref<Box> = ref(b); r.value=2;print(r.value);}',
 nll:box+'function f():void{let b=new Box();const a=ref(b);print(a.value);const c=ref(b);print(c.value);}',
 unusedBorrows:box+'function f():void{let b=new Box();const a=ref(b);const c=ref(b);}',
 sharedBorrows:box+'function f():void{let b=new Box();const a=constRef(b);const c=constRef(b);print(a.value+c.value);}',
 separateBorrowRoots:box+'function f():void{let b=new Box();let c=new Box();const a=ref(b);const d=ref(c);print(a.value+d.value);}',
 readonly:'let a:readonly number[]=[1];print(a[0]);',
 constOwner:box+'const p:constPtr<Box> = new Box();print(p.value);',
 localClosure:'function f():number{let x=0;const g=():number=>{x+=1;return x;};return g();}',
 returnedReader:'function f(x:number):()=>number{return ():number=>x;}',
 returnedReaderArray:'type Reader=()=>number;function f(x:number):Reader[]{const a:Reader[]=[():number=>x];return a;}',
 globalClosure:'let x=0;function f():()=>number{return ():number=>{x+=1;return x;};}',
 shadowClosure:'function f():()=>number{let x=0;const bad=():number=>{x+=1;return x;};{const bad=():number=>7;return bad;}}',
 fullRoutes:'function f(b:boolean):number{if(b)return 1;return 2;}',
 endless:'function f():number{while(true){}}',
 loopReturn:'function f():number{while(true){return 1;}}',
 unreachable:'function f():number{return 1;print(2);}',
};
for(const[name,source]of Object.entries(safetyValid))test(`native safety accepts ${name}`,()=>check(source));
const safetyInvalid:[string,string,RegExp][]=[
 ['useMoved',box+'let p:ptr<Box> = new Box(); const q=move(p);print(p.value);',/E4102/],
 ['doubleMove',box+'let p:ptr<Box> = new Box(); const q=move(p);const r=move(p);',/E4102/],
 ['copyOwner',box+'let p:ptr<Box> = new Box(); const q=p;',/E4101/],
 ['movePlain','let n=1;move(n);',/E4100/],
 ['concatOptional','let m=new Map<number,string>(); const s:string="x"+m.get(1);',/E3001.*undefined.*\?\?/s],
 ['concatArray','const a:number[]=[1]; const s:string="x"+a;',/E3001.*concatenar/],
 ['concatClass','class K{v:number=1;} const k=new K(); const s:string=k+"x";',/E3001.*concatenar/],
 ['moveBoolean','let b=true;const c=move(b);',/E4100/],
 ['moveConstString','const s="a";const t=move(s);',/E4100.*let/],
 ['moveTemporary','let t=move("a"+"b");',/E4100/],
 ['moveStringField',box+'class S{s:string="a";} let o=new S(); const t=move(o.s);',/E4100/],
 ['moveBorrowed','function f(s:constRef<string>):string{return move(s);}',/E4100/],
 ['useMovedString','let s:string="a"; const t=move(s); print(s);',/E4102.*línea 1/],
 ['doubleMoveArray','let a:number[]=[1]; const b=move(a); const c=move(a);',/E4102/],
 ['maybeMovedString','function f(b:boolean):string{let s="a"; if(b){const t=move(s);} return s;}',/E4103/],
 ['loopMovedString','function f(b:boolean):void{let s="a"; while(b){const t=move(s);}}',/E4103/],
 ['maybeMove',box+'function f(p:ptr<Box>,b:boolean):number{if(b){const q=move(p);}return p.value;}',/E4103/],
 ['bothMove',box+'function f(p:ptr<Box>,b:boolean):number{if(b){const q=move(p);}else{const r=move(p);}return p.value;}',/E4102/],
 ['loopMove',box+'function f(p:ptr<Box>,b:boolean):number{while(b){const q=move(p);}return p.value;}',/E4103/],
 ['loopContinue',box+'function f(p:ptr<Box>,b:boolean):void{while(b){const q=move(p);continue;}}',/E4103/],
 ['zeroIteration',box+'function f(p:ptr<Box>,b:boolean):number{while(b){const q=move(p);break;}return p.value;}',/E4103/],
 ['argumentOrder',box+'function f(a:ptr<Box>,b:number):void{} let p:ptr<Box> = new Box(); f(move(p),p.value);',/E4102/],
 ['copyArgument',box+'function f(a:ptr<Box>):void{} let p:ptr<Box> = new Box(); f(p);',/E4101/],
 ['borrowField',box+'class C{b:ref<Box>;} ',/E4203/],
 ['borrowReturn',box+'function f(b:ref<Box>):ref<Box>{return b;}',/E4203/],
 ['borrowArray',box+'function f():void{const a:ref<Box>[]=[];}',/E4203/],
 ['borrowGlobal',box+'let b=new Box();const r=ref(b);',/E4203/],
 ['borrowTemporary',box+'function f():void{const r=ref(new Box());}',/E4208/],
 ['mutableConst',box+'function f(b:ref<Box>):void{} const b=new Box();f(b);',/E4208/],
 ['aliasArguments',box+'function f(a:ref<Box>,b:constRef<Box>):void{} let b=new Box();f(b,b);',/E4206/],
 ['overlap',box+'function f():void{let b=new Box();const a=ref(b);const c=ref(b);print(a.value+c.value);}',/E4206/],
 ['receiverAlias',box+'class Holder{items:Box[]=[new Box()];n:number=0;take(b:constRef<Box>):void{this.n+=b.value;}peek(b:constRef<Box>):number{return b.value+this.n;}run():void{this.take(this.items[0]);}}',/E4206/],
 ['receiverAliasLocal',box+'class Holder{items:Box[]=[new Box()];n:number=0;take(b:constRef<Box>):void{this.n+=b.value;}peek(b:constRef<Box>):number{return b.value+this.n;}} let h=new Holder();h.take(h.items[0]);',/E4206/],
 ['moveBorrowed',box+'function f():void{let p:ptr<Box> = new Box();const a=constRef(p);const q=move(p);print(a.value);}',/E4207/],
 ['writeBorrowed',box+'function f():void{let b=new Box();const a=constRef(b);b.value=2;print(a.value);}',/E4207/],
 ['readonlyWrite','let a:readonly number[]=[1];a[0]=2;',/E4300/],
 ['constOwnerWrite',box+'let p:constPtr<Box> = new Box();p.value=2;',/E4300/],
 ['memoryCast',box+'let b=new Box();const p=b as ptr<Box>;',/E4301/],
 ['closureBorrow',box+'function f(b:constRef<Box>):()=>number{return ():number=>b.value;}',/E4209/],
 ['closureOwner',box+'function f(p:ptr<Box>):()=>number{return ():number=>p.value;}',/E4209/],

 ['indirectTdz','const n=f();let x=1;function f():number{return x;}',/E4001/],
 ['defaultTdz','function f(x:number=y,y:number=1):number{return x;}',/E4001/],
 ['creationTdz','function f():void{const g=():number=>x;let x=1;print(g());}',/E4001/],
 ['missingRoute','function f(b:boolean):number{while(b){return 1;}}',/rutas/],
];
for(const[name,source,pattern]of safetyInvalid)test(`native safety rejects ${name}`,()=>error(source,pattern));

for(const[name,source]of Object.entries({
 function:'class Hidden{} export function f(x:Hidden):void{}',
 field:'class Hidden{} export interface Public{value:Hidden;}',
 method:'class Hidden{} export interface Public{get():Hidden;}',
 alias:'type Hidden=number;export type Public=Hidden;',
 inferred:'class Hidden{} export const value=new Hidden();',
 array:'class Hidden{} export function f():Hidden[]{return [];}',
 aliasReturn:'type Hidden=number;export function f():Hidden{return 1;}',
}))test(`native public surface rejects private ${name}`,()=>error(source,/E4401/));
test('native public surface permits an explicitly exported alias identity',()=>check('class Hidden{} export {Hidden as Public};export function f():Hidden{return new Hidden();}'));
test('native public surface excludes private implementation fields',()=>check('class Hidden{} export class Public{private hidden:Hidden=new Hidden();get():number{return 1;}}'));
test('native public surface checks unused overload returns',()=>error('class Hidden{} export function f(x:number):number{return x;}export function f(x:string):Hidden{return new Hidden();}',/E4401/));
test('native public surface validates imported public types',()=>check('import {Box} from "./lib";export function f():Box{return new Box();}',{'lib.ets':'export class Box{value:number=1;}'}));

test('native safety: mutable scalar references write their referent',()=>check('function inc(x:ref<number>):void{x+=1;}function f():void{let n=1;const r=ref(n);r=2;inc(r);print(r);}'));
test('native safety: borrow of temporary call argument is rejected',()=>error(box+'function f(x:ref<Box>):void{}f(new Box());',/E4208/));
test('native safety: a temporary may be lent as constRef (#320)',()=>check(box+'function f(x:constRef<Box>):void{}f(new Box());'));
test('native safety: const borrow cannot become mutable',()=>error(box+'function f(x:constRef<Box>):void{const r=ref(x);}',/E4300|incompatible/));
test('native safety: readonly array cannot be mutated by a method',()=>error('let a:readonly number[]=[1];a.push(2);',/E4300/));
test('native safety: borrowed array element mutation remains allowed',()=>check('function f(a:ref<number[]>):void{a[0]=2;a.push(3);}let a=[1];f(a);'));
test('native safety: explicit transfer to an owning parameter',()=>check(box+'function f(p:ptr<Box>):number{return p.value;}let p:ptr<Box> = new Box();print(f(move(p)));'));
test('native safety: fresh allocation can initialize owning parameter',()=>check(box+'function f(p:ptr<Box>):number{return p.value;}print(f(new Box()));'));
test('native safety: factory returns ownership explicitly',()=>check(box+'function make():ptr<Box>{let p:ptr<Box> = new Box();return move(p);}let p=make();print(p.value);'));
test('native safety: shadowed move is an ordinary function',()=>check('function move(n:number):number{return n;}const n=move(1);print(n);'));
test('native safety: shadowed ref is an ordinary function',()=>check('function ref(n:number):number{return n;}const n=ref(1);print(n);'));
test('native safety: owner aggregate elements require explicit transfer',()=>error(box+'let p:ptr<Box> = new Box();const a:ptr<Box>[]=[p];',/E4101/));
test('native safety: borrowed return inside a stored callable is rejected',()=>error(box+'type F=(x:ref<Box>)=>ref<Box>;function use(f:F):void{}',/E4203/));
test('native safety: field initializer participates in TDZ',()=>error('class C{x:number=late;}const c=new C();let late=1;',/E4001/));
test('native safety: direct calls propagate global ownership state',()=>error(box+'let p:ptr<Box> = new Box();function take():void{const q=move(p);}take();print(p.value);',/E4102/));
test('native safety: hidden callee reads retain the original file',()=>{const g=error('const n=f();let late=1;function f():number{return late;}',/E4001/);assert.equal(g.diagnostics[0].file.endsWith('/main.ets'),true);});
test('native safety: branch with transfer and return does not poison continuation',()=>check(box+'function f(p:ptr<Box>,b:boolean):number{if(b){const q=move(p);return 1;}return p.value;}'));
test('native safety: short circuit may transfer ownership',()=>error(box+'function consume(p:ptr<Box>):boolean{return true;}function f(p:ptr<Box>,b:boolean):number{const ok=b&&consume(move(p));return p.value;}',/E4103/));
test('native safety: constant short circuit skips ownership transfer',()=>check(box+'function consume(p:ptr<Box>):boolean{return true;}let p:ptr<Box> = new Box();const ok=false&&consume(move(p));print(p.value);'));
test('native safety: local closure captures callee aliases by identity',()=>{const g=check('function f(x:number):()=>number{const a=():number=>x;return ():number=>a();}');assert.equal(g.captures.length,2);assert.ok(g.captures.every((c:any)=>c.mode==='value'));});
test('native safety: local mutation still records reference capture without escape',()=>{const g=check('function f():number{let x=0;const inc=():number=>{x+=1;return x;};return inc();}');assert.equal(g.captures[0].mode,'reference');});
test('native safety: NLL ranges distinguish uses on the same line',()=>{const g=check(safetyValid.nll);assert.equal(g.borrows.length,2);assert.ok(g.borrows[0].end<g.borrows[1].begin);});
test('native safety: a shared lease blocks a later mutable call',()=>error(box+'function consume(x:ref<Box>):void{}function f():void{let b=new Box();const r=constRef(b);consume(b);print(r.value);}',/E4207/));
test('native public surface: nominal type inside callback return is validated',()=>error('class Hidden{}export function f():()=>Hidden{return ():Hidden=>new Hidden();}',/E4401/));
test('native public surface: type-only reexport provides public identity',()=>check('class Hidden{}export type {Hidden as Public};export function f():Hidden{return new Hidden();}'));
test('native public surface: barrel cannot hide a private type leak',()=>error('import {make} from "./barrel";print(make().value);',/E4401/,{'barrel.ets':'export {make} from "./lib";','lib.ets':'class Hidden{value:number=1;}export function make():Hidden{return new Hidden();}'}));
test('native public surface: identical type names in another module do not publish a private origin',()=>error('import {Public} from "./a";export class Hidden{}',/E4401/,{'a.ets':'class Hidden{}export interface Public{value:Hidden;}'}));
test('native safety: field initializer may read a global initialized before construction',()=>check('class C{x:number=late;}let late=1;const c=new C();print(c.x);'));
test('native effects: reassigned safe callables are resolved',()=>check('let f:()=>number=():number=>1;const g=():number=>2;f=g;print(f());'));
test('native safety: interface method calls do not dereference a missing body',()=>check('interface I{get():number;}function f(i:I):number{return i.get();}'));
for(const name of ['move','borrowedParameter','sharedParameter','sharedBorrows','localClosure','returnedReader','globalClosure','fullRoutes'])test(`native safety accepts ${name}`,()=>{check(safetyValid[name]);});
for(const name of ['useMoved','doubleMove','movePlain','maybeMove','borrowField','borrowReturn','overlap','closureBorrow'])test(`native safety rejects ${name}`,()=>{const [,source]=safetyInvalid.find(([key])=>key===name)!;run(fixture(source),1);});
test('native safety: unions cannot hide a borrowed lifetime',()=>error(box+'function f():void{let b=new Box();const r:ref<Box>|number=ref(b);}',/E4203/));
test('native safety: generic substitution cannot hide owner copying',()=>error(box+'function id<T>(x:T):T{return x;}let p:ptr<Box> = new Box();const q=id(move(p));',/E4101/));

for(const name of ['nll','unusedBorrows'])test(`native safety accepts ${name} (stage 0 los rechazaba por granularidad de línea)`,()=>{check(safetyValid[name]);});
test('native safety: default arguments are evaluated at the actual call site',()=>error('const n=f();let late=1;function f(x:number=late):number{return x;}',/E4001/));
test('native safety: omitted defaults may read an already initialized global',()=>check('let late=1;const n=f();function f(x:number=late):number{return x;}'));
test('native safety: write before let initialization remains TDZ',()=>error('x=1;let x=2;',/E4001/));
test('native safety: callee return paths participate in caller ownership join',()=>error(box+'let p:ptr<Box> = new Box();function consume(b:boolean):void{if(b){const q=move(p);return;}}consume(true);print(p.value);',/E4103|E4102/));
test('native safety: a direct callee cannot mutate a borrowed global',()=>error(box+'let b=new Box();function write():void{b.value=2;}function f():void{const r=constRef(b);write();print(r.value);}',/E4207/));
test('native safety: a read-only closure snapshot is independent of a later loan',()=>check('function f():number{let x=1;const g=():number=>x;const r=ref(x);print(g());return r;}'));
test('native safety: generic function arrays preserve callable element identity',()=>check('type Reader=()=>number;function first<T>(xs:T[]):T{return xs[0];}const xs:Reader[]=[():number=>1];const f=first(xs);print(f());'));

for(const [name,source] of Object.entries({
 receiver:'class C{s:string;f:()=>string;constructor(s:string){this.s=s;this.f=():string=>this.s;}}',
 push:'class C{hs:(()=>void)[]=[];n:number=0;on():void{this.hs.push(():void=>{this.n+=1;});}}',
}))test(`native safety: una closure con referencias no se guarda en un campo que vive más que la función: ${name} (estatic_ts#529)`,()=>error(source,/E4210/));
test('native safety: un campo admite closures con copias y callbacks recibidos (estatic_ts#529)',()=>check('class C{f:()=>number;g:(s:string)=>void;constructor(k:number,g:(s:string)=>void){this.f=():number=>k*2;this.g=g;}}const c=new C(2,(s:string):void=>print(s));c.g("x");print(c.f());'));
test('native safety: known push may retain a reference closure within its own local scope',()=>check('type Reader=()=>number;function f():number{let x=0;const g=():number=>{x+=1;return x;};let a:Reader[]=[];a.push(g);const h=a[0];return h();}'));

test('native effects: known callback writes cannot bypass an active loan',()=>error(box+'let b=new Box();const write=():number=>{b.value=2;return 2;};function consume(cb:()=>number):void{print(cb());}function f():void{const r=constRef(b);consume(write);print(r.value);}',/E4207/));

// Summary and call-site regressions: these intentionally extend v63.
const effectValid:Record<string,string>={
 inertFieldsSpawn:'class A{n:number=-1;s:Optional<string> = undefined;t:string[]=[];u:number[]=[1,-2];b:boolean=!true;}async function f():Promise<void>{await sleep(1);const x:A=new A();}spawn(f());',
 inertFieldsBorrow:'class F{t:string[]=[];}class S{a:string="";}function p():F{let o:F=new F();return o;}function f(s:ref<S>):void{const r=p();s.a="x";}',
 ephemeral:'function consume(f:()=>number):void{print(f());}function f():void{let x=0;consume(():number=>{x+=1;return x;});}f();',
 alias:'const first=():number=>1;const second=first;print(second());',
 branchTargets:'const a=():number=>1;const b=():number=>2;let f=true?a:b;print(f());',
 arrayTargets:'type Reader=()=>number;let a:Reader[]=[():number=>1];const f=a[0];print(f());',
 factory:'function make():()=>number{return ():number=>1;}const f=make();print(f());',
 identity:'function identity(f:()=>number):()=>number{return f;}function use():number{let n=0;const f=():number=>{n+=1;return n;};const g=identity(f);return g();}print(use());',
 localCarrier:'type Reader=()=>number;function consume(a:Reader[]):number{const f=a[0];return f();}function use():number{let n=0;return consume([():number=>{n+=1;return n;}]);}print(use());',
 defaultCallback:'function consume(f:()=>number=():number=>1):number{return f();}print(consume());',
 forwardEffects:'function a():number{return b();}function b():number{return 1;}print(a());',
 unrelatedOwner:box+'let p:ptr<Box> = new Box();function count(n:number):number{if(n==0)return 0;return count(n-1);}print(count(2));print(p.value);',
 recursiveOwner:box+'function consume(p:ptr<Box>,n:number):void{if(n==0)return;consume(move(p),n-1);}let p:ptr<Box> = new Box();consume(move(p),2);',
 mutualOwner:box+'let p:ptr<Box> = new Box();function a(n:number):number{if(n==0)return 0;return b(n-1);}function b(n:number):number{if(n==0)return 0;return a(n-1);}print(a(2));print(p.value);',
 recursiveBorrow:box+'function visit(b:constRef<Box>,n:number):number{if(n==0)return b.value;return visit(b,n-1);}let b=new Box();print(visit(b,2));',
 borrowerWrite:box+'function write(b:ref<Box>):void{b.value=2;}let b=new Box();write(b);',
 borrowerAlias:box+'function write(b:ref<Box>):void{const r=ref(b);r.value=2;}let b=new Box();write(b);',
 nestedBorrow:box+'function write(b:ref<Box>):void{b.value=2;}function outer(b:ref<Box>):void{write(b);}let b=new Box();outer(b);',
 readCallback:'let n=1;function apply(f:()=>number):number{return f();}function use():number{const r=constRef(n);const x=apply(():number=>n);return x+r;}print(use());',
 protectedUnrelated:'let n=1;let other=2;function apply(f:()=>number):number{return f();}function use():number{const r=ref(n);const x=apply(():number=>other);return x+r;}print(use());',
 interfaceTarget:'interface I{read():number;}const i:I={read:():number=>1};print(i.read());',
 interfaceField:'interface I{read:()=>number;}const i:I={read:():number=>1};const f=i.read;print(f());',
 transitiveUse:'function inner(f:()=>number):number{return f();}function outer(f:()=>number):number{return inner(f);}function use():number{let n=0;return outer(():number=>{n+=1;return n;});}print(use());',
 nestedUse:'function apply(f:()=>number):number{const g=():number=>f();return g();}function use():number{let n=0;return apply(():number=>{n+=1;return n;});}print(use());',
};
for(const[name,source]of Object.entries(effectValid))test(`native effects accepts ${name}`,()=>check(source));
const effectInvalid:[string,string,RegExp][]=[
 ['globalOwnerTarget',box+'let p:ptr<Box> = new Box();let f=():number=>1;const g=():number=>{const q=move(p);return q.value;};f=g;print(f());print(p.value);',/E4102|E4103/],
 ['targetLoan','let n=1;let f=():number=>1;const write=():number=>{n=2;return n;};f=write;function use():number{const r=constRef(n);const x=f();return r+x;}',/E4207/],
 ['borrowCallback',box+'let b=new Box();function apply(x:ref<Box>,f:()=>number):number{return f()+x.value;}const write=():number=>{b.value=2;return 1;};print(apply(b,write));',/E4207/],
 ['sharedBorrowCallback',box+'let b=new Box();function apply(x:constRef<Box>,f:()=>number):number{return f()+x.value;}const write=():number=>{b.value=2;return 1;};print(apply(b,write));',/E4207/],
 ['nestedBorrowCallback',box+'let b=new Box();function apply(x:ref<Box>,f:()=>number):number{return f()+x.value;}function outer(x:ref<Box>,f:()=>number):number{return apply(x,f);}const write=():number=>{b.value=2;return 1;};print(outer(b,write));',/E4207/],
 ['hiddenRead','const read=():number=>n;const f=read;print(f());let n=1;',/E4001/],
 ['factoryRead','function make():()=>number{return ():number=>n;}const f=make();print(f());let n=1;',/E4001/],
 ['recursiveGlobalMove',box+'let p:ptr<Box> = new Box();function f(n:number):void{if(n==0){const q=move(p);return;}f(n-1);}f(2);print(p.value);',/E4102|E4103/],
 ['recursiveOpaque','function apply(f:()=>number,n:number):number{if(n==0)return f();return apply(f,n-1);}',/E4104/],
];
for(const[name,source,pattern]of effectInvalid)test(`native effects rejects ${name}`,()=>error(source,pattern));
function effect(g:any,name:string){const s=g.effects.find((s:any)=>g.binding.files[s.module].nodes[s.node].name===name);assert.ok(s,`missing summary ${name}`);return s;}
function names(g:any,ids:number[]){return ids.map(i=>g.binding.symbols[i].name);}
test('native effects exposes direct and transitive symbol effects',()=>{
 const g=check('let n=1;function write():void{n=2;}function outer():void{write();}outer();');
 assert.ok(names(g,effect(g,'write').writes).includes('n'));assert.ok(names(g,effect(g,'outer').writes).includes('n'));
});
test('native effects distinguishes invoked, retained and returned callback parameters',()=>{
 const g=check('let saved:()=>number=():number=>1;function invoke(cb:()=>number):number{return cb();}function keep(cb:()=>number):void{saved=cb;}function identity(cb:()=>number):()=>number{return cb;}');
 assert.deepEqual(names(g,effect(g,'invoke').invokes),['cb']);assert.deepEqual(effect(g,'invoke').retains,[]);
 assert.ok(names(g,effect(g,'keep').retains).includes('cb'));assert.ok(names(g,effect(g,'identity').returned).includes('cb'));
});
test('native effects marks both members of a recursive component',()=>{const g=check('function a(n:number):number{if(n==0)return 0;return b(n-1);}function b(n:number):number{if(n==0)return 0;return a(n-1);}');assert.equal(effect(g,'a').recursive,true);assert.equal(effect(g,'b').recursive,true);});
test('native effects keeps callback borrow obligations',()=>{const g=check(box+'function apply(b:constRef<Box>,cb:()=>number):number{return cb()+b.value;}');const s=effect(g,'apply');assert.ok(s.borrows.some((b:any)=>g.binding.symbols[b.root].name==='b'&&b.mode==='constRef'));});
test('native effects preserves aliases and origin files across modules',()=>{
 const g=error('import {write as f} from "./barrel";let n=f();',/E4001/,{'barrel.ets':'export {write} from "./lib";','lib.ets':'export function write():number{return value;}export const early=write();let value=1;'});assert.ok(g.diagnostics.some((d:any)=>d.file.endsWith('/lib.ets')));
});
test('native effects summaries repeat unchanged across process/cache reuse',()=>{const f=fixture('function apply(cb:()=>number):number{return cb();}print(apply(():number=>1));');assert.deepEqual(run(f),run(f));});
test('native effects propagates borrow obligations through a wrapper',()=>{
 const g=check(box+'function inner(b:constRef<Box>,cb:()=>number):number{return cb()+b.value;}function outer(b:constRef<Box>,cb:()=>number):number{return inner(b,cb);}');
 const s=effect(g,'outer');assert.ok(s.borrows.some((b:any)=>g.binding.symbols[b.root].name==='b'&&g.binding.symbols[b.callback].name==='cb'));
});
test('native effects propagates callback obligations under a wrapper local loan',()=>{
 const g=check('let n=1;function inner(cb:()=>number):number{return cb();}function outer(cb:()=>number):number{const r=constRef(n);const value=inner(cb);return value+r;}');
 const s=effect(g,'outer');assert.ok(s.borrows.some((b:any)=>g.binding.symbols[b.root].name==='n'));
});
test('native effects keeps transitive callback invocation symbolic',()=>{
 const g=check('function inner(cb:()=>number):number{return cb();}function outer(cb:()=>number):number{return inner(cb);}');assert.deepEqual(names(g,effect(g,'outer').invokes),['cb']);
});
test('native effects rejects a recursive wrapper around a symbolic callback',()=>error('function inner(cb:()=>number):number{return cb();}function outer(cb:()=>number,n:number):number{if(n==0)return inner(cb);return outer(cb,n-1);}',/E4104/));
test('native effects composes summaries beyond the precise-call expansion limit',()=>{
 const source=Array.from({length:80},(_,i)=>`function f${i}():number{return ${i===79?'1':`f${i+1}()`};}`).join('');const g=check(source+'print(f0());');assert.equal(effect(g,'f0').unknown,false);
});
test('native effects resolves imported callback aliases',()=>check('import {reader as f} from "./barrel";print(f());',{'barrel.ets':'export {reader} from "./lib";','lib.ets':'export const reader=():number=>1;'}));
test('native effects joins alternative ownership effects conservatively',()=>error(box+'let p:ptr<Box> = new Box();const a=():number=>1;const b=():number=>{const q=move(p);return q.value;};const f=true?a:b;print(f());print(p.value);',/E4103|E4102/));

// Native numeric coverage: values must be checked in the C++ frontend, not
// accepted merely because the lexer retained an opaque raw token.
for(const [name,source] of Object.entries({
 hex:'const a:u8=0xff;const b:i16=-0x8000;',
 binary:'const a:u8=0b11111111;',
 octal:'const a:u16=0o177777;',
 separators:'const a:u32=4_294_967_295;',
 fractions:'const a:f32=1.5;const b:f64=2.25;const c:i16=2.0;',
}))test(`native numeric accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 hexOverflow:'const a:u8=0x100;',
 negativeUnsigned:'const a:u16=-0o1;',
 fractionalInteger:'const a:i32=1.5;',
 badSeparator:'const a=1__0;',
 trailingSeparator:'const a=1_;',
 prefixSeparator:'const a=0x_ff;',
 missingDigits:'const a=0x;',
 nonfinite:`const a:f64=${'9'.repeat(400)};`,
 untypedNonfinite:`const a=${'9'.repeat(400)};`,
 f32Overflow:`const a:f32=${'9'.repeat(40)};`,
 floatBits:'let a:f32=1.5;print(a&1);',
 floatComplement:'let a:f64=1.5;print(~a);',
}))test(`native numeric rejects ${name}`,()=>error(source,/numérico|rango|enteros/));
for(const [left,right,expected] of [
 ['i8','i16','i32'],['i16','u32','u32'],['u32','i8','u32'],
 ['f32','i32','f32'],['i32','f64','f64'],['f32','number','number'],
] as const)test(`native numeric promotes ${left} plus ${right}`,()=>{
 const g=check(`let a:${left}=1;let b:${right}=2;const c=a+b;`);
 assert.deepEqual(types(g,'BinaryExpression'),[expected]);
});
test('native numeric promotes shift from left operand',()=>{
 const g=check('let a:i8=1;let b:u32=2;const c=a<<b;');
 assert.deepEqual(types(g,'BinaryExpression'),['i32']);
});
test('native numeric promotes unary narrow integer',()=>{
 const g=check('let a:u8=1;const b=-a;');
 assert.deepEqual(types(g,'UnaryExpression'),['i32']);
});

test('native satisfies preserves the expression type instead of the checked union',()=>{
 const g=check('const n=1;const x=n satisfies number|string;print(x+1);');
 assert.deepEqual(types(g,'SatisfiesExpression'),['number']);
});
test('native satisfies preserves concrete numeric type',()=>{
 const g=check('const n:i8=1;const x=n satisfies number;');
 assert.deepEqual(types(g,'SatisfiesExpression'),['i8']);
});
test('native satisfies still rejects incompatible operands',()=>error('const x=1 satisfies string;',/incompatible/));
test('native numeric preserves legacy number shift result',()=>{
 const g=check('let a:i8=1;const c=a<<2;');
 assert.deepEqual(types(g,'BinaryExpression'),['number']);
});

for(const [target,raw,expected] of [
 ['u64','18446744073709551615','18446744073709551615'],
 ['i64','9223372036854775807','9223372036854775807'],
 ['i64','-9223372036854775808','-9223372036854775808'],
 ['u64','0xffff_ffff_ffff_ffff','18446744073709551615'],
 ['i64','-0x8000000000000000','-9223372036854775808'],
 ['u64','0o1777777777777777777777','18446744073709551615'],
 ['u64','0b'+'1'.repeat(64),'18446744073709551615'],
 ['u64','9_007_199_254_740_993','9007199254740993'],
 ['u64','-0','0'],
] as const)test(`native exact64 ${target} ${raw}`,()=>{
 const g=check(`const x:${target}=${raw};print(x);`);
 assert.ok(g.files[0].exactIntegers.includes(expected));
});
for(const [target,raw] of [
 ['u64','18446744073709551616'],['i64','9223372036854775808'],
 ['i64','-9223372036854775809'],['u64','-1'],['i64','0xffffffffffffffff'],
 ['u64','0x10000000000000000'],['u64','1.5'],
] as const)test(`native exact64 rejects ${target} ${raw}`,()=>error(`const x:${target}=${raw};`,/rango/));
for(const [name,source,pattern] of [
 ['keyofValor','interface U{a:number;b:string}const k:keyof U="c";',/no pertenece/],
 ['keyofPrimitivo','type K=keyof number;const k:K="a";',/keyof requiere/],
 ['indiceSinCampo','interface U{a:number}type X=U["z"];const x:X=1;',/no tiene la clave/],
 ['indiceArray','type X=number[][string];const x:X=1;',/no tiene la clave/],
] as const)test(`checker: keyof y acceso por índice (#224, #225) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['readonly','interface U{a:number}let r:Readonly<U>={a:1};r.a=2;',/es inmutable \(readonly\)/],
 ['excludeTodo','type L="a"|"b";const x:Exclude<L,string>="a";',/no deja ningún tipo/],
 ['excludeValor','type L="a"|"b";const x:Exclude<L,"a">="a";',/no pertenece/],
 ['returnNoFuncion','const x:ReturnType<number>=1;',/requiere el tipo de una función/],
] as const)test(`checker: tipos de utilidad (#229) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['rama','type E<T> =T extends string?"si":"no";const x:E<number>="si";',/no pertenece/],
 ['soloNever','type N<T> =T extends string?never:never;const x:N<string>="a";',/da never/],
] as const)test(`checker: tipos condicionales e infer (#227, #228) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['readonly','interface U{a:number}type R<T> ={readonly [K in keyof T]:T[K]};let r:R<U> ={a:1};r.a=2;',/es inmutable \(readonly\)/],
 ['campoQueFalta','interface U{a:number;b:string}type B<T> ={[K in keyof T]:boolean};const x:B<U> ={a:true};',/falta|Falta/],
 ['tipoCampo','interface U{a:number}type B<T> ={[K in keyof T]:boolean};const x:B<U> ={a:1};',/E3001|incompatible|no pertenece/],
] as const)test(`checker: mapped types (#226) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['valor','type E=`on${"a"|"b"}`;const e:E="onc";',/no pertenece/],
 ['getter','type G<K extends string> =`get${Capitalize<K>}`;const g:G<"x">="getx";',/no pertenece/],
 ['parte','interface U{a:number}type T=`x${U}`;const t:T="x";',/solo admite string, number, boolean/],
 ['muchas','type D=0|1|2|3|4|5|6|7|8|9;type T=`${D}${D}${D}`;const t:T="1";',/más de 256/],
] as const)test(`checker: template literal types (#230) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['sinEstrechar','function e(x:string|number):x is string{return typeof x=="string";}function f(v:string|number):number{return v.length;}',/length|no existe|no tiene/],
 ['retorno','function e(x:string|number):x is string{return 1;}',/boolean|E3001|incompatible/],
] as const)test(`checker: type predicates (#231) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['readonly','const cfg={modo:"dev"} as const;cfg.modo="dev";',/es inmutable \(readonly\)/],
 ['literal','const cfg={modo:"dev"} as const;const m:"prod"=cfg.modo;',/no pertenece|E3001|incompatible/],
] as const)test(`checker: as const (#234) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['termina','function f(): never { print(1); }',/no puede terminar/],
 ['retorno','function f(): never { return; }',/no puede hacer return/],
 ['noExhaustivo','function c(x: never): never { while (true) {} } function f(v: number | string): number { if (typeof v == "number") return v; return c(v); }',/E3008: Argumento 1 de 'c' \('x'\): se esperaba 'never'/],
 ['valor','const x: never = 1;',/E3001|incompatible|no encaja|Tipo/],
] as const)test(`checker: never (#236) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['mezcla','const x = 1n + 2;',/No se mezclan bigint y number/],
 ['bitwise','const x = 1n & 2n;',/no está soportado sobre bigint/],
 ['masUnario','const x = +1n;',/no se aplica a un bigint/],
 ['argumento','const x = BigInt(true);',/acepta number, string o bigint/],
] as const)test(`checker: bigint (#237) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['vistaImplicita','let b = new ArrayBuffer(4); const v = new Uint8Array(b);',/toma prestado el buffer de forma explícita/],
 ['dataViewPropio','const d = new DataView(4);',/DataView solo es una vista/],
 ['vistaRetornada','function f(b: ref<ArrayBuffer>): ref<Uint8Array> { return new Uint8Array(ref(b)); }',/E4203|préstamo/],
 ['vistaConst','function f(): void { let b = new ArrayBuffer(4); const v = new Uint8Array(constRef(b)); v[0] = 1; }',/readonly|inmutable|E4300|constRef/],
 ['dataViewValor','function f(d: DataView): void {}',/solo existe como préstamo/],
 ['subarray','const a = new Uint8Array(4); const s = a.subarray(1);',/no existe en Uint8Array/],
 ['reasigna','function f(): void { let b = new ArrayBuffer(4); const v = new Uint8Array(ref(b)); b = new ArrayBuffer(2); v[0] = 1; }',/E4207/],
] as const)test(`checker: bytes (#241) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['constRcEscribe','class N { v: number = 0; } let a: const N^ = new N(); a.v = 1;',/E4300|readonly|inmutable/],
 ['constRcARef','class N { v: number = 0; } function f(n: ref<N>): void {} const a: const N^ = new N(); f(a);',/E3001|E3008|readonly|Ninguna|incompatible/],
 ['valorARc','class N { v: number = 0; } const n = new N(); const a: N^ = n;',/E3001/],
 ['constRcARc','class N { v: number = 0; } const a: const N^ = new N(); const b: N^ = a;',/E3001/],
] as const)test(`checker: rc (#243) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['miembro','class N { v: number = 0; } const a: N^ = new N(); const w: N~ = a; print(w.v);',/no existe en weak/],
 ['desdeValor','class N { v: number = 0; } const n = new N(); const w: N~ = n;',/E3001/],
 ['desdeConstRc','class N { v: number = 0; } const a: const N^ = new N(); const w: N~ = a;',/E3001/],
] as const)test(`checker: weak (#244) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['size','class N { v: number = 0; } const m = new WeakMap<N, number>(); print(m.size);',/no se puede recorrer/],
 ['clavePrimitiva','const m = new WeakMap<string, number>();',/tiene que ser una clase/],
 ['claveValor','class N { v: number = 0; } const m = new WeakMap<N, number>(); const n = new N(); m.set(n, 1);',/E3001|Ninguna|incompatible/],
 ['weakRefValor','class N { v: number = 0; } const n = new N(); const w = new WeakRef(n);',/solo apunta a un rc/],
] as const)test(`checker: colecciones débiles (#239) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['sinComprobar','class N { v: number = 0; } let p: N*? = new N(); print(p.v);',/Optional|undefined|no existe|E3/],
] as const)test(`checker: T*? y take() (#246) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['valorResto','interface P { total: number; [k: string]: number } const p: P = { total: 1, x: "a" };',/E3001/],
 ['faltaFijo','interface P { total: number; [k: string]: number } const p: P = { x: 1 };',/Falta el campo 'total'/],
 ['claveResto','interface P { total: number; [k: string]: number } const p: P = { total: 1 }; const v = p[1];',/E3001/],
] as const)test(`checker: index signature con campos fijos (#232) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['restoTipo','const f: [string, ...number[]] = ["a", 1, "b"];',/E3001/],
 ['faltaFijo','const f: [string, boolean, ...number[]] = ["a"];',/faltan elementos fijos/],
 ['indiceVariable','const f: [string, ...number[]] = ["a", 1]; let i = 1; const x = f[i];',/índice constante|número constante/],
 ['restoEnMedio','type T = [...number[], string];',/terminar en un resto/],
] as const)test(`checker: tuplas con resto (#233) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['spreadTipo','interface A { x: number } interface B { x: string } const a: A = { x: 1 }; const b: B = { ...a };',/E3001/],
 ['spreadPrimitivo','interface A { x: number } const a: A = { ...3, x: 1 };',/Solo se puede expandir un objeto/],
 ['spreadFalta','interface A { x: number } interface B { x: number; y: number } const a: A = { x: 1 }; const b: B = { ...a };',/Falta el campo 'y'/],
] as const)test(`checker: object spread (#409) rechaza ${name}`,()=>error(source,pattern));
// Mensajes de error de llamadas y miembros (E3007/E3008, sugerencias, tipos de literales).
test('checker: aridad incorrecta dice cuántos argumentos y la firma',()=>{
 error('function f(x: number, y?: number): number { return x; } const v = f();',/E3007: .*'f': esperados de 1 a 2, recibidos 0\nnota: firma: f\(x: number, y\?: number\): number/);
 error('function f(x: number): number { return x; } const v = f(1, 2);',/E3007: .*'f': esperados 1, recibidos 2/);
});
test('checker: un argumento que no encaja se señala en el argumento y dice el parámetro',()=>{
 const source='function g(a: number, b: string): void {} g(1, 2);';
 const result=error(source,/E3008: Argumento 2 de 'g' \('b'\): se esperaba 'string' y se encontró 'number'/);
 const found=result.diagnostics.find((d:any)=>d.phase==="checker"&&d.code==="E3008");
 assert.equal(found.offset,source.lastIndexOf('2'),'el error cae en el argumento, no en la llamada');
});
test('checker: con varias sobrecargas lista las firmas',()=>{
 error('function f(x: number): number; function f(x: string): string; function f(x: number | string): number | string { return x; } const v = f(true);',/Ninguna firma compatible[^]*firmas disponibles: f\(x: number\): number \| f\(x: string\): string/);
});
test('checker: miembro desconocido de array/string/Map sugiere el cercano',()=>{
 error('const a: number[] = [1]; a.pusj(2);',/no declara el miembro 'pusj'\nayuda: ¿querías decir 'push'\?/);
 error('const s: string = "x"; s.toUpperCas();',/¿querías decir 'toUpperCase'\?/);
 error('const m = new Map<string, number>(); m.hass("a");',/¿querías decir 'has'\?/);
});
test('checker: los tipos de literal de objeto se muestran como { campo: tipo }',()=>{
 const g=error('const o = { x: 1 }; const v = o.y;',/no declara el miembro 'y'/);
 assert.ok(!g.diagnostics.some((d:any)=>/__Lit/.test(d.message)),JSON.stringify(g.diagnostics));
 error('const o = { x: 1 }; const s: string = o;',/se esperaba 'string' y se encontró '\{ x: number \}'/);
});
test('checker: llamar a algo que no es una función (#410)',()=>error('const xs = [1, 2]; const v = xs[0](1);',/no es una función/));
for(const [name,source,pattern] of [
 ['sinFirma','function f(x: number): number; function f(x: number | string): number | string { return x; } const v = f("a");',/E3008: Argumento 1 de 'f' \('x'\): se esperaba 'number'/],
 ['dosCuerpos','function f(x: number): number; function f(x: number): number { return x; } function f(x: string): string { return x; } const v = f(1);',/una sola implementación/],
] as const)test(`checker: sobrecargas TS (#411) rechaza ${name}`,()=>error(source,pattern));
test('checker: rc (#243) comparte, muta y se guarda en campos',()=>check('class N { v: number = 0; } class G { hijo: N^; constructor(h: N^) { this.hijo = h; } } const a: N^ = new N(); const b: rc<N> = a; b.v = 2; const g = new G(a); const c: const N^ = g.hijo; print(c.v + a.v);'));
test('checker: bytes (#241) acepta vistas y typed arrays propios',()=>check('function main(): void { let b = new ArrayBuffer(8); const v = new Uint8Array(ref(b), 0, 4); v[0] = 1; const d = new DataView(ref(b)); d.setInt32(4, -1, true); const n: number = d.getInt32(4, true) + v[0]; const f = new Float32Array([1, 2]); f.fill(0); print(n + f.length + d.byteLength); } main();'));
for(const [name,source,pattern] of [
 ['push','function f(xs: readonly number[]): void { xs.push(1); }',/E4300: destino readonly/],
 ['indice','function f(xs: ReadonlyArray<number>): void { xs[0] = 1; }',/E4300: destino readonly/],
 ['mapSet','function f(m: ReadonlyMap<string, number>): void { m.set("a", 1); }',/E4300: destino readonly/],
 ['setAdd','function f(s: ReadonlySet<number>): void { s.add(1); }',/E4300: destino readonly/],
 ['aMutable','const a: readonly number[] = [1]; const b: number[] = a;',/Tipos incompatibles/],
] as const)test(`checker: colecciones readonly (#238) rechaza ${name}`,()=>error(source,pattern));
for(const [name,source,pattern] of [
 ['tipo','function* g(): Generator<number> { yield "a"; }',/Tipos incompatibles|no pertenece|E3001/],
 ['retorno','function* g(): number { yield 1; }',/tiene que devolver Generator<T>/],
 ['prestado','function* g(xs: constRef<number[]>): Generator<number> { yield xs[0]; }',/E4204: un generador/],
 ['valorReturn','function* g(): Generator<number, number, void> { yield 1; }',/solo admite R = void/],
 ['delegaTipo','function* a(): Generator<string> { yield "x"; } function* g(): Generator<number> { yield* a(); }',/E3001/],
 ['delegaNoIterable','function* g(): Generator<number> { yield* 3; }',/necesita un Generator<T> o un array/],
 ['asyncRetorno','async function* g(): Generator<number> { yield 1; }',/AsyncGenerator<T>/],
 ['nextSinN','function* g(): Generator<number> { yield 1; } const r = g().next(3);',/next\(v\) necesita/],
 ['nextTipo','function* g(): Generator<number, void, string> { yield 1; } const r = g().next(3);',/E3001|Ninguna|incompatible/],
 ['yieldValorSinN','function* g(): Generator<number> { const v: number = yield 1; }',/E3001/],
 ['asyncSinAwait','async function* g(): AsyncGenerator<number> { yield 1; } function f(): void { for (const x of g()) print(x); }',/for await/],
] as const)test(`checker: generadores (#240) rechaza ${name}`,()=>error(source,pattern));
test('native exact64 arithmetic and mixed comparisons preserve types',()=>{
 const g=check('let a:i64=9007199254740993;let b:u64=2;const x=a+b;const y=1+a;const z=a<9007199254740994;');
 assert.deepEqual(types(g,'BinaryExpression'),['u64','i64','boolean']);
 assert.ok(g.files[0].exactIntegers.includes('9007199254740994'));
});
test('native exact64 checks literal returns and defaults',()=>{
 const g=check('function f(x:u64=18446744073709551615):i64{return -9223372036854775808;}f();');
 assert.ok(g.files[0].exactIntegers.includes('-9223372036854775808'));
});
test('native exact64 rejects overflowing return literal',()=>error('function f():u64{return 18446744073709551616;}',/rango/));
test('native exact64 publishes instantiated call conversions',()=>{
 const g=check('function id<T>(x:T):T{return x;}const x=id<u64>(9007199254740993);');
 assert.ok(g.files[0].exactIntegers.includes('9007199254740993'));
 // #272: con <u64> explícito el literal ya se tipa como u64 (sin conversión).
 assert.ok(g.files[0].types.includes('u64')||g.files[0].conversions.includes('u64'));
});
test('native numeric rejects narrow integer overflow in returns',()=>error('function f():i8{return 128;}',/rango/));

for(const [name,source] of Object.entries({
 primitive:'const a:u8[2]=[1,255];print(a.length);print(a[0]);',
 constant:'const N=2;const a:number[N]=[1,2];',
 aliasConstant:'const N=2;const M=N;const a:number[M]=[1,2];',
 aliasType:'type Pair=number[2];const a:Pair=[1,2];',
 nested:'const a:number[2][2]=[[1,2],[3,4]];print(a[0][1]);',
 genericElement:'function first<T>(x:T[2]):T{return x[0];}',
 exact64:'const a:u64[2]=[9007199254740993,18446744073709551615];',
 function:'function f(a:number[2]):number[2]{return a;}const b=f([1,2]);',
}))test(`native fixed arrays accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 length:'const a:number[2]=[1];',
 fractional:'const a:number[1.5]=[1];',
 zero:'const a:number[0]=[];',
 mutableSize:'let N=2;const a:number[N]=[1,2];',
 tooLarge:'const a:number[4294967296]=[1];',
 upperBound:'const a:number[2]=[1,2];print(a[0x2]);',
 lowerBound:'const a:number[2]=[1,2];print(a[-1]);',
 fractionalIndex:'const a:number[2]=[1,2];print(a[0.5]);',
 elementRange:'const a:u8[2]=[1,256];',
 borrowedElement:'class C{}function f(c:ref<C>):void{const a:ref<C>[1]=[c];}',
 ownersRemainChecked:'class C{}let p:ptr<C> = new C();const a:ptr<C>[1]=[p];',
}))test(`native fixed arrays rejects ${name}`,()=>run(fixture(source),1));
test('native fixed arrays preserve exact integer element metadata',()=>{
 const g=check('const a:u64[1]=[18446744073709551615];');
 assert.ok(g.files[0].exactIntegers.includes('18446744073709551615'));
});

for(const [name,source] of Object.entries({
 array:'const a=[1,2];for(const x of a){print(x);}',
 index:'const a=[1,2];for(const i in a){print(a[i]);}',
 string:'for(const c of "hello"){print(c);}',
 fixed:'const a:i16[2]=[1,2];for(const x of a){const y:i16=x;}',
 nested:'const a=[1,2];for(const x of a){for(const i in a){if(i==0)continue;break;}}',
 copy:'class C{n:number=1;}const a=[new C()];for(let c of a){c.n=2;}',
}))test(`native iteration accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 nonIterable:'for(const x of 1){}',
 mismatchedBinding:'for(const x:string of [1,2]){}',
 outsideScope:'for(const x of [1]){}print(x);',
 mutation:'let a=[1,2];for(const x of a){a.push(x);}',
 indirectMutation:'let a=[1,2];function f():void{a.push(3);}for(const x of a){f();}',
 maybeMoved:box+'let p:ptr<Box> = new Box();for(const x of [1]){const q=move(p);}print(p.value);',
 repeatedMove:box+'let p:ptr<Box> = new Box();for(const x of [1,2]){const q=move(p);}',
}))test(`native iteration rejects ${name}`,()=>run(fixture(source),1));
test('native iteration binding has resolved element type',()=>{
 const g=check('for(const x of ["a","b"]){print(x);}');
 const sid=g.binding.symbols.findIndex((s:any)=>s.name==='x');assert.equal(g.symbolTypes[sid],'string');
});

for(const [name,source] of Object.entries({
 array:'const [a,b]=[1,2];print(a+b);',
 object:'interface I{x:number;}const i:I={x:1};const {x:y}=i;print(y);',
 tuple:'const [a,b]=[1,"s"];print(a);print(b);',
 mutable:'let [a,b]=[1,2];a=3;b=4;',
 typed:'const [a:u8,b:u8]:u8[]=[1,255];',
 defaults:'const [a:number=1]=[];print(a);',
 inferredDefault:'const [a=1]=[];print(a);',
 earlierDefault:'const [a:number=1,b:number=a]=[];print(b);',
 class:'class C{x:number=1;}const c=new C();const {x:y}=c;print(y);',
 localReader:'function f():()=>number{const [x]=[1];return ():number=>x;}',
 empty:'const []:number[]=[1,2];',
}))test(`native destructuring accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 constBinding:'const [a]=[1];a=2;',
 incompatibleBinding:'const [a:string]=[1];',
 badDefault:'const [a:number="s"]=[];',
 noMember:'class C{x:number=1;}const c=new C();const {y}=c;',
 noArray:'const [a]=1;',
 tdz:'print(a);const [a]=[1];',
 laterDefault:'const [a:number=b,b:number=1]=[];',
}))test(`native destructuring rejects ${name}`,()=>run(fixture(source),1));
test('native destructuring publishes types for each binding',()=>{
 const g=check('const [a,b]=[1,"s"];');
 for(const [name,type] of [['a','number'],['b','string']]){const sid=g.binding.symbols.findIndex((s:any)=>s.name===name);assert.equal(g.symbolTypes[sid],type);}
});

for(const [name,source] of Object.entries({
 basic:'enum Color{Red,Green}const c:Color=Color.Green;print(c);',
 string:'enum Color{Red="red",Green="green"}const c:Color=Color.Red;const s:string=c;',
 numericConversion:'enum E{A=1,B=2}const n:number=E.A;',
 boundary:'enum E{A=2147483647}const c:E=E.A;',
 usingScalar:'using x=1;print(x);',
 usingOwner:box+'using p:ptr<Box> = new Box();print(p.value);',
 usingTransfer:box+'let p:ptr<Box> = new Box();using q=move(p);print(q.value);',
}))test(`native enums and using accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 enumOverflow:'enum E{A=2147483648}',
 enumImplicitOverflow:'enum E{A=2147483647,B}',
 enumFraction:'enum E{A=1.5}',
 enumHomonyms:'enum A{X}enum B{X}const n:A=B.X;',
 enumMissing:'enum E{A}const n=E.B;',
 enumWrite:'enum E{A}E.A=2;',
 usingImmutable:'using x=1;x=2;',
 usingCopy:box+'let p:ptr<Box> = new Box();using q=p;',
 usingMoved:box+'let p:ptr<Box> = new Box();using q=move(p);print(p.value);',
}))test(`native enums and using reject ${name}`,()=>run(fixture(source),1));
test('native enum identity survives import aliases',()=>check('import {E as F} from "./lib";const x:F=F.A;',{'lib.ets':'export enum E{A=2}'}));

for(const [name,source] of Object.entries({
 numeric:'function f(n:number):number{switch(n){case 0:return 1;default:return 2;}}',
 string:'function f(s:string):number{switch(s){case "x":return 1;default:return 2;}}',
 defaultFirst:'function f(n:number):number{switch(n){default:print(n);case 1:return 2;}}',
 fallthrough:'function f(n:number):number{switch(n){case 0:case 1:return 2;default:return 3;}}',
 loopContinue:'for(let i=0;i<3;i+=1){switch(i){case 0:continue;default:break;}print(i);}',
 enum:'enum E{A,B}function f(e:E):number{switch(e){case E.A:return 1;default:return 0;}}',
 nested:'switch(1){case 1:switch(2){case 2:break;default:break;}break;default:break;}',
 namedCapture:'function f():number{const n=1;function g():number{return n;}return g();}',
 namedMutable:'function f():number{let n=1;function g():number{n+=1;return n;}return g();}',
 namedReaderReturn:'function f():()=>number{const n=1;function g():number{return n;}return g;}',
}))test(`native switch and nested captures accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 missingReturn:'function f(n:number):number{switch(n){case 0:return 1;}}',
 breakNoReturn:'function f(n:number):number{switch(n){case 0:break;default:return 2;}}',
 duplicate:'switch(1){case 1:break;case 0x1:break;}',
 duplicateAlias:'const n=1;switch(1){case n:break;case 1:break;}',
 wrongLabel:'switch(1){case "x":break;}',
 dynamicLabel:'let n=1;switch(1){case n:break;}',
 continueOutside:'switch(1){case 1:continue;}',
 functionBoundary:'switch(1){case 1:function f():void{break;}break;}',
 maybeMove:box+'let p:ptr<Box> = new Box();switch(1){case 1:{const q=move(p);break;}default:break;}print(p.value);',
 fallthroughMove:box+'let p:ptr<Box> = new Box();switch(1){case 1:{const q=move(p);}case 2:print(p.value);break;default:break;}',
}))test(`native switch and nested captures reject ${name}`,()=>run(fixture(source),1));
test('native switch exposes canonical labels for later consumers',()=>{
 const g=check('switch(1){case 0x1:break;default:break;}');assert.ok(g.files[0].caseValues.includes('number:1'));
});

for(const [name,source] of Object.entries({
 alias:'type List<T> = T[];const a:List<number> =[1,2];',
 nestedAlias:'type A<T> = T[];type B<U> = A<U>;const a:B<string> =["a"];',
 aliasDefault:'type A<T=number> = T[];const a:A=[1,2];',
 class:'class Box<T>{constructor(public value:T){}}const b=new Box<number>(1);print(b.value);',
 inferredClass:'class Box<T>{constructor(public value:T){}}const b=new Box(1);print(b.value);',
 contextualClass:'class Box<T>{constructor(public value:T){}}const b:Box<u64> = new Box(9007199254740993);',
 classMethod:'class Box<T>{constructor(public value:T){}get():T{return this.value;}}const b=new Box<string>("s");const s:string=b.get();',
 classDefault:'class Box<T=number>{constructor(public value:T){}}const b=new Box(1);',
 constraint:'function id<T extends number>(x:T):T{return x;}const a=id(1);',
 functionDefault:'function f<T=number>():T[]{const a:T[]=[];return a;}const x=f();',
 dependentDefault:'function f<T,U=T>(x:T,y:U):U{return y;}const x=f<number>(1,2);',
}))test(`native generic instances accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 classMismatch:'class Box<T>{constructor(public value:T){}}const a:Box<number> = new Box<string>("s");',
 constraint:'function id<T extends number>(x:T):T{return x;}id("s");',
 aliasConstraint:'type A<T extends number> = T[];const x:A<string> =["s"];',
 missingAliasArgument:'type A<T> = T[];const x:A=[];',
 tooManyArguments:'type A<T> = T[];const x:A<number,string> =[1];',
 wrongConstructor:'class Box<T>{constructor(public value:T){}}const b=new Box<number>("s");',
 memberMismatch:'class Box<T>{constructor(public value:T){}}const b=new Box<number>(1);const s:string=b.value;',
 ownershipRemainsChecked:box+'class Holder<T>{constructor(public value:T){}}let p:ptr<Box> = new Box();const h=new Holder<ptr<Box>>(move(p));const copy=h;',
}))test(`native generic instances reject ${name}`,()=>run(fixture(source),1));
test('native generic class field has concrete instantiated type',()=>{
 const g=check('class Box<T>{constructor(public value:T){}}const b=new Box<number>(1);const n=b.value;');
 const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.equal(g.symbolTypes[sid],'number');
});

for(const [name,source] of Object.entries({
 classShape:'interface I{x:number;}class C{x:number=1;}const i:I=new C();',
 interfaceShape:'interface I{x:number;}interface J{x:number;y:string;}const j:J={x:1,y:"s"};const i:I=j;',
 optionalShape:'interface I{x:number;y?:string;}class C{x:number=1;}const i:I=new C();',
 intersection:'interface A{x:number;}interface B{y:string;}const a:A&B={x:1,y:"s"};print(a.x);print(a.y);',
 intersectionClass:'interface A{x:number;}interface B{y:string;}class C{x:number=1;y:string="s";}const a:A&B=new C();',
 methodShape:'interface I{get(x:number):number;}class C{get(x:number):number{return x;}}const i:I=new C();',
 constrainedShape:'interface I{x:number;}function read<T extends I>(x:T):number{return x.x;}class C{x:number=1;}print(read(new C()));',
 callableNumeric:'const f:(x:number)=>number=(x:i32):i32=>x;',
}))test(`native structural types accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 missing:'interface I{x:number;}class C{y:number=1;}const i:I=new C();',
 private:'interface I{x:number;}class C{private x:number=1;}const i:I=new C();',
 incompatible:'interface I{x:number;}class C{x:string="s";}const i:I=new C();',
 intersectionMissing:'interface A{x:number;}interface B{y:string;}const a:A&B={x:1};',
 intersectionWrong:'interface A{x:number;}interface B{y:string;}const a:A&B={x:1,y:2};',
 callableWrong:'const f:(x:string)=>number=(x:number):number=>x;',
}))test(`native structural types reject ${name}`,()=>run(fixture(source),1));

for(const [name,source] of Object.entries({
 optional:'const o:Optional<number> = optionalSome(1);print(optionalValueOr(o,0));',
 none:'const o:Optional<number> = optionalNone();print(o.isPresent());',
 nullish:'const o:Optional<number> = optionalSome(1);print(o??0);',
 contextualNullish:'const n:number=optionalNone()??1;',
 exact:'const o:Optional<u64> = optionalSome(18446744073709551615);',
 result:'const r:Result<number> = ok(1);print(r.isOk());',
 resultAlias:'const r:Result<number,string> = resultOk(1);print(resultValueOr(r,0));',
 failure:'const r:Result<number> = err("bad");print(r.error());',
 optionalChain:box+'const b:Optional<Box> = optionalSome(new Box());const n=b?.value??0;',
 optionalChainField:'interface O{a?:string;p?:P;}interface P{x?:number;}function f(o?:O):string{return o?.a??"";}function g(o?:O):number{return o?.p?.x??0;}',
 optionalChainCall:'function f(m?:Map<string,string>):string{return m?.get("a")??"";}',
 nullishType:'const o=optionalSome(1);print(o??"s");',
 nullishPresent:'print(1??0);',
 callbackLocal:'function f():number{let n=0;const o=optionalSome(():number=>{n+=1;return n;});const cb=o.value();return cb();}',
}))test(`native optional/result accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 wrongPayload:'const o:Optional<number> = optionalSome("s");',
 noContext:'const o=optionalNone();',
 wrongDefault:'const o=optionalSome(1);print(optionalValueOr(o,"s"));',
 optionalArity:'const o:Optional<number,string> = optionalSome(1);',
 chainNonOptional:box+'const b=new Box();print(b?.value);',
 chainWrite:box+'let b:Optional<Box> = optionalSome(new Box());b?.value=optionalSome(2);',
 void:'const o=optionalSome(print(1));',
 exactOverflow:'const o:Optional<u64> = optionalSome(18446744073709551616);',
}))test(`native optional/result rejects ${name}`,()=>run(fixture(source),1));
test('native satisfies checks without adding a conversion to the expression',()=>{
 const g=check('const n:i8=1;const x=n satisfies number;');const f=g.files[0];const id=f.ast.nodes.findIndex((n:any)=>n.kind==='SatisfiesExpression');assert.equal(f.types[id],'i8');assert.equal(f.conversions[id],'');
});
test('native satisfies checks numeric literal range',()=>error('const x=128 satisfies i8;',/rango/));

test('native optional parameter body models absence explicitly',()=>{
 const g=check('function f(x?:number):number{return optionalValueOr(x,0);}print(f());print(f(1));');
 const sid=g.binding.symbols.findIndex((s:any)=>s.name==='x');assert.equal(g.symbolTypes[sid],'Optional<number>');assert.ok(g.files[0].conversions.includes('Optional<number>'));
});
test('native optional parameters reject unguarded scalar use',()=>run(fixture('function f(x?:number):number{return x+1;}'),1));
test('native optional parameter keeps explicit Optional unwrapped once',()=>check('function f(x?:Optional<number>):number{return x.valueOr(0);}f(optionalSome(1));'));
test('native optional generic parameter infers payload',()=>check('function f<T>(x?:T):Optional<T>{return x;}const x=f(1);'));

for(const [name,source] of Object.entries({
 globals:'print("s".length);print("abc".charAt(1));',
 arrayLength:'const a=[1,2];print(a.length);',
 math:'print(Math.sqrt(4));print(Math.max(1,2));print(Math.PI);',
 json:'import JSON, { jsonIsObject } from "estatic:json"; const r=JSON.parse<JsonValue>("{}");if(r.isOk())print(jsonIsObject(r.value()));',
 console:'console.log("x",1,true);console.warn("warning");',
 files:'import fs from "estatic:fs"; const r=fs.readFileSync("input.txt");',
 date:'const n=Date.now();print(n);',
 processStdio:'import process from "estatic:process"; process.stdout.write("out");process.stderr.write("err");process.stdin.on("data",(chunk:string):void=>print(chunk));process.stdin.on("end",():void=>{});',
     childProcess:'import child_process from "estatic:child_process"; const args:string[]=["hello"];const child=child_process.spawn("/bin/cat",args);child.stdout.on("data",(chunk:string):void=>write(chunk));child.stderr.on("data",(chunk:string):void=>writeError(chunk));child.stdin.write("payload");child.stdin.end();child.on("close",(code:number):void=>print(code));',
   processStdin:'import process from "estatic:process"; process.stdin.on("data",(chunk:string):void=>print(chunk));process.stdin.on("end",():void=>{});',
}))test(`native builtin contracts accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 retiredLength:'print(length("x"));',
 wrongMath:'print(Math.sqrt("s"));',
 wrongMathArity:'print(Math.pow(1));',
 unknownMath:'Math.notAMethod();',
 wrongJson:'const j=JSON.parseValue(1);',
 wrongFile:'import fs from "estatic:fs"; const r=fs.readFileSync(1);',
 voidPrint:'function f():void{}print(f());',
  wrongChildProcess:'import child_process from "estatic:child_process"; child_process.spawn(1,[]);',
  wrongProcessStreamCallback:'import process from "estatic:process"; process.stdin.on("data",(chunk:number):void=>{});',
 }))test(`native builtin contracts reject ${name}`,()=>run(fixture(source),1));
test("process.argv y process.argc son propiedades como en Node",()=>{const g=check('import process from "estatic:process"; const args:string[]=process.argv;const n:number=process.argc;for(let i:number=0;i<process.argc;i++)print(process.argv[i]);const user:string[]=process.argv.slice(2);print(user.length);print([1,2,3].slice(1,2).length);');assert.equal(g.diagnostics.length,0);});
for(const member of ["argv","argc"])test(`process.${member}() se rechaza: es una propiedad`,()=>error(`import process from "estatic:process"; print(process.${member}());`,/es una propiedad, no una función|no es invocable/));
test('native effects preserve external effects separately from symbol reads',()=>{
 const g=check('function inner():void{console.log("x");}function outer():void{inner();}');assert.equal(effect(g,'inner').external,true);assert.equal(effect(g,'outer').external,true);
});

for(const [name,source] of Object.entries({
 arrow:'const f=(x:number)=>{return x+1;};const n:number=f(1);',
 branches:'const f=(b:boolean)=>{if(b)return 1;return 2;};print(f(true));',
 nested:'const f=()=>{const inner=()=>{return "s";};return 1;};const n:number=f();',
 empty:'const f=()=>{};f();',
 bare:'const f=()=>{return;};f();',
 capture:'function outer():number{const n=1;const f=()=>{return n;};return f();}',
 owner:box+'const f=()=>{let p:ptr<Box> = new Box();return move(p);};const p:ptr<Box> = f();',
}))test(`native block return inference accepts ${name}`,()=>check(source));
test('native block return inference preserves the inferred signature',()=>{
 const g=check('const f=(x:number)=>{return x+1;};');assert.deepEqual(types(g,'ArrowFunctionExpression'),['(number)=>number']);
});
test('native block return inference adds undefined to incomplete return paths',()=>check('const f=(b:boolean)=>{if(b)return 1;};const n:number|undefined=f(true);'));
test('native fixed arrays distinguish tuple elements from tuple syntax',()=>check('type Pair=[number,string];const a:Pair[2]=[[1,"a"],[2,"b"]];const t:Pair=a[0];const s:string=t[1];'));
test('native dynamic arrays preserve tuple element types',()=>check('type Pair=[number,string];const a:Pair[]=[[1,"a"]];const t:Pair=a[0];const s:string=t[1];'));
test('native tuples preserve fixed array members',()=>check('const a:[number[2],string]=[[1,2],"s"];const n:number[2]=a[0];'));

for(const [name,source] of Object.entries({
 reorder:'function f(x:number,y:string):string{return y+x;}print(f(y:"s",x:1));',
 omitted:'function f(x:number=1,y:string="s"):string{return y+x;}print(f(y:"a"));',
 optional:'function f(x?:number,y:string="s"):string{return y;}print(f(y:"a"));',
 generic:'function f<T>(x:number,value:T):T{return value;}const n:string=f(value:"s",x:1);',
 method:'class C{f(x:number,y:string):string{return y+x;}}const c=new C();print(c.f(y:"s",x:1));',
 callback:'function apply(n:number,cb:()=>number):number{return cb()+n;}let n=1;print(apply(cb:():number=>{n+=1;return n;},n:2));',
 owner:box+'function take(n:number,p:ptr<Box>):number{return p.value+n;}let p:ptr<Box> = new Box();print(take(p:move(p),n:1));',
}))test(`native named arguments accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 unknown:'function f(x:number):void{}f(y:1);',
 duplicate:'function f(x:number):void{}f(x:1,x:2);',
 missing:'function f(x:number,y:number):void{}f(y:1);',
 wrongType:'function f(x:number,y:string):void{}f(y:1,x:"s");',
 positionalAfter:'function f(x:number,y:number):void{}f(y:1,2);',
 positionalDuplicate:'function f(x:number,y:number):void{}f(1,x:2);',
 overflow:'function f(x:i8,y:number):void{}f(y:1,x:128);',
 aliasBorrow:box+'function f(a:ref<Box>,b:constRef<Box>):void{}let p:ptr<Box> = new Box();f(b:constRef(p),a:ref(p));',
 movedOrder:box+'function f(x:number,p:ptr<Box>):void{}let p:ptr<Box> = new Box();f(p:move(p),x:p.value);',
}))test(`native named arguments reject ${name}`,()=>run(fixture(source),1));
test('native named arguments publish correspondence without reordering AST',()=>{
 const g=check('function f(x:number,y:string):void{}f(y:"s",x:1);');const f=g.files[0];const named=f.ast.nodes.map((n:any,i:number)=>({n,i})).filter(({n}:any)=>n.kind==='NamedArgumentExpression');assert.deepEqual(named.map(({i}:any)=>f.argumentParameters[i]),[1,0]);
});
test('native Result error payload keeps callable provenance',()=>{
 const g=check('function f():number{let n=0;const r:Result<number,()=>number> = resultErr(():number=>{n+=1;return n;});const cb=r.error();cb();return n;}print(f());');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(effect(g,'f').writes.includes(sid));
});
for(const [name,source] of Object.entries({
 rest:'function first(...xs:number[]):number{return xs[0];}print(first(1,2));',
 empty:'function count(...xs:number[]):number{return xs.length;}print(count());',
 head:'function f(head:string,...xs:number[]):number{return xs.length;}print(f("s",1,2));',
 spread:'function f(...xs:number[]):number{return xs.length;}const a=[1,2];print(f(...a));',
 interleaved:'function f(...xs:number[]):number{return xs.length;}const a=[1,2];print(f(0,...a,3,...a));',
 alias:'function f(...xs:number[]):number{return xs.length;}const g=f;print(g(1,2));',
 generic:'function f<T>(...xs:T[]):T{return xs[0];}const n:string=f("s","a");',
 genericSpread:'function f<T>(...xs:T[]):T{return xs[0];}const a=[1,2];const n:number=f(...a);',
 arraySpread:'const a=[1,2];const b=[0,...a,3];const n:number=b[1];',
 arrayMultiple:'const a=[1,2];const b=[...a,...a];',
 fixedSpread:'const a:number[2]=[1,2];const b:number[3]=[0,...a];',
}))test(`native rest/spread accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 restType:'function f(...xs:number[]):void{}f(1,"s");',
 restNotLast:'function f(...xs:number[],n:number):void{}',
 restDefault:'function f(...xs:number[]=[1]):void{}',
 restNonArray:'function f(...xs:number):void{}',
 missingHead:'function f(head:string,...xs:number[]):void{}f();',
 spreadScalar:'function f(...xs:number[]):void{}f(...1);',
 spreadFixedParams:'function f(x:number,y:number):void{}const a=[1,2];f(...a);',
 arraySpreadScalar:'const a=[...1];',
 unknownFixedSize:'const a=[1,2];const b:number[2]=[...a];',
 overflow:'function f(...xs:i8[]):void{}f(1,128);',
 restCallableNotArray:'function f(...xs:(x:number)=>number[]):void{}',
}))test(`native rest/spread rejects ${name}`,()=>run(fixture(source),1));
test('native rest callbacks retain effects when invoked by iteration',()=>{
 const g=check('type Fn=()=>number;function apply(...callbacks:Fn[]):number{let total=0;for(const cb of callbacks){total+=cb();}return total;}function run():number{let n=0;apply(():number=>{n+=1;return n;},():number=>{n+=2;return n;});return n;}print(run());');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(effect(g,'run').writes.includes(sid));
});
for(const [name,source] of Object.entries({
 map:'let m:Map<string,number> = new Map<string,number>();m.set("a",1);print(m.has("a"));print(m.size);m.delete("a");m.clear();',
 contextual:'let m:Map<string,number> = new Map();m.set("a",1);',
 set:'let s:Set<string> = new Set<string>();print(s.add("a"));print(s.has("a"));print(s.size);s.delete("a");s.clear();',
 deleteMap:'let m=new Map<string,number>();m.set("a",1);delete m["a"];',
 deleteSet:'let s=new Set<string>();s.add("a");delete s["a"];',
 deleteArray:'let a=[1,2];delete a[0];',
 forOf:'let m=new Map<string,number>();m.set("a",1);for(const entry of m){const key:string=entry[0];const value:number=entry[1];}',
 forIn:'let m=new Map<string,number>();for(const key in m){const s:string=key;}',
 forSet:'let s=new Set<string>();for(const value of s){const a:string=value;}',
 readOnly:'const s=new Set<string>();print(s.has("a"));',
}))test(`native Map/Set accepts ${name}`,()=>check(source));
test('native Map.get returns Optional<T> and never a T|void union',()=>{
  const g=check('let m=new Map<string,number>();const v: Optional<number> = m.get("a");');
  assert.deepEqual(types(g,"MemberCallExpression"),["Optional<number>"]);
});
test('native Map.get result cannot be used as a bare value',()=>{
  error('let m=new Map<string,number>();const v:number = m.get("a");',/number \| undefined/);
});
test('native diagnostics name nominal types instead of leaking internal ids',()=>{
  const g=error('class Point{v:number;constructor(v:number){this.v=v;}} function f(x:Point):number{return x.zzz;}',/El tipo 'Point' no declara el miembro 'zzz'/);
  assert.doesNotMatch(g.diagnostics.map((d:any)=>d.message).join(" "),/#\d+/);
});
test('native diagnostics name type parameters instead of leaking internal ids',()=>{
  const g=error('function f<T>(x: T): T { return x.zzz; }',/El tipo 'T' no declara el miembro 'zzz'/);
  assert.doesNotMatch(g.diagnostics.map((d:any)=>d.message).join(" "),/@\d+/);
});
test('native diagnostics name both sides of an incompatible assignment',()=>{
  error('class Punto{v:number;constructor(v:number){this.v=v;}} class Caja{v:number;constructor(v:number){this.v=v;}} function g(x:Punto):number{const y:Caja = x; return y.v;}',/se esperaba 'Caja' y se encontró 'Punto'/);
});
for(const [name,source] of Object.entries({
 key:'let m=new Map<string,number>();m.set(1,2);',
 value:'let m=new Map<string,number>();m.set("s","bad");',
 wrongDelete:'let m=new Map<string,number>();delete m[1];',
 size:'let m=new Map<string,number>();m.size=1;',
 iteratorMutation:'let m=new Map<string,number>();for(const key in m){m.set(key,1);}',
 constructor:'let m=new Map<string,number>(1);',
 classKey:box+'let m=new Map<Box,number>();',
 ownerValue:box+'let m=new Map<string,ptr<Box>>();let p:ptr<Box> = new Box();m.set("s",p);',
}))test(`native Map/Set rejects ${name}`,()=>run(fixture(source),1));
test('native readonly collection properties cannot be assigned',()=>{check('let a=[1,2];a.length=1;');error('let a:readonly number[]=[1,2];a.length=1;',/readonly/);error('let a="ab";a.length=1;',/readonly/);});
for(const [name,source] of Object.entries({
 direct:'class C{readonly x:number;constructor(){this.x=1;}}const c=new C();print(c.x);',
 branches:'class C{readonly x:number;constructor(b:boolean){if(b)this.x=1;else this.x=2;}}const c=new C(true);',
 mutable:'class C{x:number;constructor(){this.x=1;this.x=2;}}const c=new C();',
 parameter:'class C{constructor(public readonly x:number){}}const c=new C(1);',
 earlyReturn:'class C{readonly x:number;constructor(b:boolean){if(b){this.x=1;return;}this.x=2;}}const c=new C(true);',
 nestedNew:'class C{readonly x:number;constructor(){const s=new D();this.x=s.y;}}class D{readonly y:number;constructor(){this.y=1;}}const c=new C();',
 default:'class C{readonly x:number=1;constructor(){print(this.x);}}const c=new C();',
}))test(`native constructor field initialization accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 missing:'class C{readonly x:number;constructor(){}}',
 missingMutable:'class C{x:number;constructor(){}}',
 branch:'class C{readonly x:number;constructor(b:boolean){if(b)this.x=1;}}',
 duplicate:'class C{readonly x:number;constructor(){this.x=1;this.x=2;}}',
 maybeDuplicate:'class C{readonly x:number;constructor(b:boolean){if(b)this.x=1;this.x=2;}}',
 initializedDefault:'class C{readonly x:number=1;constructor(){this.x=2;}}',
 readBeforeWrite:'class C{x:number;constructor(){print(this.x);this.x=1;}}',
 compound:'class C{readonly x:number;constructor(){this.x+=1;}}',
 earlyReturn:'class C{x:number;constructor(b:boolean){if(b)return;this.x=1;}}',
 methodBeforeInit:'class C{x:number;constructor(){this.read();this.x=1;}read():number{return this.x;}}',
 otherReceiver:'class C{readonly x:number=1;constructor(other:C){other.x=2;}}',
 nestedFunction:'class C{readonly x:number;constructor(){const f=():void=>{this.x=1;};f();}}',
 parameterAssigned:'class C{constructor(public readonly x:number){this.x=2;}}',
}))test(`native constructor field initialization rejects ${name}`,()=>run(fixture(source),1));
for(const [name,source] of Object.entries({
 map:'const a=[1,2];const b:string[]=a.map((x:number):string=>numberToString(x));',
 filter:'const a=[1,2];const b:number[]=a.filter((x:number):boolean=>x>1);',
 reduce:'const a=[1,2];const n:number=a.reduce((s:number,x:number):number=>s+x, 0);',
 forEach:'const a=[1,2];a.forEach((x:number):void=>{print(x);});',
 find:'const a=[1,2];const o:Optional<number> = a.find((x:number):boolean=>x>1);',
 some:'const a=[1,2];const b:boolean=a.some((x:number):boolean=>x>1);',
 every:'const a=[1,2];const b:boolean=a.every((x:number):boolean=>x>0);',
 flatMap:'const a=[1,2];const b:number[]=a.flatMap((x:number):number[]=>[x,x]);',
 sort:'let a=[2,1];const b:number[]=a.sort((x:number,y:number):number=>x-y);',
 defaultSort:'let a=[2,1];a.sort();',
 concat:'const a=[1,2];const b:number[]=a.concat([3],[4,5]);',
 inferred:'const a=[1,2];const b:number[]=a.map((x:number)=>{return x+1;});',
 symbolic:'function apply(a:number[],cb:(x:number)=>number):number[]{return a.map(cb);}const a=apply([1,2],(x:number):number=>x+1);',
 state:'function f():number{let n=0;const a=[1,2];a.forEach((x:number):void=>{n+=x;});return n;}print(f());',
 returnedValueCapture:'type Fn=()=>number;function f():Fn[]{const a=[1,2];return a.map((x:number):Fn=>():number=>x);}',
}))test(`native array callbacks accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 predicate:'const a=[1,2];a.filter((x:number):number=>x);',
 result:'const a=[1,2];const b:string[]=a.map((x:number):number=>x);',
 void:'const a=[1,2];a.map((x:number):void=>{});',
 arity:'const a=[1,2];a.reduce(0);',
 reduceReturn:'const a=[1,2];a.reduce((s:number,x:number):string=>"s", 0);',
 flatMap:'const a=[1,2];a.flatMap((x:number):number=>x);',
 sortReturn:'let a=[2,1];a.sort((x:number,y:number):boolean=>x>y);',
 mutation:'let a=[1,2];a.forEach((x:number):void=>{a.push(x);});',
 indirectMutation:'let a=[1,2];function mutate(x:number):void{a.push(x);}a.forEach(mutate);',
}))test(`native array callbacks reject ${name}`,()=>run(fixture(source),1));
test('native array callback effects propagate through consumers',()=>{
 const g=check('function f():number{let n=0;const a=[1,2];a.forEach((x:number):void=>{n+=x;});return n;}print(f());');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(effect(g,'f').writes.includes(sid));
});
test('native overload values choose the contextual signature and its effects',()=>{
 const g=check('let n=0;function f(x:number):number{return x;}function f(x:string):string{n+=1;return x;}function run():number{const cb:(x:number)=>number=f;return cb(1);}print(run());');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(!effect(g,'run').writes.includes(sid));const f=g.files[0];const node=f.ast.nodes.findIndex((n:any,i:number)=>n.kind==='IdentifierExpression'&&f.signatures[i]==='(number)=>number');assert.ok(node>=0);assert.ok(f.selected[node]>=0);
});
test('native overload values reject incompatible context',()=>error('function f(x:number):number{return x;}function f(x:string):string{return x;}const g:(x:boolean)=>boolean=f;',/sobrecarga compatible/));
test('native overload values can be passed to typed consumers',()=>check('function f(x:number):number{return x;}function f(x:string):string{return x;}function apply(cb:(x:number)=>number):number{return cb(1);}print(apply(f));'));
test('native declared union constructors instantiate generic payloads',()=>check('union Outcome<T,E> = Ok(T)|Err(E);const r:Outcome<number,string> = Outcome<number,string>.Ok(1);'));
test('native union constructors support contextual and unqualified forms',()=>check('union Maybe<T> = Some(T)|None;const a:Maybe<number> = Some(1);const b:Maybe<number> = None();'));
test('native union payloads reject wrong types',()=>error('union Maybe<T> = Some(T)|None;const a:Maybe<number> = Some("s");',/incompatible/));
test('native union payloads reject borrowed storage',()=>error('class Box{x:number=1;}union U=Borrowed(ref<Box>)|None;let p:ptr<Box> = new Box();const u=Borrowed(ref(p));',/E4203/));
for(const [name,source] of Object.entries({
 discriminate:'union R={ok:true;value:number}|{ok:false;error:string};function f(r:R):number{if(r.ok==true)return r.value;return 0;}',
 guard:'union R={ok:true;value:number}|{ok:false;error:string};function f(r:R):string{if(r.ok==true)return "ok";return r.error;}',
 both:'union R={ok:true;value:number}|{ok:false;error:string};function f(r:R):string{if(r.ok)return numberToString(r.value);else return r.error;}',
 object:'union R={ok:true;value:number}|{ok:false;error:string};const r:R={ok:true,value:1};const n:number=r.value;',
 instance:'class A{x:number=1;}class B{y:number=2;}function f(v:A|B):number{if(v instanceof A)return v.x;return v.y;}',
 inferred:'union R={ok:true;value:number}|{ok:false;error:string};const f=(r:R)=>{if(r.ok)return r.value;return 0;};',
}))test(`native narrowing accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 unguarded:'union R={ok:true;value:number}|{ok:false;error:string};function f(r:R):number{return r.value;}',
 wrongBranch:'union R={ok:true;value:number}|{ok:false;error:string};function f(r:R):number{if(r.ok==false)return r.value;return 0;}',
 objectMissing:'union R={ok:true;value:number}|{ok:false;error:string};const r:R={ok:true};',
 mutateTag:'union R={ok:true;value:number}|{ok:false;error:string};let r:R={ok:true,value:1};r.ok=false;',
}))test(`native narrowing rejects ${name}`,()=>run(fixture(source),1));
test('native narrowing invalidates facts after branch assignments',()=>error('union R={ok:true;value:number}|{ok:false;error:string};function f(r:R,b:boolean):number{if(r.ok){if(b)r={ok:false,error:"s"};return r.value;}return 0;}',/narrowing/));
test('native inferred returns keep facts after calls that cannot change them (#497)',()=>check('union R={ok:true;value:number}|{ok:false;error:string};const f=(r:R)=>{if(r.ok){print(1);return r.value;}return 0;};'));
test('native inferred returns cannot reuse facts after lending the variable',()=>error('union R={ok:true;value:number}|{ok:false;error:string};function c(r:ref<R>):void{r={ok:false,error:"s"};} const f=(r:R)=>{let x:R=r;if(x.ok){c(x);return x.value;}return 0;};',/narrowing/));

test('native union payload callbacks preserve effects',()=>{
 const g=check('union U=Action(()=>number)|None;let n=0;function run():number{const u:U=Action(():number=>{n+=1;return n;});return u.value();}print(run());');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(effect(g,'run').writes.includes(sid));
});
test('native union record callbacks preserve effects',()=>{
 const g=check('union U={kind:"Action";cb:()=>number}|{kind:"None"};let n=0;function run():number{const u:U={kind:"Action",cb:():number=>{n+=1;return n;}};const cb:()=>number=u.cb;return cb();}print(run());');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(effect(g,'run').writes.includes(sid));
});
test('native union narrowing distributes across remaining variants',()=>check('union U={kind:"A";a:number}|{kind:"B";b:number}|{kind:"C";c:number};function f(u:U):number{if(u.kind=="A")return u.a;if(u.kind=="B")return u.b;return u.c;}'));

for(const [name,source] of Object.entries({
 value:'const n=match(1,[when(1,():number=>2),otherwise(():number=>0)]);const x:number=n;',
 subject:'const n=match(1,[when(1,(x:number):number=>x+1),otherwise((x:number):number=>x)]);',
 type:'function f(x:number|string):number{return match(x,[whenType<number>((n:number):number=>n),whenType<string>((s:string):number=>s.length)]);}',
 discriminator:'union U=A(number)|B(string);function f(u:U):number{return match(u,"kind",[when("A",():number=>1),otherwise(():number=>0)]);}',
 returns:'function f(x:number):number|string{return match(x,[when(1,():number=>2),otherwise(():string=>"s")]);}',
}))test(`native match accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 arity:'const n=match(1);',
 cases:'const n=match(1,1);',
 pattern:'const n=match(1,[when("s",():number=>2)]);',
 duplicate:'const n=match(1,[when(1,():number=>2),when(1,():number=>3)]);',
 fallbackOrder:'const n=match(1,[otherwise(():number=>2),when(1,():number=>3)]);',
 callback:'const n=match(1,[when(1,(s:string):number=>2)]);',
 empty:'const n=match(1,[]);',
 standalone:'const c=when(1,():number=>2);',
 wrongType:'const n=match(1,[whenType<string>(():number=>2)]);',
}))test(`native match rejects ${name}`,()=>run(fixture(source),1));
test('native match composes callback effects',()=>{const g=check('let n=0;function f():number{return match(1,[when(1,():number=>{n+=1;return n;}),otherwise(():number=>0)]);}print(f());');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(effect(g,'f').writes.includes(sid));});

test('native tuple spread checks each contextual position',()=>check('const a:[number,string]=[1,"s"];const b:[boolean,number,string]=[true,...a];'));
test('native tuple spread rejects an incompatible contextual position',()=>error('const a:[number,string]=[1,"s"];const b:[boolean,string,number]=[true,...a];',/incompatible/));
test('native fixed spread preserves repeated positions in heterogeneous inference',()=>{const g=check('const a:number[2]=[1,2];const b=[true,...a];const n:number=b[2];');const s=g.binding.symbols.findIndex((s:any)=>s.name==='b');assert.equal(g.symbolTypes[s],'[boolean,number,number]');});

test('native match callback writes respect an active loan',()=>error('let n=0;const loan=constRef(n);match(1,[otherwise(():number=>{n+=1;return n;})]);print(loan);',/E4207/));

for(const [name,source] of Object.entries({
 and:'union U={ok:true;value:number}|{ok:false;error:string};function f(u:U):boolean{return u.ok&&u.value>0;}',
 or:'union U={ok:true;value:number}|{ok:false;error:string};function f(u:U):boolean{return u.ok||u.error=="s";}',
 ternary:'union U={ok:true;value:number}|{ok:false;error:string};function f(u:U):number{return u.ok?u.value:u.error.length;}',
}))test(`native conditional narrowing accepts ${name}`,()=>check(source));
test('native conditional narrowing cannot leak a branch fact',()=>error('union U={ok:true;value:number}|{ok:false;error:string};function f(u:U):number{const n=u.ok?u.value:0;return u.value;}',/narrowing/));

for(const [name,source] of Object.entries({
 map:'const m=new Map<string,number>();m.forEach((v:number,k:string):void=>{print(v);print(k);});',
 set:'const s=new Set<number>();s.forEach((v:number):void=>{print(v);});',
}))test(`native collection callbacks accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 parameter:'const m=new Map<string,number>();m.forEach((v:string,k:number):void=>{});',
 result:'const s=new Set<number>();s.forEach((v:number):number=>v);',
 mutation:'let m=new Map<string,number>();m.forEach((v:number,k:string):void=>{m.set(k,v);});',
 indirect:'let s=new Set<number>();function mutate(v:number):void{s.add(v);}s.forEach(mutate);',
}))test(`native collection callbacks reject ${name}`,()=>run(fixture(source),1));
test('native collection callbacks compose effects',()=>{const g=check('let n=0;function f(m:Map<string,number>):void{m.forEach((v:number,k:string):void=>{n+=v;});}');const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(effect(g,'f').writes.includes(sid));});

test('native public union payloads cannot expose private types',()=>error('class Hidden{x:number=1;}export union U=Value(Hidden)|Empty;',/E4401/));
test('native public union record fields cannot expose private types',()=>error('class Hidden{x:number=1;}export union U={kind:"Value";data:Hidden}|{kind:"Empty"};',/E4401/));
test('native public union payloads allow exported types',()=>check('export class Box{x:number=1;}export union U=Value(Box)|Empty;'));

for(const [name,source] of Object.entries({
 inferred:'function show<...T>(...values:T):void{print(values);}show(1,"s",true);',
 explicit:'function show<...T>(...values:T):void{print(values);}show<number,string>(1,"s");',
 empty:'function show<...T>(...values:T):void{print(values);}show();',
 forwarding:'function show<...T>(...values:T):void{print(values);}function forward<...T>(...values:T):void{show(values);}forward(1,"s");',
 spreadForwarding:'function show<...T>(...values:T):void{print(values);}function forward<...T>(...values:T):void{show(...values);}forward(1,"s");',
 fixed:'function f<A,...T>(head:A,...values:T):A{print(values);return head;}const n:number=f(1,"s",true);',
 fixedExplicit:'function f<A,...T>(head:A,...values:T):A{print(values);return head;}const n:number=f<number,string,boolean>(1,"s",true);',
 tuple:'function f<...T>(...values:T):void{print(values);}const t:[number,string]=[1,"s"];f(...t);',
 variadicPrint:'print();print(1,"s",true);',
}))test(`native generic packs accept ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 unused:'function f<...T>():void{}',
 notLast:'function f<...T,U>(...values:T):void{}',
 duplicate:'function f<...T,...U>(...a:T,...b:U):void{}',
 scalar:'function f<T>(...values:T):void{}',
 wrongCount:'function f<...T>(...values:T):void{}f<number,string>(1);',
 wrongType:'function f<...T>(...values:T):void{}f<number>("s");',
 wrongHead:'function f<A,...T>(head:A,...values:T):A{return head;}const n=f<number,string>("s","s");',
 missingHead:'function f<A,...T>(head:A,...values:T):A{return head;}f();',
 stored:'function f<...T>(...values:T):void{const v=values;}',
 returned:'function f<...T>(...values:T):T{return values;}',
 fixedUse:'function f<...T>(values:T,...rest:T):void{}',
 dynamicSpread:'function f<...T>(...values:T):void{}const a=[1,2];f(...a);',
 named:'function f<...T>(...values:T):void{}f(values:1);',
 range:'function f<...T>(...values:T):void{}f<i8>(128);',
}))test(`native generic packs reject ${name}`,()=>run(fixture(source),1));
test('native generic packs publish the ordered instantiated signature',()=>{
 const g=check('function f<...T>(...values:T):void{}f<number,string>(1,"s");');const f=g.files[0];const id=f.ast.nodes.findIndex((n:any)=>n.kind==='CallExpression'&&n.attributes.some((a:any)=>a.name==='callee'&&a.value==='f'));assert.equal(f.signatures[id],'(...pack<number,string>)=>void');const args=f.ast.nodes[id].edges.filter((e:any)=>e.role==='args');assert.deepEqual(args.map((e:any)=>f.argumentParameters[e.node]),[0,0]);
});

const ownerBox='class Box{value:number=1;}';
const ownerHolder=ownerBox+'class Holder{p:ptr<Box> = new Box();q:ptr<Box> = new Box();}';
for(const [name,source] of Object.entries({
 field:ownerHolder+'let h=new Holder();print(h.p.value);',
 array:ownerBox+'let a:ptr<Box>[]=[];let p:ptr<Box> = new Box();a.push(move(p));',
 literal:ownerBox+'let p:ptr<Box> = new Box();let a:ptr<Box>[]=[move(p)];',
 whole:ownerHolder+'let h=new Holder();const next=move(h);print(next.p.value);',
 returned:ownerHolder+'function f():Holder{let h=new Holder();return move(h);}const h=f();',
 argument:ownerHolder+'function consume(h:Holder):void{print(h.p.value);}let h=new Holder();consume(move(h));',
 partial:ownerHolder+'let h=new Holder();const p=move(h.p);print(h.q.value);',
 reinitialize:ownerHolder+'let h=new Holder();const p=move(h.p);h.p=new Box();const next=move(h);',
 disjoint:ownerHolder+'let h=new Holder();const p=move(h.p);const q=move(h.q);',
 tuple:ownerBox+'let t:[ptr<Box>,ptr<Box>]=[new Box(),new Box()];const p=move(t[0]);print(t[1].value);t[0]=new Box();const next=move(t);',
 arrayIndex:ownerBox+'let a:ptr<Box>[]=[new Box(),new Box()];const p=move(a[0]);print(a[1].value);a[0]=new Box();const next=move(a);',
 fieldBranches:ownerHolder+'function f(b:boolean):void{let h=new Holder();if(b){const p=move(h.p);h.p=new Box();}print(h.p.value);}',
 nested:ownerHolder+'class Outer{h:Holder=new Holder();}let o=new Outer();const p=move(o.h.p);print(o.h.q.value);o.h.p=new Box();const next=move(o);',
 map:ownerBox+'let m=new Map<string,ptr<Box>>();let p:ptr<Box> = new Box();m.set("a",move(p));',
 optional:ownerBox+'let p:ptr<Box> = new Box();const o=optionalSome(move(p));',
 borrowedCallback:ownerBox+'let a:ptr<Box>[]=[new Box()];a.forEach((p:constRef<Box>):void=>{print(p.value);});',
}))test(`native aggregate ownership accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 copy:ownerHolder+'let h=new Holder();const copy=h;',
 arrayCopy:ownerBox+'let a:ptr<Box>[]=[];const b=a;',
 argument:ownerHolder+'function consume(h:Holder):void{}let h=new Holder();consume(h);',
 return:ownerHolder+'function f():Holder{let h=new Holder();return h;}',
 fieldCopy:ownerBox+'let p:ptr<Box> = new Box();class C{p:ptr<Box> = p;}',
 literalCopy:ownerBox+'let p:ptr<Box> = new Box();let a:ptr<Box>[]=[p];',
 doubleMove:ownerHolder+'let h=new Holder();const p=move(h.p);const q=move(h.p);',
 partialRead:ownerHolder+'let h=new Holder();const p=move(h.p);print(h.p.value);',
 partialWhole:ownerHolder+'let h=new Holder();const p=move(h.p);const next=move(h);',
 partialCopy:ownerHolder+'let h=new Holder();const p=move(h.p);const next=h;',
 conditional:ownerHolder+'function f(b:boolean):void{let h=new Holder();if(b){const p=move(h.p);}print(h.p.value);}',
 loop:ownerHolder+'function f(b:boolean):void{let h=new Holder();while(b){const p=move(h.p);}}',
 parent:ownerHolder+'class Outer{h:Holder=new Holder();}let o=new Outer();const h=move(o.h);o.h.p=new Box();',
 movedTuple:ownerBox+'let t:[ptr<Box>,ptr<Box>]=[new Box(),new Box()];const p=move(t[0]);print(t[0].value);',
 wildcard:ownerBox+'function f(index:number):void{let a:ptr<Box>[]=[new Box(),new Box()];const p=move(a[index]);print(a[0].value);}',
 wildcardRestore:ownerBox+'function f(index:number):void{let a:ptr<Box>[]=[new Box(),new Box()];const p=move(a[index]);a[index]=new Box();const next=move(a);}',
 borrowed:ownerHolder+'let h=new Holder();const loan=constRef(h);const p=move(h.p);print(loan.q.value);',
 readonly:ownerBox+'class H{readonly p:ptr<Box> = new Box();}let h=new H();const p=move(h.p);',
 callbackCopy:ownerBox+'let a:ptr<Box>[]=[new Box()];a.forEach((p:ptr<Box>):void=>{});',
 optionalCopy:ownerBox+'let p:ptr<Box> = new Box();const o=optionalSome(p);',
 capture:ownerHolder+'function f():void{let h=new Holder();const cb=():number=>h.p.value;}',
}))test(`native aggregate ownership rejects ${name}`,()=>run(fixture(source),1));

for(const [name,source] of Object.entries({
 genericMove:ownerHolder+'function identity<T>(x:T):T{return move(x);}let h=new Holder();const q=identity(move(h));',
 genericPrimitive:'function identity<T>(x:T):T{return x;}const n=identity(1);',
 fixedArray:ownerBox+'let a:ptr<Box>[1]=[new Box()];const p=move(a[0]);a[0]=new Box();const b=move(a);',
}))test(`native aggregate substitution accepts ${name}`,()=>check(source));
for(const [name,source] of Object.entries({
 genericCopy:ownerHolder+'function identity<T>(x:T):T{return x;}let h=new Holder();const q=identity(move(h));',
 genericLocal:ownerHolder+'function copy<T>(x:T):void{const y=x;}let h=new Holder();copy(move(h));',
 genericNested:ownerHolder+'function copy<T>(x:T):void{const y=x;}function outer<T>(x:T):void{copy(move(x));}let h=new Holder();outer(move(h));',
 genericCapture:ownerHolder+'function f<T>(x:T):void{const cb=():T=>x;}let h=new Holder();f(move(h));',
 methodCopy:ownerBox+'class H<T>{constructor(public value:T){}copy():void{const y=this.value;}}let p:ptr<Box> = new Box();let h=new H<ptr<Box>>(move(p));h.copy();',
 methodReturn:ownerBox+'class H<T>{constructor(public value:T){}get():T{return this.value;}}let p:ptr<Box> = new Box();let h=new H<ptr<Box>>(move(p));const q=h.get();',
}))test(`native aggregate substitution rejects ${name}`,()=>run(fixture(source),1));

test('native aggregate ownership allows consuming spread',()=>check(ownerBox+'let a:ptr<Box>[]=[new Box()];const b:ptr<Box>[]=[...move(a)];'));
test('native aggregate ownership rejects copying spread',()=>error(ownerBox+'let a:ptr<Box>[]=[new Box()];const b:ptr<Box>[]=[...a];',/E4101/));
test('native aggregate ownership rejects erasing casts',()=>error(ownerHolder+'class Empty{}let h=new Holder();const x=h as Empty;',/E4101/));
test('native aggregate ownership rejects erasing generic casts',()=>error(ownerHolder+'function erase<T>(x:T):number{return x as number;}let h=new Holder();print(erase(move(h)));',/E4101/));
test('native aggregate ownership rejects reusing a property parameter',()=>error(ownerBox+'class H{constructor(public p:ptr<Box>){const q=move(p);}}',/E4102/));

test('native aggregate ownership transports partial moves through methods',()=>check(ownerBox+'class H{p:ptr<Box> = new Box();q:ptr<Box> = new Box();take():ptr<Box>{return move(this.p);}}let h=new H();const p=h.take();print(h.q.value);h.p=new Box();const next=move(h);'));
test('native aggregate ownership rejects a method reading its moved field',()=>error(ownerBox+'class H{p:ptr<Box> = new Box();take():ptr<Box>{return move(this.p);}}let h=new H();const p=h.take();print(h.p.value);',/E4102/));
test('native aggregate ownership treats a moving method as mutation',()=>error(ownerBox+'class H{p:ptr<Box> = new Box();take():ptr<Box>{return move(this.p);}}const h=new H();const r=constRef(h);const p=h.take();print(r);',/E42/));

test('native aggregate ownership rejects copying slice',()=>error(ownerBox+'let a:ptr<Box>[]=[new Box()];const b=a.slice(0,1);',/E4101/));
test('native aggregate ownership rejects copying concat receiver',()=>error(ownerBox+'let a:ptr<Box>[]=[new Box()];const b=a.concat([]);',/E4101/));
test('native aggregate ownership rejects shifting a moved element',()=>error(ownerBox+'let a:ptr<Box>[]=[new Box(),new Box()];const p=move(a[1]);delete a[0];print(a[0].value);',/E4102/));
test('native aggregate ownership allows consuming slice',()=>check(ownerBox+'let a:ptr<Box>[]=[new Box()];const b=move(a).slice(0,1);'));

test('native generic packs cannot hide aggregate owners',()=>error(ownerHolder+'function show<...T>(...values:T):void{print(values);}let h=new Holder();show(h);',/E4101/));
test('native aggregate ownership can display an owner without copying it',()=>check(ownerHolder+'let h=new Holder();print(h);print(h.p.value);'));
test('a readonly method or a local copy may lend a part of the receiver (#346)',()=>check(box+'class Holder{items:Box[]=[new Box()];n:number=0;take(b:constRef<Box>):void{this.n+=b.value;}peek(b:constRef<Box>):number{return b.value+this.n;}} let h=new Holder();print(h.peek(h.items[0]));const b=h.items[0];h.take(b);print(h.n);'));
test('native aggregate ownership rejects moving a displayed owner in the same call',()=>error(ownerHolder+'let h=new Holder();print(h,move(h));',/E4206/));

for(const [name,source] of Object.entries({
 simple:'async function f():Promise<number>{await sleep(1);return 1;}const n:number=await f();',
 arrow:'const f=async (x:number):Promise<number> =>{await sleep(1);return x;};const n:number=await f(1);',
 inferredArrow:'const f=async (x:number)=>x+1;const n:number=await f(1);',
 void:'async function f():Promise<void>{await sleep(1);}await f();',
 top:'await sleep(1);',
 stored:'async function f():Promise<number>{return 1;}const t=f();const n:number=await t;',
 forwarded:'async function f():Promise<number>{return 1;}function make():Promise<number>{return f();}const t=make();const n:number=await t;',
 moved:'async function f():Promise<number>{return 1;}const t=f();const u=move(t);print(await u);',
 owner:'class B{n:number=1;}async function f(p:ptr<B>):Promise<number>{await sleep(1);return p.n;}let p:ptr<B> = new B();print(await f(move(p)));',
 ownerReturn:'class B{}async function f():Promise<ptr<B>>{return new B();}const p:ptr<B> = await f();',
 forAwait:'async function f(xs:Promise<number>[]):Promise<void>{for await(const x of xs){print(x);}}',
 forAwaitCall:'async function one():Promise<number>{return 1;}const xs:Promise<number>[]=[one()];for await(const n of xs){print(n);}',
 endedLoan:'async function test():Promise<void>{let n=0;const r=constRef(n);print(r);await sleep(1);n=1;}',
 laterLoan:'async function test():Promise<void>{let n=0;await sleep(1);const r=constRef(n);print(r);}',
 unusedLoan:'async function test():Promise<void>{let n=0;const r=constRef(n);await sleep(1);}',
 localFrame:'async function use(cb:()=>number):Promise<number>{await sleep(1);return cb();}async function outer():Promise<number>{let n=0;const t=use(():number=>{n+=1;return n;});return await t;}',
 detached:'async function f():Promise<void>{await sleep(1);print(1);}spawn(f());',
 detachedBuiltinMethod:'import http from "estatic:http"; async function d():Promise<void>{const r=await http.get("x");}spawn(d());',
 detachedFs:'import fs from "estatic:fs"; async function d():Promise<void>{const r=await fs.readFile("x");}spawn(d());',
 notStarted:'class B{}async function f():Promise<void>{const q=move(p);}const t=f();let p:ptr<B> = new B();await t;',
 defaultAtCreation:'class B{}let p:ptr<B> = new B();async function f(x:ptr<B> = move(p)):Promise<void>{}const t=f();p=new B();const q=move(p);await t;',
}))test(`native async accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
 ['returnType','async function f():number{return 1;}',/Promise/],
 ['returnValue','async function f():Promise<number>{return "s";}',/incompatible/],
 ['missingReturn','async function f():Promise<number>{await sleep(1);}',/rutas/],
 ['syncAwait','function f():void{await sleep(1);}',/await/],
 ['nestedSync','async function f():Promise<void>{function g():void{await sleep(1);}g();}',/await/],
 ['notTask','const n=await 1;',/Promise/],
 ['taskCopy','const a=sleep(1);const b=a;',/E4101/],
 ['doubleAwait','const t=sleep(1);await t;await t;',/E4102/],
 ['afterMove','const t=sleep(1);const u=move(t);await t;',/E4102/],
 ['spawnFieldCall','function g():number{return 1;}class A{n:number=g();}async function f():Promise<void>{await sleep(1);const x:A=new A();}spawn(f());',/E4204/],
 ['spawnCopy','const t=sleep(1);spawn(t);',/E4101/],
 ['spawnAgain','const t=sleep(1);spawn(move(t));await t;',/E4102/],
 ['borrowParameter','class B{}async function f(x:ref<B>):Promise<void>{}',/E4204/],
 ['sharedParameter','class B{}async function f(x:constRef<B>):Promise<void>{}',/E4204/],
 ['asyncMethodStored','class C{n:number=1;async m():Promise<number>{return this.n;}}function f():Promise<number>{const c:C=new C();return c.m();}',/E4204: un método async de instancia/],
 ['asyncMethodValue','class C{async m():Promise<void>{}}const c:C=new C();const g=c.m;',/E4204: un método async de instancia/],
 ['asyncMethodBorrow','class B{}class C{async m(x:constRef<B>):Promise<void>{}}',/E4204/],
 ['liveLoan','async function test():Promise<void>{let n=0;const r=constRef(n);await sleep(1);print(r);}',/E4204/],
 ['liveMutLoan','async function test():Promise<void>{let n=0;const r=ref(n);await sleep(1);print(r);}',/E4204/],
 ['indirectSuspend','async function test():Promise<void>{async function f():Promise<void>{await sleep(1);}let n=0;const r=constRef(n);await f();print(r);}',/E4204/],
 ['forAwaitLoan','async function test():Promise<void>{async function one():Promise<number>{return 1;}const xs:Promise<number>[]=[one()];let n=0;const r=constRef(n);for await(const x of xs){print(x);}print(r);}',/E4204/],
 ['forAwaitElement','for await(const n of [1]){print(n);}',/Promise/],
 ['forAwaitConsumed','const xs:Promise<void>[]=[sleep(1)];for await(const x of xs){}print(xs.length);',/E4102/],
 ['bodyAtAwait','class B{}let p:ptr<B> = new B();async function f():Promise<void>{const q=move(p);}const t=f();const q=move(p);await t;',/E4102/],
 ['defaultAtCall','class B{}async function f(x:ptr<B> = move(p)):Promise<void>{}const t=f();let p:ptr<B> = new B();await t;',/E4001/],
 ['noDefaultReplay','class B{}let p:ptr<B> = new B();async function f(x:ptr<B> = move(p)):Promise<void>{}const t=f();await t;const q=move(p);',/E4102/],
 ['detachedOwner','class B{}let p:ptr<B> = new B();async function f():Promise<void>{const q=move(p);}spawn(f());',/E4204/],
] as const)test(`native async rejects ${name}`,()=>error(source,pattern));
test('native async separates creation and deferred body effects',()=>{
 const g=check('let n=0;function init():number{n+=1;return n;}async function work(x:number=init()):Promise<number>{n+=1;return x;}function create():Promise<number>{return work();}async function run():Promise<number>{return await work();}');
 const sid=g.binding.symbols.findIndex((s:any)=>s.name==='n');
 const work=g.binding.symbols.find((s:any)=>s.name==='work'&&s.kind==='FunctionDeclaration');
 const phases=g.effects.filter((e:any)=>e.node===work.node);assert.equal(phases.length,2);
 assert.ok(phases.find((e:any)=>e.phase==='creation').writes.includes(sid));
 assert.ok(phases.find((e:any)=>e.phase==='body').writes.includes(sid));
 const h=check('let n=0;async function work():Promise<number>{n+=1;return n;}function create():Promise<number>{return work();}');
 const n=h.binding.symbols.findIndex((s:any)=>s.name==='n');assert.ok(!effect(h,'create').writes.includes(n));
});
test('native async publishes task provenance and awaited callable targets',()=>{
 const g=check('type F=()=>number;async function make():Promise<F>{return ():number=>1;}const t=make();const cb=await t;print(cb());');
 assert.ok(g.files[0].taskSources.some((s:number[])=>s.length>0));assert.ok(types(g,'AwaitExpression').includes('()=>number'));
});

test('native async may create a task during a loan that ends before awaiting',()=>check('async function work():Promise<void>{await sleep(1);}async function run():Promise<void>{let n=0;const r=constRef(n);const t=work();print(r);await t;}'));
test('native async result does not inherit an unrelated frame reference capture',()=>check('type F=()=>number;async function work(cb:()=>number):Promise<F>{cb();return ():number=>1;}async function outer():Promise<F>{let n=0;const t=work(():number=>{n+=1;return n;});return await t;}'));
test('native async rejects use after consuming a task field',()=>error('class H{t:Promise<void> = sleep(1);}let h=new H();await h.t;await h.t;',/E4102/));
test('native async restores a consumed task field explicitly',()=>check('class H{t:Promise<void> = sleep(1);}let h=new H();await h.t;h.t=sleep(1);await h.t;'));
test('native async joins possibly consumed tasks across branches',()=>error('const t=sleep(1);if(true){await t;}await t;',/E4102/));
test('native async rejects a task consumed again by a loop',()=>error('const t=sleep(1);for(let n=0;n<2;n=n+1){await t;}',/E410[23]/));
test('native async checks code after a possibly empty for-of',()=>error('for(const x of [1]){}print(n);let n=1;',/E4001/));

for(const [name,source] of Object.entries({
 all:'async function f():Promise<number>{return 1;}const xs=all([f(),f()]);const n:number=xs[0];',
 race:'async function f():Promise<number>{return 1;}const n:number=race([f(),f()]);',
 alias:'async function f():Promise<number>{return 1;}const xs=promiseAll([f()]);const n:number=promiseRace([f()]);',
 moved:'async function f():Promise<number>{return 1;}const ts:Promise<number>[]=[f()];const xs=all(move(ts));',
 empty:'const xs:number[]=all<number>([]);',
}))test(`native async combinators accept ${name}`,()=>check(source));
for(const [name,source,pattern] of [
 ['copy','const ts:Promise<void>[]=[sleep(1)];all(ts);',/E4101/],
 ['type','const n=all([1]);',/Promise/],
 ['loan','async function f():Promise<void>{let n=0;const r=constRef(n);all([sleep(1)]);print(r);}',/E4204/],
 ['duplicateMove','class B{}let p:ptr<B> = new B();async function f():Promise<number>{const q=move(p);return 1;}all([f(),f()]);',/E410[23]/],
] as const)test(`native async combinators reject ${name}`,()=>error(source,pattern));

test('native async ends a loan used only to create the awaited task',()=>check('function make(n:number):Promise<void>{return sleep(n);}async function test():Promise<void>{let n=1;const r=constRef(n);await make(r);n=2;}'));

test('native async permits a reference frame awaited inside its block',()=>check('async function use(cb:()=>void):Promise<void>{cb();}async function run():Promise<void>{{let n=0;const t=use(():void=>{n+=1;});await t;}}'));

test('native async does not waive the return of a synchronous Task factory',()=>error('function make():Promise<void>{}',/rutas/));
test('native async requires a return after a possibly empty for-await',()=>error('async function make(xs:Promise<number>[]):Promise<number>{for await(const n of xs){return n;}}',/rutas/));
test('native async external task creation keeps unknown effects',()=>error('class B{}let p:ptr<B> = new B();async function external():Promise<void>;const t=external();',/E4104/));

test('native async summaries preserve origins stored in a returned task frame',()=>{
 const g=check('async function use(cb:()=>number):Promise<number>{return cb();}function factory(cb:()=>number):Promise<number>{return use(cb);}');
 const summary=effect(g,'factory');assert.ok(summary.returned.includes(summary.parameters[0]));
});

test('native async rejects suspension in a field without a constructor lifetime contract',()=>error('async function make():Promise<number>{return 1;}class H{n:number = await make();}const h=new H();',/E4204/));
test('native async rejects an implicit blocking suspension in a field initializer',()=>error('async function make():Promise<number>{return 1;}class H{n:number = race([make()]);}const h=new H();',/E4204/));
test('native async permits task creation without suspension in a field initializer',()=>check('class H{t:Promise<void> = sleep(1);}let h=new H();await h.t;'));

function nativeConstants(g:any){return g.files.flatMap((f:any)=>f.constantValues.filter((s:string)=>s!=="").map((s:string)=>JSON.parse(s)));}
function constantNumberResult(body:string, expected:number, helpers=""){
 const g=check(helpers+'const answer:number=comptime(():number=>{'+body+'});');
 assert.equal(nativeConstants(g).at(-1).value,expected);return g;
}
test('native comptime update expressions preserve values and indexed destinations',()=>constantNumberResult('let n=0;const old=n++;const next=++n;let values=[4];const before=values[0]++;const after=++values[0];return old*1000+next*100+before*10+after;',246));
test('native update effects retain writes through ref parameters',()=>{
 const g=check('function inc(n:ref<number>):number{return n++;}let n=0;inc(n);');
 const summary=effect(g,'inc');assert.ok(summary.writes.length>0);
});
for(const [name,body,expected] of [
 ['arithmetic','return 1+2*3;',7],
 ['block shadow','let x=10;{let x=99;x+=1;}return x;',10],
 ['outer assignment','let sum=0;{sum+=3;{sum+=4;}}return sum;',7],
 ['for scope','let i=100;let sum=0;for(let i=0;i<3;i+=1){sum+=i;}return i+sum;',103],
 ['continue','let sum=0;for(let i=0;i<5;i+=1){if(i==2)continue;sum+=i;}return sum;',8],
 ['break','let n=0;while(true){n+=1;if(n==3)break;}return n;',3],
 ['nested return','for(let i=0;i<4;i+=1){if(i==2){{return 12;}}}return 0;',12],
 ['array map','const xs=[1,2,3].map((x:number):number=>x*2);return xs[2];',6],
 ['array reduce','return [1,2,3].reduce((s:number,x:number):number=>s+x, 0);',6],
 ['callback capture','let sum=0;[1,2,3].forEach((x:number):void=>{sum+=x;});return sum;',6],
 ['callback shadow','let x=10;const xs=[1,2].map((x:number):number=>x+1);return x+xs[0];',12],
 ['array filter','const xs=[1,2,3].filter((x:number):boolean=>x>1);return xs.length;',2],
 ['array mutation','let xs:number[]=[];xs.push(2);xs.push(4);xs.pop();return xs[0];',2],
 ['array assignment','let xs=[1,2];xs[0]=7;return xs[0];',7],
 ['for of','let n=0;for(const x of [1,2,3]){n+=x;}return n;',6],
 ['destructure','const [x,y]=[2,3];return x+y;',5],
 ['math','return Math.floor(2.9)+Math.sqrt(4);',4],
 ['short circuit','let n=0;const ignored=true||((n+=1)>0);return n;',0],
 ['short circuit error','const ignored=false&&(1/0>0);return 1;',1],
 ['ternary','return true?7:1/0;',7],
 ['local helper','function twice(x:number):number{return x*2;}return twice(3);',6],
] as const)test(`native comptime evaluates ${name}`,()=>constantNumberResult(body,expected));
test('native comptime invokes recursive helpers with lexical environments',()=>constantNumberResult('return fact(5);',120,'function fact(n:number):number{if(n<=1)return 1;return n*fact(n-1);}'));
test('native comptime uses selected overload bodies',()=>constantNumberResult('return f(2);',3,'function f(x:number):number{return x+1;}function f(x:string):number{return x.length;}'));
test('native comptime preserves strings and templates',()=>{
 const g=check('const s:string=comptime(():string=>{const n=2;return `España ${n+1}`;});');assert.equal(nativeConstants(g).at(-1).value,'España 3');
});
test('native comptime preserves literal aggregate values',()=>{
 const g=check('const xs:number[]=comptime(():number[]=>[1,2,3]);');assert.deepEqual(nativeConstants(g).at(-1).value.map((v:any)=>v.value),[1,2,3]);
});
for(const [name,source,expected] of [
 ['u64','const n:u64=18446744073709551615;return n;','18446744073709551615'],
 ['u64 wrap','const n:u64=18446744073709551615;return n+1;','0'],
 ['i64 min','const n:i64=-9223372036854775808;return n;','-9223372036854775808'],
 ['exact intermediate','const n:u64=9007199254740993;return n+2;','9007199254740995'],
 ['integer cast','const n:u64=18446744073709551615;return i64(n);','-1'],
] as const)test(`native comptime preserves ${name}`,()=>{
 const resultType=name==='i64 min'||name==='integer cast'?'i64':'u64';
 const g=check('const n:'+resultType+'=comptime(():'+resultType+'=>{'+source+'});');assert.equal(nativeConstants(g).at(-1).exactInteger,expected);
});
for(const [name,source,pattern] of [
 ['division','const n=comptime(():number=>1/0);',/COMPTIME_(FLOAT|INTEGER)_DIVISION_ZERO/],
 ['instructions','const n=comptime(():number=>{while(true){}return 1;});',/COMPTIME_INSTRUCTION_LIMIT/],
 ['recursion','function f(n:number):number{return f(n+1);}const n=comptime(():number=>f(0));',/COMPTIME_RECURSION_LIMIT/],
 ['values','const n=comptime(():string=>"xx".repeat(1048576));',/COMPTIME_VALUE_LIMIT/],
 ['effect','const n=comptime(():number=>{print(1);return 2;});',/COMPTIME_FORBIDDEN_EFFECT/],
 ['random','const n=comptime(():number=>Math.random());',/COMPTIME_FORBIDDEN_EFFECT/],
 ['precision','const n=comptime(():number=>{const x:u64=9007199254740993;return Math.sqrt(x);});',/COMPTIME_INTEGER_PRECISION/],
 ['overflow','const n=comptime(():i64=>{const x:i64=9223372036854775807;return x+1;});',/COMPTIME_INTEGER_OVERFLOW/],
 ['semantic first','const n=comptime(():number=>{const x:number="s";return 1;});',/incompatible/],
 ['no void','const n=comptime(():void=>{});',/COMPTIME_NON_LITERAL/],
] as const)test(`native comptime rejects ${name}`,()=>error(source,pattern));
test('native comptime evaluates decorated calls and publishes metadata',()=>{
 const g=check('@comptime function f(n:number):number{return n+1;}const n=f(2);');assert.equal(nativeConstants(g).at(-1).value,3);assert.equal(g.decorators[0].name,'comptime');
});
test('native comptime defers only unavailable runtime arguments',()=>{
 const g=check('@comptime function f(n:number):number{return n+1;}function runtime(n:number):number{return f(n);}');assert.ok(g.files[0].constantStates.includes('deferred'));
});
test('native comptime never defers a genuine decorated body error',()=>error('@comptime function f():number{return 1/0;}const n=f();',/COMPTIME_(FLOAT|INTEGER)_DIVISION_ZERO/));
test('native comptime never defers an external effect in a decorated body',()=>error('import { argumentCount } from "estatic:process"; @comptime function f():number{return argumentCount();}const n=f();',/COMPTIME_FORBIDDEN_EFFECT/));
for(const [name,source] of Object.entries({
 deprecated:'@deprecated("use g") function f():number{return 1;}',
 sealed:'@sealed class C{x:number=1;}',
 headers:'@include("local.hpp")\n@link("local")\nconst n=1;',
}))test(`native decorators preserve ${name}`,()=>{const g=check(source);assert.ok(g.decorators.length>0);});
for(const [name,source,pattern] of [
 ['unknown','@mystery function f():number{return 1;}',/Decorador/],
 ['argument','@deprecated(1) function f():number{return 1;}',/string/],
 ['duplicate','@deprecated @deprecated function f():number{return 1;}',/duplicado/],
 ['sealed target','@sealed function f():number{return 1;}',/clase/],
 ['comptime async','@comptime async function f():Promise<number>{return 1;}',/síncrona/],
] as const)test(`native decorators reject ${name}`,()=>error(source,pattern));

test('native comptime applies aggregate destination conversions',()=>{
 const g=check('const xs:i8[]=comptime(():i8[]=>[1,2]);');assert.deepEqual(nativeConstants(g).at(-1).value.map((v:any)=>[v.type,v.exactInteger]),[['i8','1'],['i8','2']]);
});
test('native comptime converts annotated object fields',()=>{
 const g=check('interface I{x:i8;}const obj:I=comptime(():I=>({x:2}));');assert.equal(nativeConstants(g).at(-1).value.x.exactInteger,'2');
});
test('native comptime reads a preceding local capture',()=>{
 const g=check('function run():number{const n=2;return comptime(():number=>n+1);}');assert.equal(nativeConstants(g).at(-1).value,3);
});
test('native comptime cannot reuse a stale mutable capture',()=>error('let n=1;n=2;const x=comptime(():number=>n);',/COMPTIME_VALUE_UNAVAILABLE/));
test('native comptime defers a decorated call after a runtime mutation',()=>{
 const g=check('let n=1;function set():void{n=2;}@comptime function f(x:number):number{return x;}set();const y=f(n);');assert.ok(g.files[0].constantCodes.includes('COMPTIME_VALUE_UNAVAILABLE'));
});
test('native comptime evaluates assignment lvalues before their right side',()=>constantNumberResult('let xs=[0,0];let n=0;xs[n+=1]=(n+=1);return xs[1]*10+n;',22));
test('native comptime reads a compound lvalue only once',()=>constantNumberResult('let xs=[1,2];let n=0;xs[n+=1]+=(n+=1);return xs[1]*10+n;',42));
test('native comptime treats arrays as values on assignment',()=>constantNumberResult('let xs=[1];let ys=xs;ys[0]=7;return xs[0]+ys[0];',8));
test('native comptime evaluates defaults in parameter order',()=>constantNumberResult('function f(x:number=2,y:number=x+1):number{return y;}return f();',3));
test('native comptime preserves named argument evaluation order',()=>constantNumberResult('let n=0;function f(x:number,y:number):number{return x*10+y;}return f(y:n+=1,x:n+=1);',21));
test('native comptime expands rest arguments',()=>constantNumberResult('function f(...xs:number[]):number{return xs.length+xs[1];}return f(1,3);',5));
test('native comptime evaluates switch fallthrough',()=>constantNumberResult('let n=0;switch(2){case 1:n+=1;break;case 2:n+=2;default:n+=3;}return n;',5));
test('native comptime isolates shadowed destructuring bindings',()=>constantNumberResult('let n=1;{const [n]=[7];}return n;',1));
test('native comptime indexes strings with narrow integers',()=>{
 const g=check('const s=comptime(():string=>{const n:i8=1;return "abc".charAt(n);});');assert.equal(nativeConstants(g).at(-1).value,'b');
});
test('native comptime preserves implicit f32 rounding',()=>constantNumberResult('const n:f32=16777217;return n;',16777216));
test('native comptime handles mixed exact comparisons',()=>{
 const g=check('const n=comptime(():boolean=>{const x:i64=-1;const y:u64=18446744073709551615;return x==y;});');assert.equal(nativeConstants(g).at(-1).value,true);
});
test('native comptime preserves a structured deferred reason',()=>{
 const g=check('@comptime function f(n:number):number{return n;}function run(n:number):number{return f(n);}');assert.ok(g.files[0].constantCodes.includes('COMPTIME_VALUE_UNAVAILABLE'));
});
test('native comptime imports constants and functions by original symbol identity',()=>{
 const g=check('import {f,n} from "./lib";const v=comptime(():number=>f(n));',{'lib.ets':'export const n=3;export function f(n:number):number{return n+2;}'});assert.equal(nativeConstants(g).at(-1).value,5);
});
test('native comptime evaluates decorated namespace calls',()=>{
 const g=check('import * as lib from "./lib";const v=lib.f(3);',{'lib.ets':'@comptime export function f(n:number):number{return n+2;}'});assert.equal(nativeConstants(g).at(-1).value,5);
});
test('native comptime evaluates namespace constants inside callbacks',()=>{
 const g=check('import * as lib from "./lib";const v=comptime(():number=>lib.n+1);',{'lib.ets':'export const n=3;'});assert.equal(nativeConstants(g).at(-1).value,4);
});

test('native comptime never converts the boolean result of a comparison to an operand type',()=>{
 const g=check('const a:i64=1;const b:u64=2;const n=a<b;');const f=g.files[0];const id=f.ast.nodes.findIndex((n:any)=>n.kind==='BinaryExpression');assert.equal(f.types[id],'boolean');assert.equal(f.conversions[id],'');
});
test('native comptime detects signed i32 overflow',()=>error('const n=comptime(():i32=>{const x:i32=2147483647;const y:i32=1;return x+y;});',/COMPTIME_INTEGER_OVERFLOW/));
test('native comptime detects signed minimum remainder overflow',()=>error('const n=comptime(():i64=>{const x:i64=-9223372036854775808;const y:i64=-1;return x%y;});',/COMPTIME_INTEGER_OVERFLOW/));
test('native comptime checks shift counts against the promoted left width',()=>error('const n=comptime(():i32=>{const x:i32=1;const y:u64=32;return x<<y;});',/COMPTIME_INTEGER_SHIFT/));
test('native comptime preserves signed right shift with an unsigned count',()=>{
 const g=check('const n=comptime(():i32=>{const x:i32=-4;const y:u64=1;return x>>y;});');assert.equal(nativeConstants(g).at(-1).exactInteger,'-2');
});
test('native comptime converts u64 directly to f32 without double rounding',()=>{
 const value=(1n<<63n)+(1n<<39n)+1n;
 const g=check('const n=comptime(():f32=>{const x:u64='+value+';return x;});');assert.equal(nativeConstants(g).at(-1).value,2**63+2**40);
});
test('native comptime preserves negative zero in a float result',()=>{
 const g=check('const n=comptime(():f64=>-0.0);');assert.ok(Object.is(nativeConstants(g).at(-1).value,-0));
});
test('native comptime materialization rejects nonfinite float results',()=>error('const n=comptime(():f64=>Math.sqrt(-1));',/COMPTIME_FLOAT_RANGE/));
test('native comptime checks nonfinite integer casts before conversion',()=>error('const n=comptime(():i32=>i32(Math.sqrt(-1)));',/COMPTIME_INTEGER_CAST/));
test('native comptime allows an explicitly rounded Math argument',()=>{
 const g=check('const n=comptime(():number=>{const x:u64=9007199254740993;return Math.sqrt(f64(x));});');assert.ok(Number.isFinite(nativeConstants(g).at(-1).value));
});
test('native comptime rounds map results before indexing the temporary',()=>constantNumberResult('const xs:f64[]=[16777217];return xs.map<f32>((x:f64):f64=>x)[0];',16777216));
test('native comptime supports typed object destructuring defaults',()=>constantNumberResult('interface I{x:number;}const a:I={x:3};const {x:n}=a;return n;',3));
test('native comptime uses fresh cells in each loop iteration',()=>constantNumberResult('let sum=0;for(let i=0;i<3;i+=1){let n=i;sum+=n;}return sum;',3));
test('native comptime evaluates array predicates only until their answer is known',()=>constantNumberResult('let count=0;const yes=[1,2,3].some((x:number):boolean=>{count+=1;return x==1;});return count;',1));
test('native comptime computes nested calls in one root environment',()=>{
 const g=check('@comptime function twice(n:number):number{return n*2;}@comptime function outer(n:number):number{return twice(n+1);}const n=outer(3);');assert.equal(nativeConstants(g).at(-1).value,8);
});
test('native comptime does not reset a budget through helper calls',()=>error('function spin():number{let n=0;while(n<10000){n+=1;}return n;}const n=comptime(():number=>spin());',/COMPTIME_INSTRUCTION_LIMIT/));
test('native comptime resets its budget for independent roots',()=>{
 const source=Array.from({length:4},(_,i)=>'const n'+i+'=comptime(():number=>{let sum=0;for(let n=0;n<150;n+=1){sum+=1;}return sum;});').join('');
 const g=check(source);assert.deepEqual(nativeConstants(g).map((v:any)=>v.value),[150,150,150,150]);
});
test('native comptime records an error code independent of message text',()=>{
 const g=error('const n=comptime(():number=>1/0);',/COMPTIME_FLOAT_DIVISION_ZERO/);assert.ok(g.files[0].constantCodes.includes('COMPTIME_FLOAT_DIVISION_ZERO'));
});
test('native comptime rejects unknown runtime captures instead of inventing a constant',()=>error('import { argument } from "estatic:process"; const input=argument(0);const n=comptime(():string=>input);',/COMPTIME_VALUE_UNAVAILABLE/));
test('native comptime rejects forward global reads with a TDZ diagnostic',()=>error('const n=comptime(():number=>later);const later=2;',/COMPTIME_TDZ|E4001/));
test('native comptime does not discard source errors in an unused result',()=>error('const n=comptime(():number=>{const xs:number[]=["s"];return 1;});',/incompatible/));
for(const [name,source] of Object.entries({
 arity:'i8();',
 extra:'i8(1,2);',
 value:'const cast=i64;',
 typeArgument:'class C{}i8<C>(1);',
 named:'i8(value:1);',
 string:'i8("s");',
}))test(`native numeric casts reject ${name}`,()=>run(fixture(source),1));

// Type queries resolve each path independently, using original module identities.
function namedType(g:any,name:string,moduleSuffix='main.ets'){
 const values=g.binding.symbols.flatMap((s:any,i:number)=>s.name===name&&s.module>=0&&g.files[s.module].file.endsWith(moduleSuffix)?[g.symbolTypes[i]]:[]);
 assert.equal(values.length,1,name);return values[0];
}
for(const[name,source,expected]of [
 ['queryArray','const n:i32=1; type Q=typeof n[]; const result:Q=[1];','i32[]'],
 ['queryFixed','const n:i32=1; type Q=typeof n[2]; const result:Q=[1,2];','i32[2]'],
 ['queryUnion','const n=1; type Q=typeof n|string; const result:Q="x";','number|string'],
 ['queryNested','const n=1; type Q=Optional<typeof n[]>; const result:Q=optionalSome([1]);','Optional<number[]>'],
 ['queryTupleArray','type Q=[number,string][]; const result:Q=[[1,"x"]];','[number,string][]'],
 ['queryTupleUnion','type Q=[number,string]|boolean; const result:Q=true;','[number,string]|boolean'],
 ['queryField','interface I{field:i32;} const object:I={field:1}; type Q=typeof object.field; const result:Q=2;','i32'],
 ['queryNestedField','interface I{field:i32;} interface O{inner:I;} const object:O={inner:{field:1}}; type Q=typeof object.inner.field; const result:Q=2;','i32'],
 ['queryStringLength','const text="hello"; type Q=typeof text.length; const result:Q=2;','number'],
 ['queryArrayElementMethod','const values:number[]=[]; type Q=typeof values.includes; const result:Q=(n:number):boolean=>true;','(number)=>boolean'],
 ['queryStaticField','class C{static value:i32=1;} type Q=typeof C.value; const result:Q=2;','i32'],
 ['queryInstanceField','class C{value:i32=1;} const c=new C(); type Q=typeof c.value; const result:Q=2;','i32'],
 ['queryMethod','class C{get():i32{return 1;}} const c=new C(); type Q=typeof c.get; const result:Q=():i32=>2;','()=>i32'],
 ['querySameTerminal','interface N{value:i32;} interface S{value:string;} const a:N={value:1}; const b:S={value:"x"}; type Q=[typeof a.value,typeof b.value]; const result:Q=[1,"x"];','[i32,string]'],
 ['queryLocalScope','const n="outer"; function f():i32{const n:i32=1; type Q=typeof n; const result:Q=2; return result;}','i32'],
 ['queryGenericNew','interface I{field:i32;} const object:I={field:1}; class Box<T>{constructor(public value:T){}} const result=new Box<typeof object.field>(1);','BOX'],
] as const)test(`native type composition: ${name}`,()=>{const g=check(source);const actual=namedType(g,'result');if(expected==='BOX')assert.match(actual,/#\d+<i32>/);else assert.equal(actual,expected);});
const queryFiles={
 'a.ets':'export const value:i32=1; export function f(x:i32):string{return "a";} export interface I{x:number;} export class C{static value:i32=1;} ',
 'b.ets':'export const value:string="b";',
 'barrel.ets':'export * as first from "./a"; export * as second from "./b"; export {f as default} from "./a";',
};
for(const[name,source,expected]of [
 ['namespace','import * as ns from "./a"; type Q=typeof ns.value; const result:Q=1;','i32'],
 ['typeNamespace','import type * as ns from "./a"; type Q=typeof ns.value; const result:Q=1;','i32'],
 ['nestedNamespace','import * as ns from "./barrel"; type Q=[typeof ns.first.value,typeof ns.second.value]; const result:Q=[1,"x"];','[i32,string]'],
 ['defaultNamespace','import * as ns from "./barrel"; type Q=typeof ns.default; const result:Q=(x:i32):string=>"x";','(i32)=>string'],
 ['namespaceStatic','import * as ns from "./a"; type Q=typeof ns.C.value; const result:Q=1;','i32'],
 ['aliasQuery','import type {value as original} from "./a"; type Q=typeof original[]; const result:Q=[1];','i32[]'],
 ['sameTerminalNamespaces','import * as a from "./a"; import * as b from "./b"; type Q=typeof a.value|typeof b.value; const result:Q="x";','i32|string'],
] as const)test(`native type composition modules: ${name}`,()=>{const g=check(source,queryFiles);assert.equal(namedType(g,'result'),expected);});
for(const[name,source,pattern]of [
 ['missingField','const n=1; type Q=typeof n.missing;',/no declara el miembro/],
 ['privateField','class C{private field:number=1;} const c=new C(); type Q=typeof c.field;',/privado/],
 ['wrongStatic','class C{field:number=1;} type Q=typeof C.field;',/Receptor/],
 ['wrongInstance','class C{static field:number=1;} const c=new C(); type Q=typeof c.field;',/Receptor/],
 ['namespaceValue','import * as ns from "./a"; type Q=typeof ns;',/namespace/],
 ['namespaceInterface','import * as ns from "./a"; type Q=typeof ns.I;',/declaración de valor/],
 ['wrongQueryArrayElement','const n=1; type Q=typeof n[]; const a:Q=["x"];',/incompatible/],
] as const)test(`native type composition rejects: ${name}`,()=>error(source,pattern,queryFiles));

test('native type composition publishes complete paths without overwriting expression members',()=>{
 const g=check('import * as ns from "./barrel"; type Q=[typeof ns.first.value,typeof ns.second.value]; const result:Q=[1,"x"];',queryFiles);
 const queries=g.queries.filter((q:any)=>q.text.endsWith('.value'));assert.equal(queries.length,2);
 assert.deepEqual(queries.map((q:any)=>q.type),['i32','string']);
 for(const q of queries){assert.equal(q.symbols.length,3);assert.ok(q.symbols.every((sid:number)=>sid>=0));assert.equal(g.binding.symbols[q.symbols[2]].name,'value');assert.equal(g.files[q.module].members[q.node],-1);}
 assert.notEqual(queries[0].symbols[2],queries[1].symbols[2]);
});
test('native type composition leaves constructor selection intact',()=>{
 const g=check('interface I{field:i32;} const object:I={field:1}; class Box<T>{constructor(public value:T){}} const result=new Box<typeof object.field>(1);');
 const query=g.queries.find((q:any)=>q.text==='object.field');assert.ok(query);assert.equal(query.type,'i32');
 assert.equal(g.binding.symbols[query.symbols[1]].name,'field');assert.equal(g.files[query.module].members[query.node],-1);
});
test('native type composition builtin segments have no invented symbol',()=>{
 const g=check('const text="hello"; type Q=typeof text.length;');const q=g.queries.find((q:any)=>q.text==='text.length');assert.ok(q);assert.equal(q.symbols[1],-1);assert.equal(q.type,'number');
});

for(const[name,source,expected]of [
 ['unionQueryArray','let value:number|string=1; type Q=typeof value[]; const result:Q=[1,"x"];','(number|string)[]'],
 ['unionAliasArray','type V=number|string; type Q=V[]; const result:Q=[1,"x"];','(number|string)[]'],
 ['unionQueryFixed','let value:number|string=1; type Q=typeof value[2]; const result:Q=[1,"x"];','(number|string)[2]'],
 ['callableQueryArray','function f(x:number):string{return "x";} type Q=typeof f[]; const result:Q=[(x:number):string=>"a"];','((number)=>string)[]'],
 ['callableQueryFixed','function f(x:number):string{return "x";} type Q=typeof f[1]; const result:Q=[(x:number):string=>"a"];','((number)=>string)[1]'],
 ['unionArrayNested','type V=number|string; type Q=V[][]; const result:Q=[[1,"x"]];','(number|string)[][]'],
] as const)test(`native type composition preserves aggregate precedence: ${name}`,()=>{const g=check(source);assert.equal(namedType(g,'result'),expected);});
test('frontend closure: callable union is represented without changing its return',()=>{const g=check('function f():number{return 1;} type Q=typeof f|string; const result:Q=():number=>2;');assert.equal(namedType(g,'Q'),'(()=>number)|string');});
test('native type composition union arrays reject unrelated elements',()=>error('type V=number|string; const a:V[]=[true];',/incompatible/));

for(const[name,source,expected]of [
 ['callableReturnUnion','type F=(x:number)=>number|string; const result:F=(x:number):number=>x;','(number)=>number|string'],
 ['groupedCallable','type F=((x:number)=>number); const result:F=(x:number):number=>x;','(number)=>number'],
 ['unionOfCallables','type A=()=>number;type B=()=>string;type Q=A|B;const result:Q=():number=>1;','(()=>number)|(()=>string)'],
 ['arrayOfCallableUnion','type A=()=>number;type B=()=>string;type Q=(A|B)[];const result:Q=[():number=>1,():string=>"x"];','((()=>number)|(()=>string))[]'],
 ['queryOfGrouped','const n=1;type Q=(typeof n|string)[];const result:Q=[1,"x"];','(number|string)[]'],
 ['nestedUnionReturn','type A=()=>number|string;type Q=A|boolean;const result:Q=():number=>1;','(()=>number|string)|boolean'],
 ['functionArgumentUnion','type F=(x:number|string)=>boolean;const result:F=(x:number|string):boolean=>true;','(number|string)=>boolean'],
] as const)test(`frontend closure type grammar: ${name}`,()=>{const g=check(source);assert.equal(namedType(g,'result'),expected);});
for(const[name,source]of [
 ['wrongFunctionReturn','type Q=(()=>number)|string;const result:Q=():boolean=>true;'],
 ['wrongReturnUnion','type F=()=>number|string;const result:F=():boolean=>true;'],
 ['wrongUnionArray','type Q=((()=>number)|string)[];const result:Q=[true];'],
] as const)test(`frontend closure rejects incompatible composed types: ${name}`,()=>error(source,/incompatible/));

for(const[name,source,expected]of [
 ['ternaryUnion','const result=true?1:"x";','number|string'],
 ['ternaryFunctionUnion','const a=():number=>1;const b=():string=>"x";const result=true?a:b;','(()=>number)|(()=>string)'],
 ['genericUnionArray','type V<T> =T[];type E=number|string;const result:V<E> =[1,"x"];','(number|string)[]'],
 ['genericCallableUnion','type V<T> =T|string;const result:V<()=>number> =():number=>1;','(()=>number)|string'],
 ['genericFixedUnion','type V<T> =T[2];type E=number|string;const result:V<E> =[1,"x"];','(number|string)[2]'],
] as const)test(`frontend closure preserves inferred composition: ${name}`,()=>{const g=check(source);assert.equal(namedType(g,'result'),expected);});
for(const[name,source]of [
 ['callableGuard','type Q=(()=>number)|string;function f(x:Q):number{if(typeof x=="function")return x();return x.length;}'],
 ['reverseGuard','type Q=(()=>number)|string;function f(x:Q):number{if("function"==typeof x)return x();return x.length;}'],
 ['negativeGuard','type Q=(()=>number)|string;function f(x:Q):number{if(typeof x!="function")return x.length;return x();}'],
 ['numericGuard','function f(x:number|string):number{if(typeof x=="number")return x+1;return x.length;}'],
] as const)test(`frontend closure type guards: ${name}`,()=>check(source));
test('frontend closure rejects callable union without a guard',()=>error('type Q=(()=>number)|string;function f(x:Q):number{return x();}',/no es invocable/));
test('frontend closure preserves captured callback effects across a type guard',()=>error('class Box{}let p:ptr<Box> =new Box();function f(cb:(()=>void)|string):void{if(typeof cb=="function")cb();}const read=ref(p);f(():void=>{const q=move(p);});print(read);',/E4207|E4104|E4210/));

function moduleRecord(g:any,name:string){const record=g.moduleRecords.find((r:any)=>r.file.endsWith('/'+name));assert.ok(record,name);return record;}
function rewriteProject(f:ReturnType<typeof fixture>,name:string,text:string){writeFileSync(join(dirname(f.entry),name),text);}
test('frontend provenance: typed arenas retain module identity and source hash',()=>{
 const source='import {f} from "./lib"; const n=f();';const g=check(source,{'lib.ets':'export function f():number{return 1;}'});
 assert.equal(g.symbolIds.length,g.binding.symbols.length);
 for(const file of g.files){const record=moduleRecord(g,file.file.split('/').at(-1));assert.match(record.id,/^module:[0-9a-f]{64}$/);assert.equal(file.moduleId,record.id);assert.equal(file.sourceHash,record.sourceHash);assert.equal(record.sourceHash,createHash('sha256').update(readFileSync(file.file)).digest('hex'));assert.match(record.interfaceHash,/^[0-9a-f]{64}$/);assert.match(record.semanticKey,/^[0-9a-f]{64}$/);}
 const reference=g.binding.references.find((r:any)=>r.name==='f'&&g.files[r.module].file.endsWith('/main.ets'));assert.ok(reference);const original=g.binding.symbols[reference.target];assert.ok(g.files[original.module].file.endsWith('/lib.ets'));assert.equal(g.symbolIds[reference.symbol],g.symbolIds[reference.target]);
});
test('frontend provenance: cold and warm loads have identical semantic records',()=>{
 const f=fixture('import {f} from "./lib";const n=f();',{'lib.ets':'export function f():number{return 1;}'});const a=run(f);const b=run(f);assert.deepEqual(a.moduleRecords,b.moduleRecords);assert.deepEqual(a.symbolIds,b.symbolIds);
});
test('frontend provenance: module insertion does not renumber persistent nominal identities',()=>{
 const f=fixture('import {C} from "./lib";const c=new C();',{'lib.ets':'export class C{x:number=1;}','other.ets':'export class Other{value:string="x";}'});const a=run(f);rewriteProject(f,'main.ets','import {Other} from "./other";import {C} from "./lib";const c=new C();');const b=run(f);
 assert.deepEqual(moduleRecord(a,'lib.ets'),moduleRecord(b,'lib.ets'));
 const sid=(g:any)=>g.binding.symbols.findIndex((s:any)=>s.name==='C'&&s.kind==='ClassDeclaration');assert.notEqual(sid(a),sid(b));assert.equal(a.symbolIds[sid(a)],b.symbolIds[sid(b)]);
});
test('frontend provenance: ordinary body edits preserve consumer interface inputs',()=>{
 const f=fixture('import {f} from "./lib";export function g():number{return f();}',{'lib.ets':'export function f():number{return 1;}'});const a=run(f);rewriteProject(f,'lib.ets','export function f():number{return 2;}');const b=run(f);
 const old=moduleRecord(a,'lib.ets'),next=moduleRecord(b,'lib.ets');assert.notEqual(old.sourceHash,next.sourceHash);assert.notEqual(old.implementationHash,next.implementationHash);assert.equal(old.interfaceHash,next.interfaceHash);assert.equal(old.requiresBody,false);
 assert.equal(moduleRecord(a,'main.ets').semanticKey,moduleRecord(b,'main.ets').semanticKey);
});
test('frontend provenance: public type changes invalidate inferred consumers',()=>{
 const f=fixture('import {f} from "./lib";export const g=()=>f();',{'lib.ets':'export function f():number{return 1;}'});const a=run(f);rewriteProject(f,'lib.ets','export function f():string{return "x";}');const b=run(f);
 assert.notEqual(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.notEqual(moduleRecord(a,'main.ets').interfaceHash,moduleRecord(b,'main.ets').interfaceHash);assert.notEqual(moduleRecord(a,'main.ets').semanticKey,moduleRecord(b,'main.ets').semanticKey);
});
test('frontend provenance: observable effect changes invalidate a stable signature',()=>{
 const f=fixture('import {f} from "./lib";export function g():number{return f();}',{'lib.ets':'let n=0;export function f():number{return n;}'});const a=run(f);rewriteProject(f,'lib.ets','let n=0;export function f():number{n+=1;return n;}');const b=run(f);assert.notEqual(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.notEqual(moduleRecord(a,'main.ets').semanticKey,moduleRecord(b,'main.ets').semanticKey);
});
test('frontend provenance: generic bodies remain explicit semantic dependencies',()=>{
 const f=fixture('import {id} from "./lib";export function g():number{return id(1);}',{'lib.ets':'export function id<T>(x:T):T{return x;}'});const a=run(f);rewriteProject(f,'lib.ets','export function id<T>(x:T):T{if(true)return x;return x;}');const b=run(f);
 assert.equal(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.equal(moduleRecord(b,'lib.ets').requiresBody,true);assert.ok(moduleRecord(b,'main.ets').bodyDependencies.includes(moduleRecord(b,'lib.ets').id));assert.notEqual(moduleRecord(a,'main.ets').semanticKey,moduleRecord(b,'main.ets').semanticKey);
});
test('frontend provenance: comptime bodies propagate through a reexport barrel',()=>{
 const f=fixture('import {f} from "./barrel";export const n=f();',{'lib.ets':'@comptime function f():number{return 1;}export {f};','barrel.ets':'export {f} from "./lib";'});const a=run(f);rewriteProject(f,'lib.ets','@comptime function f():number{return 2;}export {f};');const b=run(f);
 assert.equal(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.equal(moduleRecord(b,'barrel.ets').requiresBody,true);assert.notEqual(moduleRecord(a,'main.ets').semanticKey,moduleRecord(b,'main.ets').semanticKey);assert.ok(moduleRecord(b,'main.ets').bodyDependencies.includes(moduleRecord(b,'barrel.ets').id));
});
test('frontend provenance: changing a private constant behind a public constant invalidates consumers',()=>{
 const f=fixture('import {N} from "./lib";const a:number[N]=[1];',{'lib.ets':'const value=1;export const N=value;'});const a=run(f);rewriteProject(f,'lib.ets','const value=2;export const N=value;');rewriteProject(f,'main.ets','import {N} from "./lib";const a:number[N]=[1,2];');const b=run(f);assert.equal(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.equal(moduleRecord(b,'lib.ets').requiresBody,true);assert.notEqual(moduleRecord(a,'lib.ets').implementationHash,moduleRecord(b,'lib.ets').implementationHash);
});
test('frontend provenance (#344): literal defaults and literal constants travel in the contract, not the body',()=>{
 const lib='export function f(x:number,name:string="n",xs:number[]=[1,-2]):string{return name;}export const K=3;export const T=`t`;';
 const f=fixture('import {f,K,T} from "./lib";export function g():string{return f(K)+T;}',{'lib.ets':lib});const a=run(f);
 rewriteProject(f,'lib.ets',lib.replace('return name;','const local=name;return local;'));const b=run(f);
 assert.equal(moduleRecord(b,'lib.ets').requiresBody,false);assert.equal(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.equal(moduleRecord(a,'main.ets').semanticKey,moduleRecord(b,'main.ets').semanticKey);
 rewriteProject(f,'lib.ets',lib.replace('="n"','="m"'));const c=run(f);assert.notEqual(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(c,'lib.ets').interfaceHash);assert.notEqual(moduleRecord(a,'main.ets').semanticKey,moduleRecord(c,'main.ets').semanticKey);
 rewriteProject(f,'lib.ets',lib.replace('K=3','K=4'));const d=run(f);assert.notEqual(moduleRecord(a,'main.ets').semanticKey,moduleRecord(d,'main.ets').semanticKey);
 rewriteProject(f,'lib.ets','function n():string{return "n";}export function f(x:number,name:string=n()):string{return name;}export const K=3;export const T=`t`;');assert.equal(moduleRecord(run(f),'lib.ets').requiresBody,true);
});
test('frontend provenance: invalid programs never publish reusable semantic keys',()=>{
 const g=run(fixture('const n:number="x";'),1);assert.ok(g.moduleRecords.length>0);for(const record of g.moduleRecords){assert.equal(record.interfaceHash,'');assert.equal(record.implementationHash,'');assert.equal(record.semanticKey,'');assert.match(record.id,/^module:/);}
});

test('frontend provenance: private helper body edits preserve later declaration identities',()=>{
 const f=fixture('import {f} from "./lib";export function g():number{return f();}',{'lib.ets':'function helper():number{return 1;}export function f():number{return helper();}'});const a=run(f);rewriteProject(f,'lib.ets','function helper():number{const local=2;return local;}export function f():number{return helper();}');const b=run(f);
 assert.equal(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.equal(moduleRecord(a,'main.ets').semanticKey,moduleRecord(b,'main.ets').semanticKey);
});
test('module interface (#177): exports list name, kind, type and a per-export contract hash',()=>{
 const g=run(fixture('import {f} from "./lib";export function g():number{return f(1);}',{'lib.ets':'export type Id=number;export function f(x:number):number{return x;}export function id<T>(x:T):T{return x;}export class C{v:number=1;}'}));
 const lib=moduleRecord(g,'lib.ets');assert.deepEqual(lib.exports.map((e:any)=>[e.name,e.kind]),[['C','value'],['Id','type'],['f','value'],['id','value']]);
 for(const e of lib.exports)assert.match(e.contractHash,/^[0-9a-f]{64}$/);
 assert.equal(lib.exports.find((e:any)=>e.name==='id').requiresBody,true);assert.equal(lib.exports.find((e:any)=>e.name==='f').requiresBody,false);
});
test('module interface (#177): a body edit keeps interfaceHash and every contract hash',()=>{
 const f=fixture('import {f} from "./lib";export function g():number{return f(1);}',{'lib.ets':'export function f(x:number):number{return x;}export function h():string{return "a";}'});const a=run(f);
 rewriteProject(f,'lib.ets','export function f(x:number):number{if(x>100)return x;return x;}export function h():string{return "a";}');const b=run(f);
 const before=moduleRecord(a,'lib.ets'),after=moduleRecord(b,'lib.ets');assert.notEqual(before.sourceHash,after.sourceHash);assert.equal(before.interfaceHash,after.interfaceHash);assert.deepEqual(before.exports,after.exports);
});
test('module interface (#177): a signature change only changes that export contract',()=>{
 const f=fixture('import {f} from "./lib";export function g():number{return 1;}',{'lib.ets':'export function f(x:number):number{return x;}export function h():string{return "a";}'});const a=run(f);
 rewriteProject(f,'lib.ets','export function f(x:number,y:number):number{return x+y;}export function h():string{return "a";}');const b=run(f);
 const before=moduleRecord(a,'lib.ets'),after=moduleRecord(b,'lib.ets'),entry=(r:any,n:string)=>r.exports.find((e:any)=>e.name===n);
 assert.notEqual(before.interfaceHash,after.interfaceHash);assert.notEqual(entry(before,'f').contractHash,entry(after,'f').contractHash);assert.equal(entry(before,'h').contractHash,entry(after,'h').contractHash);
});
test('module interface (#177): an inferred effect change changes the contract and interfaceHash',()=>{
 const f=fixture('import {f} from "./lib";export function g():number{return f();}',{'lib.ets':'let n=0;export function f():number{return n;}'});const a=run(f);
 rewriteProject(f,'lib.ets','let n=0;export function f():number{n+=1;return n;}');const b=run(f);
 assert.notEqual(moduleRecord(a,'lib.ets').exports[0].contractHash,moduleRecord(b,'lib.ets').exports[0].contractHash);assert.notEqual(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);
});
test('module interface (#177): a generic signature change changes interfaceHash; its body edit marks requiresBody',()=>{
 const f=fixture('import {id} from "./lib";export const n=id(1);',{'lib.ets':'export function id<T>(x:T):T{return x;}'});const a=run(f);
 rewriteProject(f,'lib.ets','export function id<T,U=number>(x:T):T{return x;}');const b=run(f);
 assert.notEqual(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);assert.equal(moduleRecord(b,'lib.ets').exports[0].requiresBody,true);
});
test('frontend provenance: variant node numbers do not enter public fingerprints',()=>{
 const f=fixture('import {make} from "./lib";const value=make();',{'lib.ets':'function helper():number{return 1;}export union U=A(number)|B;export const make=()=>A(helper());'});const a=run(f);rewriteProject(f,'lib.ets','function helper():number{const local=2;return local;}export union U=A(number)|B;export const make=()=>A(helper());');const b=run(f);
 assert.equal(moduleRecord(a,'lib.ets').interfaceHash,moduleRecord(b,'lib.ets').interfaceHash);
});

for(const[name,source]of [
 ['aggregate','class C{x:number;y:string;}const c=new C(1,"x");'],
 ['empty','class C{}const c=new C();'],
 ['defaults','class C{x:number=1;}const c=new C();'],
 ['staticExcluded','class C{static x:number=1;y:string;}const c=new C("x");'],
 ['named','class C{x:number;y:string;}const c=new C(y:"x",x:1);'],
 ['genericExplicit','class C<T>{value:T;}const c=new C<number>(1);'],
 ['genericInferred','class C<T>{value:T;}const c=new C(1);'],
 ['ownerMove','class B{}class C{p:ptr<B>;}let p:ptr<B> = new B();const c=new C(move(p));'],
 ['ownerFresh','class B{}class C{p:ptr<B>;}const c=new C(new B());'],
] as const)test(`frontend parity composition constructor accepts ${name}`,()=>check(source));
for(const[name,source,pattern]of [
 ['missing','class C{x:number;}const c=new C();',/Aridad/],
 ['extra','class C{x:number;}const c=new C(1,2);',/sobrante|Aridad/],
 ['wrongType','class C{x:number;}const c=new C("x");',/incompatible/],
 ['defaultsArguments','class C{x:number=1;}const c=new C(2);',/no admite argumentos/],
 ['duplicate','class C{x:number;y:string;}const c=new C(x:1,x:2);',/duplicado/],
 ['unknown','class C{x:number;}const c=new C(missing:1);',/desconocido/],
 ['ownerCopy','class B{}class C{p:ptr<B>;}let p:ptr<B> = new B();const c=new C(p);',/E4101/],
 ['ownerUseAfterMove','class B{}class C{p:ptr<B>;}let p:ptr<B> = new B();const c=new C(move(p));print(p);',/E4102/],
 ['uninitializedOwner','class B{}class C{x:number=1;p:ptr<B>;}const c=new C();',/E4100/],
] as const)test(`frontend parity composition constructor rejects ${name}`,()=>error(source,pattern));
test('frontend parity composition constructors publish field and argument correspondence',()=>{
 const g=check('class C{x:i32;y:string;}const c=new C(y:"x",x:1);');const file=g.files[0];const id=file.ast.nodes.findIndex((n:any)=>n.kind==='NewExpression');assert.equal(file.constructionFields[id].length,2);assert.deepEqual(file.constructionFields[id].map((sid:number)=>g.binding.symbols[sid].name),['x','y']);assert.equal(file.signatures[id],`(i32,string)=>${namedType(g,'c')}`);const args=file.ast.nodes[id].edges.filter((e:any)=>e.role==='args');assert.deepEqual(args.map((e:any)=>file.argumentParameters[e.node]),[1,0]);
});

for(const [name,source] of Object.entries({
  tags:'const r:Result<number,string> =ok(3);const k:string=r.kind;const b:boolean=r.ok;',
  kindMatch:'const r:Result<number,boolean> =ok(3);const n:number=match(r,"kind",[when("Ok",(v:Result<number,boolean>):number=>1),when("Err",(v:Result<number,boolean>):number=>2)]);',
  okMatch:'const r:Result<number,string> =err("oops");const n:number=match(r,"ok",[when(true,():number=>1),when(false,():number=>2)]);'
}))test(`frontend parity Result discriminator ${name}`,()=>check(source));
for(const name of ['kind','ok'])test(`frontend parity Result discriminator rejects assignment ${name}`,()=>error(`let r:Result<number,string> =ok(3);r.${name}=${name==='kind'?'"Err"':'false'};`,/discriminador.*inmutable/));
for(const [name,body,expected] of [
  ['okKind','const r:Result<number,string> =ok(3);return r.kind=="Ok"?1:0;',1],
  ['errKind','const r:Result<number,string> =err("oops");return r.kind=="Err"?1:0;',1],
  ['okTag','const r:Result<number,string> =ok(3);return r.ok?1:0;',1],
  ['errTag','const r:Result<number,string> =err("oops");return r.ok?1:0;',0]
] as const)test(`frontend parity Result discriminator comptime ${name}`,()=>constantNumberResult(body,expected));

for(const [name,source] of Object.entries({
  map:'const o:Optional<number> =optionalSome(3);const r:Optional<string> =o.map((n:number):string=>"n"+n);',
  inferred:'const o:Optional<number> =optionalSome(3);const r=o.map((n:number)=>n*2);const n:number=r.value();',
  explicit:'const o:Optional<number> =optionalSome(3);const r=o.map<f32>((n:number):number=>n);',
  andThen:'const o:Optional<number> =optionalSome(3);const r:Optional<string> =o.andThen((n:number):Optional<string> =>optionalSome("n"+n));',
  orElse:'const o:Optional<number> =optionalNone<number>();const r:Optional<number> =o.orElse(optionalSome(7));'
}))test(`frontend parity Optional methods ${name}`,()=>check(source));
for(const [name,source,pattern] of [
  ['arity','const o:Optional<number> =optionalSome(3);o.map();',/callback/],
  ['notCallback','const o:Optional<number> =optionalSome(3);o.map(1);',/callback/],
  ['wrongInput','const o:Optional<number> =optionalSome(3);o.map((n:string):number=>1);',/incompatible/],
  ['wrongOutput','const o:Optional<number> =optionalSome(3);const r:Optional<number> =o.map((n:number):string=>"x");',/incompatible/],
  ['andThenOutput','const o:Optional<number> =optionalSome(3);o.andThen((n:number):number=>n);',/devuelva Optional/],
  ['fallback','const o:Optional<number> =optionalSome(3);o.orElse(optionalSome("x"));',/incompatible/]
] as const)test(`frontend parity Optional methods rejects ${name}`,()=>error(source,pattern));
for(const [name,body,expected] of [
  ['mapSome','const o:Optional<number> =optionalSome(3);return o.map((n:number):number=>n*2).value();',6],
  ['mapNone','let calls=0;const o:Optional<number> =optionalNone<number>();const r=o.map((n:number):number=>{calls+=1;return n;});return calls+(r.isEmpty()?10:0);',10],
  ['andThenSome','const o:Optional<number> =optionalSome(3);return o.andThen((n:number):Optional<number> =>optionalSome(n+1)).value();',4],
  ['andThenNone','let calls=0;const o:Optional<number> =optionalNone<number>();const r=o.andThen((n:number):Optional<number> =>{calls+=1;return optionalSome(n);});return calls+(r.isEmpty()?10:0);',10],
  ['fallbackSome','const o:Optional<number> =optionalSome(3);return o.orElse(optionalSome(7)).value();',3],
  ['fallbackNone','const o:Optional<number> =optionalNone<number>();return o.orElse(optionalSome(7)).value();',7],
  ['mapF32','const o:Optional<number> =optionalSome(16777217);return o.map<f32>((n:number):number=>n).value();',16777216]
] as const)test(`frontend parity Optional methods comptime ${name}`,()=>constantNumberResult(body,expected));
for(const [name,source,pattern] of [
 ['ownerCopy','class B{}let o:Optional<ptr<B>> =optionalSome(new B());o.map((p:ptr<B>):number=>1);',/E4101/],
 ['borrowedCapture','class B{}let p:ptr<B> =new B();const o:Optional<number> =optionalSome(1);const read=ref(p);o.map((n:number):number=>{const q=move(p);return n;});print(read);',/E4207|E4104|E4210/],
 ['conditionalMove','class B{}let p:ptr<B> =new B();const o:Optional<number> =optionalSome(1);o.map((n:number):number=>{const q=move(p);return n;});print(p);',/E4102|E4103|E4104/]
] as const)test(`frontend parity Optional methods safety ${name}`,()=>error(source,pattern));
test('frontend parity Optional methods executes callback at most once',()=>check('class B{}let p:ptr<B> =new B();const o:Optional<number> =optionalSome(1);o.map((n:number):number=>{const q=move(p);return n;});'));

for(const [name,source] of Object.entries({
  string:'const o:Optional<string> =optionalSome("abc");const r:Optional<string> =o?.slice(0,1);',
  generic:'class Box<T>{value:T;get():T{return this.value;}}const o:Optional<Box<number>> =optionalSome(new Box(3));const r:Optional<number> =o?.get();',
  void:'let o:Optional<number[]> =optionalSome([1]);o?.push(2);',
  nested:'const o:Optional<string> =optionalSome("abc");const r:Optional<string> =o?.slice(0,1)?.toUpperCase();',
}))test(`frontend closure optional call accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
  ['receiver','const s="a";s?.toUpperCase();',/requiere Optional/],
  ['argument','const o:Optional<string> =optionalSome("abc");o?.charAt("x");',/incompatible/],
  ['member','const o:Optional<string> =optionalSome("abc");o?.absent();',/miembro/],
  ['moveJoin','class B{}class C{f(p:ptr<B>):number{return 1;}}let p:ptr<B> =new B();const o:Optional<C> =optionalNone<C>();o?.f(move(p));print(p);',/E4103|E4102/],
] as const)test(`frontend closure optional call rejects ${name}`,()=>error(source,pattern));
for(const [name,body,expected] of [
  ['present','const o:Optional<string> =optionalSome("abc");return o?.slice(0,1).value().length;',1],
  ['absent','let n=0;const o:Optional<string> =optionalNone<string>();const r=o?.slice(n+=1,2);return n+(r.isEmpty()?10:0);',10],
  ['argumentsOnce','let n=0;const o:Optional<string> =optionalSome("abc");const r=o?.slice(n+=1,n+=1);return n+r.value().length;',3],
  ['nested','const o:Optional<string> =optionalSome("abc");return o?.slice(0,1)?.toUpperCase().value()=="A"?1:0;',1],
  ['propertyNone','const o:Optional<string> =optionalNone<string>();return o?.length.isEmpty()?1:0;',1],
] as const)test(`frontend closure optional call comptime ${name}`,()=>constantNumberResult(body,expected));
test('frontend closure optional call publishes unwrapped receiver and signature',()=>{
 const g=check('const o:Optional<string> =optionalSome("abc");const r=o?.charAt(1);');const f=g.files[0];const id=f.ast.nodes.findIndex((n:any)=>n.kind==='MemberCallExpression');assert.equal(f.receivers[id],'string');assert.equal(f.types[id],'Optional<string>');assert.equal(f.signatures[id],'(number)=>string');
});

for(const [name,source] of Object.entries({
  primitive:'function f(x:ref<number>):void{x=x+1;}let n=1;f(n);',
  forwarding:'function inc(x:ref<number>):void{x+=1;}function f(x:ref<number>):void{inc(x);}let n=1;f(n);',
  named:'function f(x:ref<number>,y:number):void{x=y;}let n=1;f(y:2,x:n);',
  class:'class B{x:number=1;}function f(b:ref<B>):void{b.x=2;}let b=new B();f(b);',
  method:'class C{f(n:ref<number>):void{n+=1;}}const c=new C();let n=1;c.f(n);',
  owner:'class B{x:number=1;}function f(p:ref<ptr<B>>):void{print(p.x);}let p:ptr<B> =new B();f(p);print(p);',
}))test(`frontend closure ref parameter accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
  ['constant','function f(n:ref<number>):void{n=1;}const n=0;f(n);',/inmutable|constante/],
  ['temporary','function f(n:ref<number>):void{n=1;}f(1);',/lvalue|variable mutable/],
  ['wrongType','function f(n:ref<number>):void{n=1;}let n="x";f(n);',/firma/],
  ['async','async function f(n:ref<number>):Promise<void>{n=1;}',/E4204/],
  ['alias','function f(n:ref<number>,m:ref<number>):void{n=1;m=2;}let n=0;f(n,n);',/E4206/],
] as const)test(`frontend closure ref parameter rejects ${name}`,()=>error(source,pattern));
// #220: mover desde un ref<ptr<T>> está prohibido (E4100), así que el que llama
// no puede quedarse con un ptr movido; y pasar por ref con un préstamo vivo es E4207.
for(const [name,source,pattern] of [
  ['borrow','class B{}function f(p:ref<ptr<B>>):void{}let p:ptr<B> =new B();const r=constRef(p);f(p);print(r);',/E4207/],
  ['moved','class B{}function f(p:ref<ptr<B>>):void{const q=move(p);}let p:ptr<B> =new B();f(p);print(p);',/E4100/],
  ['reborrow','class B{}function g(p:ref<ptr<B>>):void{const q=move(p);}function f(p:ref<ptr<B>>):void{g(p);print(p);}let p:ptr<B> =new B();f(p);',/E4100/],
] as const)test(`frontend closure ref parameter rejects ${name} (#220)`,()=>error(source,pattern));
for(const [name,body,expected] of [
 ['composition','class C{x:number;y:number;}const c=new C(2,3);return c.x+c.y;',5],
 ['named','class C{x:number;y:number;}const c=new C(y:2,x:3);return c.x*10+c.y;',32],
 ['defaults','class C{x:number=2;y:number=this.x+1;}const c=new C();return c.y;',3],
 ['constructor','class C{x:number;constructor(n:number){this.x=n+1;}}const c=new C(2);return c.x;',3],
 ['parameterProperty','class C{constructor(public n:number){}}const c=new C(7);return c.n;',7],
 ['method','class C{x:number=2;f(n:number):number{return this.x+n;}}const c=new C();return c.f(3);',5],
 ['mutation','class C{x:number=2;inc():void{this.x+=1;}}let c=new C();c.inc();return c.x;',3],
 ['generic','class C<T>{x:T;get():T{return this.x;}}const c=new C<number>(7);return c.get();',7],
 ['optional','class C{x:number=3;f(n:number):number{return this.x+n;}}const o:Optional<C> =optionalSome(new C());return o?.f(4).value();',7],
 ['optionalNone','class C{f(n:number):number{return n;}}let n=0;const o:Optional<C> =optionalNone<C>();const r=o?.f(n+=1);return n+(r.isEmpty()?1:0);',1],
] as const)test(`frontend closure comptime class ${name}`,()=>constantNumberResult(body,expected));
for(const [name,source] of Object.entries({
 owner:'class B{}function id<T>(x:T):T{return move(x);}let p:ptr<B> =new B();const q=id(move(p));',
 borrowed:'class B{x:number=1;}function f<T>(x:constRef<T>):number{return 1;}let p:ptr<B> =new B();print(f<B>(p));',
 out:'function f<T>(x:ref<T>,y:T):void{x=y;}let n=1;f(n,2);',
 nested:'function f<T>(xs:Optional<T[]>):T[]{return xs.value();}const xs:number[]=f(optionalSome([1,2]));',
 callback:'function f<T>(cb:()=>T):T{return cb();}const n:number=f(():number=>1);',
 contextual:'function f<T>():Optional<T>{return optionalNone<T>();}const o:Optional<number> =f();',
}))test(`frontend closure generic composition accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
 ['ownerCopy','class B{}function id<T>(x:T):T{return x;}let p:ptr<B> =new B();const q=id(move(p));',/E4101/],
 ['ownerTwice','class B{}function f<T>(x:T):void{const a=move(x);const b=move(x);}let p:ptr<B> =new B();f(move(p));',/E4102/],
 ['ownerCapture','class B{}function f<T>(x:T):void{const cb=():T=>x;}let p:ptr<B> =new B();f(move(p));',/E4209|E4210|E4101/],
 ['borrowCopy','class B{}function id<T>(x:T):T{return x;}let p:ptr<B> =new B();const r=constRef(p);const q:ptr<B> =id(r);',/E4101|incompatible/],
] as const)test(`frontend closure generic composition rejects ${name}`,()=>error(source,pattern));

function etsGenerator(code:string){return `@etsgen function emit():string{return ${JSON.stringify(code)};}`;}
for(const [name,source] of Object.entries({
 empty:etsGenerator('')+'emit();',
 function:etsGenerator('function generated(n:number):number{return n+1;}print(generated(1));')+'emit();',
 repeated:etsGenerator('const n=1;print(n);')+'const n="caller";emit();emit();print(n);',
 local:etsGenerator('print(base);')+'function f():void{const base=3;emit();}f();',
 capture:etsGenerator('const n=etsCapture("n")+1;print(n);')+'const n=3;emit();',
 publication:etsGenerator('@etsPublish function answer(n:number):number{return n+1;}')+'emit();print(answer(n:3));',
 publishedBefore:etsGenerator('@etsPublish function answer(n:number):number{return n+1;}')+'print(answer(n:3));emit();',
 nested:'@etsgen function child():string{return "@etsPublish const answer=7;";}'+etsGenerator('child();print(answer);')+'emit();print(answer);',
 definition:'const base=7;'+etsGenerator('print(etsDefinition("base"));')+'function f():void{const base="wrong";emit();}f();',
 typeHygiene:etsGenerator('interface I{x:number;}const i:I={x:1};print(i.x);')+'interface I{y:string;}emit();emit();',
}))test(`frontend closure etsgen accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
 ['parse',etsGenerator('const x=;')+'emit();',/ETSGEN_GENERATED_PARSE/],
 ['type',etsGenerator('const n:number="x";')+'emit();',/incompatible/],
 ['private',etsGenerator('const secret=1;')+'emit();print(secret);',/secret/],
 ['collision',etsGenerator('@etsPublish const n=1;')+'const n=2;emit();',/duplicad/],
 ['argument','@etsgen function emit(n:number):string{return "";}emit("x");',/firma/],
 ['context',etsGenerator('')+'const x=emit();',/ETSGEN_INVALID_CONTEXT/],
 ['capture',etsGenerator('print(etsCapture("absent"));')+'emit();',/ETSGEN_GENERATED_HYGIENE/],
 ['recursive','@etsgen function emit():string{return "emit();";}emit();',/ETSGEN_RECURSION_LIMIT/],
 ['export',etsGenerator('export const n=1;')+'emit();',/ETSGEN_GENERATED_HYGIENE/],
] as const)test(`frontend closure etsgen rejects ${name}`,()=>{const g=run(fixture(source),1);assert.ok(g.diagnostics.some((d:any)=>pattern.test(`${d.code}: ${d.message}`)),JSON.stringify(g.diagnostics));});
test('frontend closure etsgen publishes generated source and typed AST provenance',()=>{
 const g=check(etsGenerator('const n:i32=7;print(n);')+'emit();');assert.equal(g.generatedSources.length,1);assert.equal(g.generatedSources[0].module,0);assert.equal(g.generatedSources[0].source,'const n:i32=7;print(n);');const f=g.files[0];const id=f.ast.nodes.findIndex((n:any)=>n.kind==='VariableDeclaration'&&n.attributes.some((a:any)=>a.name==='generatedOriginalName'&&a.value==='n'));assert.ok(id>=0);assert.equal(f.types[id],'i32');assert.ok(f.ast.nodes[id].attributes.some((a:any)=>a.name==='generatedSource'&&a.value===g.generatedSources[0].id));assert.ok(g.moduleRecords[0].semanticKey);
});
test('frontend closure etsgen keeps module definition references behind imports',()=>{
 check('import {emit} from "./lib";const base="caller";emit();',{'lib.ets':'import {helper as hidden} from "./dep";const base=7;@etsgen export function emit():string{return "print(etsDefinition(\\\"hidden\\\",etsDefinition(\\\"base\\\")));";}','dep.ets':'export function helper(n:number):number{return n+1;}'});
});
test('frontend closure etsgen imports generated published exports',()=>{
 check('import {answer} from "./lib";print(answer(3));',{'lib.ets':etsGenerator('@etsPublish function answer(n:number):number{return n+1;}')+'emit();export {answer};'});
});
test('frontend closure etsgen reports original call and generated semantic span',()=>{
 const source=etsGenerator('const good=1;\nconst bad:string=1;')+'\nemit();';const g=run(fixture(source),1);const d=g.diagnostics.find((d:any)=>d.phase==='checker'&&/incompatible/.test(d.message));assert.ok(d);assert.equal(d.line,2);assert.equal(d.generated.line,2);assert.equal(d.generated.sourceId,g.generatedSources[0].id);assert.equal(g.generatedSources[0].source,'const good=1;\nconst bad:string=1;');
});
test('frontend closure etsgen reports generated parser span',()=>{
 const g=run(fixture(etsGenerator('const good=1;\nconst bad=;')+'\nemit();'),1);assert.ok(g.generatedSources.length);assert.ok(g.diagnostics.some((d:any)=>d.code==='ETSGEN_GENERATED_PARSE'&&d.line===2&&d.generated.line===2));
});
test('frontend closure etsgen uses generated lexical order for borrows',()=>{
 check(etsGenerator('class B{x:number=1;}let b=new B();const a=constRef(b);print(a.x);b.x=2;const c=constRef(b);print(c.x);')+'function run():void{emit();}run();');
});
for(const [name,source] of Object.entries({
 metadata:'@cppgen function emit():string{return "opaque backend text";}emit();',
 imported:'import {emit} from "./lib";emit();',
}))test(`frontend closure opaque backend contract accepts ${name}`,()=>check(source,name==='imported'?{'lib.ets':'@cppgen export function emit():string{return "opaque";}'}:{}));
for(const [name,source,pattern] of [
 ['value','@cppgen function emit():string{return "opaque";}const s=emit();',/sentencia opaca/],
 ['escape','@cppgen function emit():string{return "opaque";}const f=emit;',/llamada directa/],
 ['borrow','class B{}@cppgen function emit():string{return "opaque";}function f():void{let b=new B();const r=constRef(b);emit();print(r);}',/E4104/],
 ['comptime','@cppgen function emit():string{return "opaque";}const s=comptime(():number=>{emit();return 1;});',/COMPTIME_FORBIDDEN_EFFECT/],
] as const)test(`frontend closure opaque backend contract rejects ${name}`,()=>error(source,pattern));
test('frontend closure opaque backend contract publishes unknown external effects',()=>{
 const g=check('@cppgen function emit():string{return "opaque backend text";}function f():void{emit();}f();');const entry=g.decorators.find((d:any)=>d.name==='cppgen');assert.ok(entry);assert.ok(g.effects.some((e:any)=>e.node===entry.target&&e.unknown&&e.external));const file=g.files[0];const id=file.ast.nodes.findIndex((n:any)=>n.kind==='CallExpression'&&n.attributes.some((a:any)=>a.name==='callee'&&a.value==='emit'));assert.equal(file.types[id],'void');assert.equal(file.constantStates[id],'');assert.deepEqual(g.generatedSources,[]);
});

for(const [name,source] of Object.entries({
 asyncFiles:'import fs from "estatic:fs"; async function f():Promise<void>{const a=await fs.readFile("x");const b=await fs.writeFile("x","y");}',
 cancellation:'const source=createCancellation();const token=cancellationToken(source);cancel(source);const done:boolean=isCancelled(token);',
 network:'import net from "estatic:net"; async function f():Promise<void>{const server=net.listen(80,"localhost");if(server.isOk()){const r=await server.value().accept();}}',
 fs:'import process from "estatic:process"; import path from "estatic:path"; import fs from "estatic:fs"; const r=fs.readFileSync("x");const n:string=path.basename("x");const args:string[]=process.argv;',
 timer:'const callback=():void=>{};const timer:Timer=setTimeout(callback,1);cancelTimer(timer);const alive:boolean=timer.valid();',
 http:'import http from "estatic:http"; const app=http.express();app.get("/",(req:Request,res:Response):void=>{res.status(200).send(req.path());});app.listen(8080);',
 terminal:'const a:boolean=console.writeLine("x");const columns:number=console.columns();console.moveTo(1,2);',
 size:'const m=new Map<string,number>();const n:number=m.size();const s=new Set<number>();print(s.size());',
}))test(`frontend closure runtime catalog accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
 ['arity','createCancellation(1);',/builtin compatible/],
 ['argument','cancel(1);',/builtin compatible/],
 ['callback','setTimeout((n:number):void=>{},1);',/builtin compatible/],
 ['timeout sentinel','import { timeout } from "estatic:async";async function w():Promise<number>{return 1;}async function f():Promise<void>{await timeout(w(),1,"x");}',/Ninguna firma compatible/],
 ['comptimeIO','const n=comptime(():string=>compilerRoot());',/COMPTIME_FORBIDDEN_EFFECT/],
] as const)test(`frontend closure runtime catalog rejects ${name}`,()=>error(source,pattern));
// Ya no son globales ni tipos del compilador: los rechaza el binder.
for(const name of ["etsNetSyncEcho","etsNetSyncLarge","compileCpp","syntaxTreeJson","syntaxTreeRecords","validateSyntax","estaticAstRecords","estaticTypedAstJson","estaticTypedAstRecords","timeout","retry"])test(`retired global ${name} is unknown`,()=>{const g=run(fixture(`print(${name});`),1);assert.ok(g.diagnostics.some((d:any)=>d.code==="E2001"&&d.message.includes(name)),JSON.stringify(g.diagnostics));});
for(const name of ["FsWatcher","FsEvent"])test(`retired type ${name} is unknown`,()=>{const g=run(fixture(`function f(value:${name}):void{}`),1);assert.ok(g.diagnostics.some((d:any)=>d.message.includes(name)),JSON.stringify(g.diagnostics));});
for(const [name,source] of Object.entries({
 map:'const o:Optional<number> =optionalSome(3);const r:Optional<string> =optionalMap(o,(n:number):string=>"n"+n);',
 andThen:'const o:Optional<number> =optionalSome(3);const r:Optional<number> =optionalAndThen(o,(n:number):Optional<number> =>optionalSome(n+1));',
 abi:'@cpp_name("external_name") function f(n:number):number;const n:number=f(1);',
 typeABI:'@cpp_type("ExternalType") interface I{x:number;@cpp_name("external_method") f():number;}function f(i:I):number{return i.f();}',
 backend:'import http from "estatic:http"; @cpp_drogon let server:Server=http.createServer();server.listen(8080);',
}))test(`frontend closure runtime aliases and ABI accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
 ['mapArgument','optionalMap(1,(n:number):number=>n);',/requiere Optional/],
 ['mapCallback','optionalMap(optionalSome(1),(n:string):string=>n);',/incompatible/],
 ['abiArgument','@cpp_name(1) function f():void;',/literal string|nombre externo/],
 ['abiScope','@cpp_type("x") function f():void{}',/declaración compatible/],
 ['backendType','@cpp_drogon let n=1;',/variable Server/],
] as const)test(`frontend closure runtime aliases and ABI rejects ${name}`,()=>error(source,pattern));
for(const [name,body,expected] of [
 ['map','return optionalMap(optionalSome(3),(n:number):number=>n+1).value();',4],
 ['andThen','return optionalAndThen(optionalSome(3),(n:number):Optional<number> =>optionalSome(n+1)).value();',4],
 ['none','let n=0;const r=optionalMap(optionalNone<number>(),(x:number):number=>{n+=1;return x;});return n+(r.isEmpty()?1:0);',1],
] as const)test(`frontend closure runtime aliases and ABI comptime ${name}`,()=>constantNumberResult(body,expected));
for(const [name,source] of Object.entries({
 string:'function f(x:number|string):number{if(x instanceof string)return x.length;return x+1;}print(f("x"));',
 number:'function f(x:number|string):number{if(x instanceof number)return x+1;return x.length;}print(f(3));',
 boolean:'function f(x:boolean|string):boolean{if(x instanceof boolean)return x;return false;}',
 class:'class C{x:number=1;}function f(x:C|string):number{if(x instanceof C)return x.x;return x.length;}',
 generic:'class C<T>{value:T;}const c=new C(1);if(c instanceof C<number>)print(c.value);',
}))test(`frontend closure instanceof primitives accepts ${name}`,()=>check(source));
for(const [name,body,expected] of [
 ['number','const n:number|string=3;return n instanceof number?1:0;',1],
 ['string','const n:number|string="s";return n instanceof string?1:0;',1],
 ['class','class C{x:number=1;}const c:C|string=new C();return c instanceof C?1:0;',1],
 ['otherClass','class A{}class B{}const a=new A();return a instanceof B?1:0;',0],
] as const)test(`frontend closure instanceof primitives comptime ${name}`,()=>constantNumberResult(body,expected));
test('frontend closure overload ranking prefers concrete signatures over generic fallback',()=>{
 const g=check('function f(x:number):number{return 1;}function f(x:string):string{return "x";}function f<T>(x:T):boolean{return true;}const n:number=f(1);const s:string=f("x");const b:boolean=f(true);');assert.deepEqual(types(g,'CallExpression'),['number','string','boolean']);
});
test('frontend closure overload ranking retains equal numeric ambiguity',()=>error('function f(x:number):number{return x;}function f(x:i32):i32{return x;}f(1);',/ambigua/));
for(const [name,source,pattern] of [
 ['readonly','interface I{x:number;}class B{x:number=1;}function f<T extends I>(x:T):void{x.x=2;}function run():void{let b=new B();const r=constRef(b);f(r);}run();',/E4300/],
 ['returnBorrow','class B{}function f<T>(x:T):T{return x;}let b=new B();const r=f(constRef(b));',/E4203/],
 ['borrowThenMove','class B{}let p:ptr<B> =new B();function f<T>(x:T):void{const q=move(p);print(x);}f(constRef(p));',/E4207/],
 ['mutableAliasing','class B{x:number=1;}function f<T>(a:T,b:T):void{}let b=new B();f(ref(b),ref(b));',/E4206/],
] as const)test(`frontend closure generic borrow contract rejects ${name}`,()=>error(source,pattern));
test('frontend closure generic borrow contract permits a readonly constrained view',()=>check('interface I{x:number;}class B{x:number=1;}function f<T extends I>(x:T):number{return x.x;}function run():void{let b=new B();const r=constRef(b);print(f(r));}run();'));
for(const [name,source] of Object.entries({
 direct:'class B{}function f<...T>(...values:T):void{}let p:ptr<B> =new B();f(move(p));',
 fresh:'class B{}function f<...T>(...values:T):void{}f(new B());',
 mixed:'class B{}function f<...T>(...values:T):void{}let p:ptr<B> =new B();f(1,move(p),"x");',
 forwarding:'class B{}function sink<...T>(...values:T):void{}function forward<...T>(...values:T):void{sink(...move(values));}let p:ptr<B> =new B();forward(move(p));',
 read:'class B{}function f<...T>(...values:T):void{print(values);}let p:ptr<B> =new B();f(move(p));',
}))test(`frontend closure owning packs accepts ${name}`,()=>check(source));
for(const [name,source,pattern] of [
 ['copy','class B{}function f<...T>(...values:T):void{}let p:ptr<B> =new B();f(p);',/E4101/],
 ['usedAfter','class B{}function f<...T>(...values:T):void{}let p:ptr<B> =new B();f(move(p));print(p);',/E4102/],
 ['forwardCopy','class B{}function sink<...T>(...values:T):void{}function f<...T>(...values:T):void{sink(...values);}let p:ptr<B> =new B();f(move(p));',/E4101/],
 ['forwardTwice','class B{}function sink<...T>(...values:T):void{}function f<...T>(...values:T):void{sink(...move(values));sink(...move(values));}let p:ptr<B> =new B();f(move(p));',/E4102/],
 ['borrow','class B{}function f<...T>(...values:T):void{}let b=new B();f(constRef(b));',/E4203/],
] as const)test(`frontend closure owning packs rejects ${name}`,()=>error(source,pattern));
test('frontend closure owning packs publish element positions',()=>{const g=check('class B{}function f<...T>(...values:T):void{}let p:ptr<B> =new B();f(1,move(p),"x");');const file=g.files[0];const id=file.ast.nodes.findIndex((n:any)=>n.kind==='CallExpression'&&n.attributes.some((a:any)=>a.name==='callee'&&a.value==='f'));const args=file.ast.nodes[id].edges.filter((e:any)=>e.role==='args');assert.deepEqual(args.map((e:any)=>file.argumentParameters[e.node]),[0,0,0]);assert.deepEqual(args.map((e:any)=>file.argumentElements[e.node]),[0,1,2]);});
for(const [name,body,expected] of [
 ['value','return match(1,[when(1,():number=>7),otherwise(():number=>0)]);',7],
 ['fallback','return match(2,[when(1,():number=>7),otherwise(():number=>3)]);',3],
 ['subject','return match(2,[otherwise((n:number):number=>n+1)]);',3],
 ['type','const v:number|string="abc";return match(v,[whenType<number>((n:number):number=>n),whenType<string>((s:string):number=>s.length)]);',3],
 ['resultKind','const r:Result<number,string> =ok(3);return match(r,"kind",[when("Ok",(x:Result<number,string>):number=>x.value()),when("Err",():number=>0)]);',3],
 ['resultOk','const r:Result<number,string> =err("x");return match(r,"ok",[when(true,():number=>3),when(false,():number=>7)]);',7],
 ['union','union U=A(number)|B(string);const u:U=U.A(7);return match(u,"kind",[when("A",():number=>1),when("B",():number=>2)]);',1],
 ['payload','union U=A(number)|B(string);const u:U=U.A(7);if(u.kind=="A")return u.value;return 0;',7],
 ['lazy','let n=0;const result=match(1,[when(1,():number=>7),otherwise(():number=>{n+=1;return 0;})]);return result+n;',7],
] as const)test(`frontend closure comptime match ${name}`,()=>constantNumberResult(body,expected));
test('frontend closure comptime match diagnoses unmatched case',()=>error('const n=comptime(():number=>match(2,[when(1,():number=>7)]));',/COMPTIME_MATCH_UNMATCHED/));
test('frontend closure match publishes coverage and the unmatched trap policy',()=>{
 const g=check('function f(n:number):number{return match(n,[when(1,():number=>7)]);}const a=match(true,[when(true,():number=>1),when(false,():number=>0)]);');const file=g.files[0];const ids=file.ast.nodes.map((n:any,i:number)=>n.kind==='CallExpression'&&n.attributes.some((a:any)=>a.name==='callee'&&a.value==='match')?i:-1).filter((i:number)=>i>=0);assert.deepEqual(ids.map((i:number)=>file.matchCoverage[i]),['traps','total']);
});
for(const [name,body,expected] of [
 ['numeric','enum E{A=3,B}const n:number=E.B;return n;',4],
 ['string','enum E{A="x",B="y"}return E.A==E.B?1:0;',0],
 ['switch','enum E{A=3,B}let n=0;switch(E.B){case E.A:n=1;break;case E.B:n=2;break;}return n;',2],
 ['match','enum E{A=3,B}return match(E.B,[when(E.A,():number=>1),otherwise(():number=>2)]);',2],
] as const)test(`frontend closure comptime enum ${name}`,()=>constantNumberResult(body,expected));

test('frontend closure statically disjoint instanceof operands remain well typed',()=>check('class A{x:number=1;}const a=new A();const left=1 instanceof A;const right=a instanceof number;'));
test('frontend closure HTTP Request fields support readonly property syntax',()=>check('import http from "estatic:http"; const app=http.createServer();app.post("/",(req:Request,res:Response):void=>{const body:string=req.body;res.send(body);});'));
test('frontend closure HTTP Request properties reject mutation',()=>error('function f(req:Request):void{req.body="changed";}',/E4300/));
test('frontend closure known native IO task effects permit spawning a handler',()=>check('import { Socket } from "estatic:net"; async function handle(c:Socket):Promise<void>{const r=await c.read(1024);if(r.isOk()){const written=await c.write(r.value());}c.end();}function start(c:Socket):void{spawn(handle(c));}'));
test('frontend closure external effects preserve borrows isolated in another frame',()=>check('@cpp_name("external") function external():number;class B{x:number=1;}function helper():number{return external();}function run():void{let b=new B();const r=constRef(b);print(helper());print(r.x);}run();'));
test('frontend closure external effects reject access to a borrowed argument',()=>error('@cpp_name("external") function external(b:constRef<B>):number;class B{x:number=1;}function run():void{let b=new B();const r=ref(b);print(external(constRef(b)));print(r.x);}run();',/E4207|E4206|E4104/));
test('frontend closure opaque lexical effects preserve borrows in a caller frame',()=>check('@cppgen function opaque():string{return "opaque";}class B{x:number=1;}function helper():void{opaque();}function run():void{let b=new B();const r=constRef(b);helper();print(r.x);}run();'));

for(const [name,source] of Object.entries({
 direct:'class B{readonly x:number=1;}function f(x:ref<number>):void{x=2;}let b=new B();f(b.x);',
 indirect:'class B{readonly x:number=1;}const f=(x:ref<number>):void=>{x=2;};let b=new B();f(b.x);',
 array:'let a=[1,2];a.forEach((x:ref<number>):void=>{x=3;});',
 optional:'const o=optionalSome(1);o.map((x:ref<number>):number=>{x=2;return x;});',
}))test(`frontend closure readonly callback and reference rejects ${name}`,()=>error(source,/readonly|inmutable/));
test('frontend closure readonly callback preserves constRef in published signature',()=>{const g=check('let a=[1,2];const b=a.map((x:constRef<number>):number=>x+1);');assert.ok(g.files.some((f:any)=>f.signatures.some((s:string)=>s==='((constRef<number>)=>number)=>number[]')));});
for(const [name,source] of [
 ['present','const o=optionalSome(3);return optionalValueOr(optionalOrElse(o,optionalSome(9)),0);'],
 ['empty','const o=optionalNone<number>();return optionalValueOr(optionalOrElse(o,optionalSome(3)),0);'],
] as const)test(`frontend closure optionalOrElse comptime ${name}`,()=>constantNumberResult(source,3));

for(const source of ['function id<T>(x:T):T{return x;}const f=id;','function id<T>(x:T):T{return x;}const f:(x:number)=>number =id;'])test(`frontend closure generic function extraction rejects unresolved signature ${source.length}`,()=>error(source,/función genérica requiere una llamada/));
test('frontend closure etsgen overload publication must be uniform',()=>error('@etsgen function make():string{return "@etsPublish function f(x:number):number{return x;}function f(x:string):string{return x;}";}make();',/ETSGEN_GENERATED_HYGIENE/));
test('frontend closure etsgen publishes separate lexical order ranges',()=>{const g=check('@etsgen function make():string{return "const x=1;print(x);";}make();');const f=g.files[0];assert.equal(f.analysisRanges.length,f.ast.nodes.length);assert.ok(f.analysisRanges.some((r:number[])=>r[0]>=0&&r[1]>r[0]));});

test('frontend closure checks every repository example with native module loading',t=>{
 const files=readdirSync(join(root,'examples'),{recursive:true}).map(String).filter(f=>f.endsWith('.ts')&&!f.startsWith('notification-app/')).sort();let accepted=0;
 for(const file of files){
  const invalid=file==='expected-errors/private-bad.ts';
  const g=run({entry:join(root,'examples',file),cache:join(directory,'example-cache')},invalid?1:0);
  if(invalid)assert.ok(g.diagnostics.some((d:any)=>d.phase==='checker'&&/privad/.test(d.message)),file);
  else {assert.deepEqual(g.diagnostics,[],file);accepted++;}
 }
 t.diagnostic(`${accepted}/${files.length} examples accepted; expected-errors/private-bad.ts rejected for private access`);
});
test('frontend closure pack overload ranking includes fixed parameters',()=>{
 const g=check('function f<...Ts>(x:number,...values:Ts):number{return 1;}function f<T>(...values:T[]):string{return "rest";}const n:number=f(1,2);');
 assert.ok(types(g,'CallExpression').includes('number'));
});

for(const [name,source] of Object.entries({
 local:'class B{x:number=0;run():number{const f=():number=>{this.x+=1;return this.x;};return f();}}let b=new B();print(b.run());',
 match:'class B{x:number=0;run():number{return match(true,[when(true,():number=>{this.x+=1;return this.x;}),otherwise(():number=>0)]);}}let b=new B();print(b.run());',
 array:'class B{x:number=0;run():void{const a=[1];a.forEach((n:number):void=>{this.x+=n;});}}let b=new B();b.run();',
}))test(`frontend closure receiver capture accepts ${name}`,()=>{const g=check(source);assert.ok(g.captures.some((c:any)=>c.mode==='reference'&&g.binding.symbols[c.symbol].kind==='receiver'));});
for(const [name,source] of Object.entries({
 returned:'class B{x:number=0;reader():()=>number{return ():number=>this.x;}}',
 timer:'class B{x:number=0;run():void{setTimeout(():void=>{this.x+=1;},1);}}',
}))test(`frontend closure receiver capture rejects escaping ${name}`,()=>error(source,/E4210/));

test('frontend closure borrowed method receiver can mutate through its own loan',()=>check('class B{x:number=0;add():void{this.x+=1;}}function run():void{let b=new B();const loan=ref(b);loan.add();print(loan.x);}run();'));
for(const loan of ['ref','constRef'])test(`frontend closure direct receiver respects active ${loan} loan`,()=>error(`class B{x:number=0;add():void{this.x+=1;}}function run():void{let b=new B();const loan=${loan}(b);b.add();print(loan.x);}run();`,/E4207/));

for(const [name,source] of Object.entries({
 array:'function f(a:number[]):number{if(a.length==0)return 0;return a[0];}',
 arrayElse:'function f(a:number[]):number{if(a.length==0){return 0;}else{return a[0];}}',
 classField:'class C{tag:string="x";values:number[]=[1];read():number{if(this.tag!="x")return 0;return this.values[0];}}',
 object:'interface I{tag:string;values:number[];}function f(v:I):number{if(v.tag=="x")return v.values[0];return 0;}',
 mixedUnion:'union U={tag:"a"};class C{tag:string="c";}function f(v:U|C):void{if(v.tag=="a")print(v.tag);}',
}))test(`frontend closure discriminant narrowing preserves unrelated alternatives ${name}`,()=>check(source));

const ownedAsync='class B{x:number;constructor(x:number){this.x=x;}}async function make(x:number):Promise<ptr<B>>{let p:ptr<B> =new B(x);return move(p);}';
test('frontend closure for await transfers owning results into each iteration',()=>{const g=check(ownedAsync+'const xs=[make(1),make(2)];for await(const p of xs){const q=move(p);print(q.x);}');assert.ok(g.symbolTypes.some((t:string)=>/^ptr<#/.test(t)));});
test('frontend closure for await restores partially moved paths for the next result',()=>check(ownedAsync+'class H{p:ptr<B>;}async function wrap():Promise<H>{let p:ptr<B> =new B(1);return new H(move(p));}const xs=[wrap(),wrap()];for await(let h of xs){const p=move(h.p);print(p.x);}'));
for(const [name,body,pattern] of [
 ['copy','const q=p;',/E4101/],
 ['twice','const q=move(p);const r=move(p);',/E4102/],
 ['borrowedBinding','',/E4203/],
] as const)test(`frontend closure for await ownership rejects ${name}`,()=>error(ownedAsync+`const xs=[make(1)];for await(const p${name==='borrowedBinding'?':constRef<B>':''} of xs){${body}}`,pattern));
test('frontend closure for await consumes the task collection',()=>error(ownedAsync+'const xs=[make(1)];for await(const p of xs){print(p.x);}print(xs.length);',/E4102/));

for(const source of [
 'function f(x?:number):number{return optionalValueOr(x,0);}const g=f;print(g());',
 'const g=(x:number=1):number=>x;print(g());',
])test(`frontend closure function values admit missing optional arguments ${source.length}`,()=>check(source));
for(const source of [
 'function f(x:number=1):number{return x;}const g=f;print(g());',
 'const g=(x:number):number=>x;print(g());',
])test(`frontend closure function values keep required callable arity ${source.length}`,()=>error(source,/Aridad incorrecta/));

for(const [name,source] of Object.entries({
 classConstraint:'class Hidden{x:number=1;}export function f<T extends Hidden>(x:T):number{return x.x;}',
 interfaceConstraint:'interface Hidden{x:number;}export class C<T extends Hidden>{value:T;}',
 classDefault:'class Hidden{x:number=1;}export function f<T=Hidden>():number{return 1;}',
 enumDefault:'enum Hidden{A}export class C<T=Hidden>{value:T;}',
 aliasConstraint:'type Hidden=number;export function f<T extends Hidden>(x:T):T{return x;}',
 methodConstraint:'class Hidden{x:number=1;}export class C{f<T extends Hidden>(x:T):number{return x.x;}}',
 generated:'export {f};@etsgen function make():string{return "class Hidden{x:number=1;}@etsPublish function f<T extends Hidden>(x:T):number{return x.x;}";}make();',
}))test(`frontend closure public generic contracts reject private types ${name}`,()=>error(source,/E4401/));
test('frontend closure public generic contracts allow exported constraints and defaults',()=>check('export interface I{x:number;}export class B{x:number=1;}export function f<T extends I=B>(x:T):number{return x.x;}'));

const matchOwner='class B{x:number=1;}';
for(const [name,source] of Object.entries({
 read:'let p:ptr<B> =new B();const n=match(p,[otherwise((v:constRef<B>):number=>v.x)]);print(p.x);',
 mutable:'let p:ptr<B> =new B();match(p,[otherwise((v:ref<B>):void=>{v.x=2;})]);print(p.x);',
 noParameter:'let p:ptr<B> =new B();match(p,[otherwise(():number=>1)]);print(p.x);',
 fresh:'const n=match(new B(),[otherwise((v:constRef<B>):number=>v.x)]);',
 consumed:'let p:ptr<B> =new B();match(move(p),[otherwise((v:ptr<B>):void=>{print(v.x);})]);',
}))test(`frontend closure match owning subject accepts ${name}`,()=>check(matchOwner+source));
for(const [name,source,pattern] of [
 ['copy','let p:ptr<B> =new B();match(p,[otherwise((v:ptr<B>):void=>{})]);',/E4101/],
 ['borrowedCopy','let p:ptr<B> =new B();const r=constRef(p);match(r,[otherwise((v:ptr<B>):void=>{})]);',/E4101/],
 ['aliasMutation','let p:ptr<B> =new B();match(p,[otherwise((v:constRef<B>):number=>{p.x=2;return v.x;})]);',/E4207/],
 ['constMutable','const p:ptr<B> =new B();match(p,[otherwise((v:ref<B>):void=>{v.x=2;})]);',/E4208|inmutable/],
] as const)test(`frontend closure match owning subject rejects ${name}`,()=>error(matchOwner+source,pattern));

for(const [name,source] of Object.entries({
 extern:'function tick():number;function f(n:number):number{if(n==0)return tick();return f(n-1);}print(f(1));',
 cppgen:'@cppgen function tick():string{return "opaque";}function f(n:number):void{if(n==0){tick();return;}f(n-1);}f(1);',
}))test(`frontend closure recursive external effects allow isolated value state ${name}`,()=>{const g=check(source);assert.ok(g.effects.some((s:any)=>s.unknown&&s.external));});
test('frontend closure recursive external effects preserve owner obligations',()=>error('class B{}let p:ptr<B> =new B();function tick():number;function f(n:number):number{if(n==0)return tick();return f(n-1);}print(f(1));',/E4104/));

for(const [name,source] of Object.entries({
 losingPack:'class B{x:number=1;}function f(x:constRef<B>):number{return x.x;}function f<...Ts>(...xs:Ts):number{return 0;}function run():void{let b=new B();print(f(constRef(b)));}run();',
 fixedBorrow:'interface I{x:number;}class B{x:number=1;}function f<T extends I,...Ts>(x:T,...xs:Ts):number{return x.x;}function run():void{let b=new B();print(f(constRef(b)));}run();',
 callableElement:'class B{x:number=1;}function read(x:constRef<B>):number{return x.x;}function f<...Ts>(...xs:Ts):void{}f(read);',
}))test(`frontend closure packs validate only selected stored borrow contracts ${name}`,()=>check(source));

test('frontend closure generated definition hashes survive unrelated module insertion',()=>{
 const f=fixture('import {answer} from "./generated";print(answer);',{
  'generated.ets':'import {make} from "./macro";export {answer};make();',
  'macro.ets':'function value(x:number):number{return x;}@etsgen export function make():string{return "@etsPublish const answer=etsDefinition(\\"value\\",2);";}',
  'extra.ets':'export const extra=1;',
 });
 const a=run(f);writeFileSync(f.entry,'import {extra} from "./extra";import {answer} from "./generated";print(extra+answer);');const b=run(f);
 const before=moduleRecord(a,'generated.ets'),after=moduleRecord(b,'generated.ets');
 assert.equal(before.sourceHash,after.sourceHash);assert.equal(before.interfaceHash,after.interfaceHash);assert.equal(before.semanticKey,after.semanticKey);
});

test('frontend closure value summaries retain hidden reads before initialization',()=>error('function leaf():number{return later;}function wrapper():number{return leaf();}print(wrapper());const later=1;',/E4001/));
test('frontend closure value summaries retain hidden writes before initialization',()=>error('function leaf():void{later=2;}function wrapper():void{leaf();}wrapper();let later=1;',/E4001/));
test('frontend closure value summaries preserve skipped transitive defaults',()=>check('class C{x:number;constructor(x:number=later){this.x=x;}}function wrap():C{return new C(1);}const c=wrap();const later=2;print(c.x);'));
test('frontend closure value summaries handle a large acyclic call tree',()=>{const functions=Array.from({length:15},(_,n)=>`function f${n}(x:number):number{return ${n===14?'x':`f${n+1}(x)+f${n+1}(x)`};}`).join('');check(functions+'print(f0(1));');});

test('frontend closure recursive summaries authorize forwarded ref aliases',()=>check('function inc(x:ref<number>,n:number):void{x+=1;if(n>0)inc(x,n-1);}let n=0;inc(n,2);'));
test('frontend closure recursive summaries authorize a borrowed receiver',()=>check('class B{x:number=0;inc(n:number):void{this.x+=1;if(n>0)this.inc(n-1);}}function run():void{let b=new B();const loan=ref(b);loan.inc(2);print(loan.x);}run();'));
test('frontend closure recursive summaries still reject hidden alias access',()=>error('let n=0;function inc(x:ref<number>,k:number):void{n+=1;if(k>0)inc(x,k-1);}inc(n,2);',/E4207/));

test('frontend closure value summaries preserve deeply skipped defaults',()=>check('class C{x:number;constructor(x:number=later){this.x=x;}}function a():C{return new C(1);}function b():C{return a();}function c():C{return b();}const result=c();const later=2;print(result.x);'));
test('process streams accept async callbacks with the same capture rules (#199)',()=>{
 check('import process from "estatic:process";process.stdin.on("data",async (c:string):Promise<void> =>{await sleep(1);print(c);});process.stdin.on("end",async ():Promise<void> =>{print("fin");});');
 shares('import process from "estatic:process";function main():void{let n:number=0;process.stdin.on("data",async (c:string):Promise<void> =>{await sleep(1);n=n+1;});}main();');
});
test('a default evaluated two calls away still conflicts with a caller lease (#344)',()=>{
 error('let G:number[]=[1];function bump():number{G.push(1);return G.length;}function g(x:number=bump()):number{return x;}function f():number{return g();}function main():void{const r=constRef(G);print(f());print(r.length);}main();',/E4207/);
 error('class Box{items:number[]=[1];}function bump(b:ref<Box>):number{b.items.push(1);return 1;}function g(b:ref<Box>,x:number=bump(b)):number{return x;}function f(b:ref<Box>):number{return g(b);}function main():void{let b=new Box();const r=constRef(b.items);print(f(b));print(r.length);}main();',/E4207/);
});
test('frontend closure value summaries check deeply used defaults',()=>error('class C{x:number;constructor(x:number=later){this.x=x;}}function a():C{return new C();}function b():C{return a();}function c():C{return b();}const result=c();const later=2;',/E4001/));

test('frontend closure legacy union retains instantiated payload types', () => {
  const g=check('union<T> U = Some(T)|None;const value:U<number> =U.Some<number>(2);');
  assert.ok(g.binding.symbols.some((s:any)=>s.name==='T'&&s.kind==='TypeParameter'));
});
test('frontend closure legacy union checks payload against its generic specialization', () => error('union<T> U = Some(T)|None;const value:U<number> =U.Some<number>("bad");',/incompatible|argumento|Argumento/));

test('frontend closure value summaries scale wrappers around opaque calls', () => {
  const helpers=Array.from({length:15},(_,i)=>`function f${i}(n:number):number{return ${i===14?'tick(n)':`f${i+1}(n)+f${i+1}(n)`};}`).join('');
  check('function tick(n:number):number;'+helpers+'print(f0(1));');
});
test('frontend closure value summaries preserve opaque loan obligations', () => error('let n=1;function tick():number;function inner():number{return tick();}function outer():number{return inner();}function run():number{const r=constRef(n);return outer()+r;}run();',/E4104/));
test('frontend closure value summaries preserve opaque owner obligations', () => error('class B{}let p:ptr<B> =new B();function tick():number;function inner():number{return tick();}function outer():number{return inner();}print(outer());',/E4104/));

test('frontend performance summarizes a deep method tree through an out receiver', t => {
 const methods=Array.from({length:18},(_,i)=>`read${i}():number{return ${i===17?'this.value':`this.read${i+1}()+this.read${i+1}()`};}`).join('');
 const begin=Date.now();
 check('class Counter{value:number=1;'+methods+'}function use(c:ref<Counter>):number{return c.read0();}let c=new Counter();print(use(c));');
 t.diagnostic(`18-level out receiver analysis, including repeat/determinism checks: ${Date.now()-begin} ms`);
});
test('frontend performance receiver summaries preserve hidden global alias checks', () => error('class B{x:number=1;read():number{return source.x;}}let source=new B();function run():number{const loan=ref(source);return loan.read();}run();',/E4207/));
test('frontend performance receiver summaries preserve readonly checks', () => error('class B{x:number=1;write():void{this.x=2;}}let b=new B();const loan=constRef(b);loan.write();',/E4300|readonly/));

test('diagnostic contract publishes code separately from the message',()=>{
 const g=error('class B{}let p:ptr<B> =new B();const q=move(p);print(p);',/E4102/);
 assert.equal(g.format,'ets-checked-2');const d=g.diagnostics.find((d:any)=>d.code==='E4102');assert.ok(d);
 assert.equal(d.severity,'error');assert.ok(!d.message.startsWith('E4102:'));assert.equal(d.generated,null);
});
test('diagnostic contract preserves full generated and invocation ranges',()=>{
 const source=etsGenerator('const good=1;\nconst bad:string=1;')+'\nemit();';
 const g=run(fixture(source),1);const d=g.diagnostics.find((d:any)=>/incompatible/.test(d.message));assert.ok(d);
 assertDiagnostic(d);assert.equal(d.code,'E3001');assert.equal(d.span.start.line,2);
 assert.equal(source.slice(d.span.start.offset,d.span.end.offset),'emit()');
 assert.equal(d.generated.sourceId,g.generatedSources[0].id);assert.equal(d.generated.span.start.line,2);
 assert.ok(d.generated.span.end.offset>d.generated.span.start.offset);
});
test('diagnostic contract separates comptime codes',()=>{
 const g=error('const n=comptime(():number=>1/0);',/COMPTIME_/);
 const d=g.diagnostics.find((d:any)=>d.code.startsWith('COMPTIME_'));assert.ok(d);assertDiagnostic(d);
 assert.ok(!d.message.startsWith(d.code));
});

// Dynamic call edges must receive facts discovered before the edge exists.
test('native effects incremental edges propagate through late callable chains',()=>{
 let source='let changed:number=0;function leaf():void{changed=1;}function step0():()=>void{return leaf;}';
 for(let at=1;at<=12;at++)source+=`function step${at}():()=>void{return step${at-1}();}`;
 source+='function invoke():void{const callback=step12();callback();}invoke();';
 const g=check(source);
 assert.ok(names(g,effect(g,'invoke').writes).includes('changed'));
 const root=g.effects.find((s:any)=>s===effect(g,'invoke'));
 assert.ok(root.callees.length>0);
});
test('native effects incremental edges retain hidden-alias errors through returned callables',()=>{
 error('class B{x:number=0;}let b=new B();function leaf():void{b.x=2;}function make():()=>void{return leaf;}function run():void{const loan=constRef(b);const callback=make();callback();print(loan.x);}run();',/E4207/);
});

// Compare complete checked projects, including effect/capture/borrow tables and
// source/generated diagnostic ranges. A new process per mode also tests cache hits.
for(const jobs of [2,4])test(`parallel analysis preserves all checked results with ${jobs} workers`,()=>{
 const sources=[...Object.values(valid),...invalid.map(([,source])=>source),
  'function left(n:number):number{if(n==0)return 0;return right(n-1);}function right(n:number):number{return left(n);}print(left(3));',
  'let n=1;function read():number{return n;}function one():number{const loan=ref(n);return read()+loan;}function two():number{const loan=ref(n);return read()+loan;}one();two();',
  'let n=1;function write():void{n=2;}function f():number{const loan=constRef(n);write();return loan;}function g():number{return f();}g();',
 ];
 for(const source of sources){const f=fixture(source);const invoke=(count:number)=>spawnSync(binary,[f.entry,"--cache",f.cache,"--jobs",String(count)],{encoding:"utf8",timeout:60000,maxBuffer:64*1024*1024});const sequential=invoke(1);const parallel=invoke(jobs);assert.ifError(sequential.error);assert.ifError(parallel.error);assert.equal(parallel.status,sequential.status,parallel.stderr);assert.equal(parallel.stdout,sequential.stdout,source);}
});
test('parallel analysis profiles to stderr and removes worker files',()=>{
 const f=fixture('function a():number{return 1;}function b():number{return a()+1;}print(b());');const temp=join(directory,'workers');mkdirSync(temp);
 const p=spawnSync(binary,[f.entry,'--jobs','2','--profile-analysis'],{encoding:'utf8',env:{...process.env,TMPDIR:temp}});assert.equal(p.status,0,p.stderr);assert.equal(JSON.parse(p.stdout).success,true);assert.match(p.stderr,/profile flow-definitions wall_ms=.*cpu_ms=.*self_peak_rss_kib=.*worker_peak_rss_kib=.*functions=2 jobs=2/);assert.deepEqual(readdirSync(temp),[]);
});
test('flow cache replays module diagnostics and follows changed bodies (#344)',()=>{
 const main='import {apply} from "./lib";function main():void{let a:number[]=[1];const r=constRef(a);apply(():void=>{a.push(2);});print(r);}main();';
 const f=fixture(main,{'lib.ets':'export function apply(cb:()=>void):void{cb();}'});const args=[f.entry,'--cache',f.cache,'--profile-analysis'];
 const diagnostics=(p:any)=>JSON.stringify(JSON.parse(p.stdout).diagnostics);
 const cold=spawnSync(binary,args,{encoding:'utf8'});const warm=spawnSync(binary,args,{encoding:'utf8'});
 assert.equal(warm.status,cold.status,warm.stderr);assert.equal(diagnostics(warm),diagnostics(cold));assert.match(warm.stderr,/cached_modules=[1-9]/);
 writeFileSync(join(dirname(f.entry),'lib.ets'),'export function apply(cb:()=>void):void{const unused:number=0;}');
 const changed=spawnSync(binary,args,{encoding:'utf8'});const fresh=spawnSync(binary,[f.entry,'--cache',f.cache+'-fresh'],{encoding:'utf8'});
 assert.equal(changed.status,fresh.status,changed.stderr);assert.equal(diagnostics(changed),diagnostics(fresh));
});
test('parallel analysis fails closed when a worker directory cannot be created',()=>{
 const f=fixture('function a():number{return 1;}function b():number{return a();}print(b());');const args=[f.entry,'--cache',f.cache];const env={...process.env,TMPDIR:join(directory,'missing','directory')};
 const sequential=spawnSync(binary,[...args,'--jobs','1'],{encoding:'utf8',env});assert.equal(sequential.status,0,sequential.stderr);
 // Caché aparte: con la del paso secuencial, los flujos se reutilizarían sin lanzar workers (#344).
 const parallel=spawnSync(binary,[f.entry,'--cache',f.cache+'-parallel','--jobs','2'],{encoding:'utf8',env});assert.equal(parallel.status,1,parallel.stderr);assert.equal(JSON.parse(parallel.stdout).success,false);assert.ok(JSON.parse(parallel.stdout).diagnostics.some((d:any)=>d.code==='ANALYSIS_WORKER_FAILED'));
});
test('readonly receiver permits a getter delegated through another getter',()=>{
 check('class C{value:number=7;get():number{return this.value;}delegated():number{return this.get();}}function read(c:constRef<C>):number{return c.delegated();}const c=new C();print(read(c));');
});
for(const [name,source] of Object.entries({
 direct:'class C{value:number=0;set():void{this.value=1;}}function read(c:constRef<C>):void{c.set();}const c=new C();read(c);',
 delegated:'class C{value:number=0;set():void{this.value=1;}delegated():void{this.set();}}function read(c:constRef<C>):void{c.delegated();}const c=new C();read(c);',
 helper:'function change(c:ref<C>):void{c.value=1;}class C{value:number=0;set():void{change(ref(this));}}function read(c:constRef<C>):void{c.set();}const c=new C();read(c);',
 array:'class C{values:number[]=[];append():void{this.values.push(1);}}function read(c:constRef<C>):void{c.append();}const c=new C();read(c);',
}))test(`readonly receiver rejects ${name} mutation`,()=>error(source,/E4300|readonly|préstamo mutable/));
test('analysis rejects invalid job counts instead of silently disabling checks',()=>{
 const f=fixture('function a():void{}function b():void{}');for(const count of ['0','33','1.5','abc']){const p=spawnSync(binary,[f.entry,'--jobs',count],{encoding:'utf8'});assert.equal(p.status,2,p.stderr);assert.match(p.stderr,/--jobs/);}
 const p=spawnSync(binary,[f.entry],{encoding:'utf8',env:{...process.env,ESTATIC_ANALYSIS_JOBS:'invalid'}});assert.equal(p.status,1,p.stderr);assert.equal(JSON.parse(p.stdout).success,false);
});
// T | undefined es Optional<T> (sin excepciones ni valor especial).
test('checker: x.b !== undefined estrecha la ruta x.b (#213)',()=>check('class B{n:number;constructor(){this.n=1;}}class A{b:B|undefined;c:B|undefined;constructor(){this.b=undefined;this.c=undefined;}}let x:A=new A();if(x.b!==undefined){const n:number=x.b.n;print(n);}if(x.b===undefined)print(0);else print(x.b.n);'));
test('checker: el narrowing de una ruta no vale para otra (#213)',()=>error('class B{n:number;constructor(){this.n=1;}}class A{b:B|undefined;c:B|undefined;constructor(){this.b=undefined;this.c=undefined;}}let x:A=new A();let y:A=new A();if(x.b!==undefined){print(y.b.n);}',/no declara/));
test('checker: el narrowing de una ruta no vale para otro campo (#213)',()=>error('class B{n:number;constructor(){this.n=1;}}class A{b:B|undefined;c:B|undefined;constructor(){this.b=undefined;this.c=undefined;}}let x:A=new A();if(x.b!==undefined){print(x.c.n);}',/no declara/));
test('checker: asignar invalida el narrowing de la ruta (#213)',()=>error('class B{n:number;constructor(){this.n=1;}}class A{b:B|undefined;c:B|undefined;constructor(){this.b=undefined;this.c=undefined;}}let x:A=new A();if(x.b!==undefined){x.b=undefined;print(x.b.n);}',/no declara/));
test('checker: una llamada invalida el narrowing de la ruta (#213)',()=>error('class B{n:number;constructor(){this.n=1;}}class A{b:B|undefined;c:B|undefined;constructor(){this.b=undefined;this.c=undefined;}}function f():void{}let x:A=new A();if(x.b!==undefined){f();print(x.b.n);}',/no declara/));
test('checker: tipos objeto en anotaciones (#223)',()=>check('type P = { x: number; y?: number };function f(p: P): number { return p.x + (p.y ?? 0); }const a: { y?: number; x: number } = { x: 1 };print(f(a));print(f({ x: 2, y: 3 }));'));
test('checker: tipo objeto rechaza un campo obligatorio que falta (#223)',()=>error('const a: { x: number; y: number } = { x: 1 };',/campo|falta|requiere|y/));
test('checker: tipo objeto rechaza un campo de tipo incorrecto (#223)',()=>error('const a: { x: number } = { x: "uno" };',/incompatible/));
test('checker: T | undefined acepta T y undefined y se estrecha con !== undefined',()=>check('let x:number|undefined=undefined;x=3;if(x!==undefined){const y:number=x+1;print(y);}'));
test('checker: solo un T | undefined se compara con undefined',()=>error('const n:number=1;print(n===undefined);',/siempre tiene valor/));
test('checker: undefined no es un tipo por sí solo',()=>error('let x:undefined=undefined;',/solo como parte de un tipo/));
test('checker: fuera del if, x sigue siendo T | undefined',()=>error('let x:number|undefined=2;if(x!==undefined){print(x);}const y:number=x;',/E3001/));
// string con las firmas de TypeScript: argumentos opcionales por aridad.
test("checker: string acepta los argumentos opcionales de TypeScript",()=>{
  check('const s="abc";const a:number=s.indexOf("b");const b:string=s.slice();const c:string=s.slice(1);const d:string[]=s.split(",",2);const e:string|undefined=s.at(-1);const f:string=s.concat("x","y");const g:string=String(1)+String(true);const h:string=String.fromCharCode(65,66);print(a,b,c,d.length,e??"",f,g,h);');
  error('const s="abc";print(s.indexOf());',/Aridad|argument/);
  error('const s="abc";print(s.slice(1,2,3));',/Aridad|argument/);
  error('const n:number[]=[1];print(String(n));',/String\(x\)/);
});
test('checker: array flat, splice y estáticos de Array con tipos de TypeScript',()=>{
  const g=check('let d:number[][][]=[[[1]]];const a:number[]=d.flat(2);const b:number[][]=d.flat();let c:number[]=[1,2];const r:number[]=c.splice(0,1,5);const k:number[]=c.keys();const e:[number,number][]=c.entries();const o:string[]=Array.of("a");const f:string[]=Array.from("ab");const i:boolean=Array.isArray(c);print(a,b,r,k,e,o,f,i);');
  assert.ok(types(g,'CallExpression').length>0);
  error('let d:number[][]=[[1]];let n:number=1;print(d.flat(n));',/profundidad entera literal/);
  error('print(Array.from(3));',/Array.from acepta/);
});
// #344: el resumen cubre los parámetros constRef de datos sin propiedad y los constructores.
const contractLibrary='export class Box{value:number=1;items:number[];constructor(){this.items=[];}bump(other:constRef<Box>):number{this.value=this.value+other.value;return this.value;}}export let shared:Box=new Box();export function reader(b:constRef<Box>):number{return b.value;}export function writer(b:constRef<Box>):number{shared.value=9;return b.value;}export function forward(b:constRef<Box>):number{return writer(b);}export function forwardRead(b:constRef<Box>):number{return reader(b);}export class Wrap{n:number;constructor(b:constRef<Box>){this.n=b.value;}}export class WrapWrite{n:number;constructor(b:constRef<Box>){shared.value=3;this.n=b.value;}}';
const contractImport='import {Box,shared,reader,writer,forward,forwardRead,Wrap,WrapWrite} from "./lib";';
for(const body of ['print(reader(constRef(shared)));','const b=new Box();print(writer(constRef(b)));','let b=new Box();const c=new Box();print(b.bump(constRef(c)));','print(new Wrap(constRef(shared)).n);','print(forwardRead(constRef(shared)));','const b=new Box();const h=()=>{print(reader(constRef(b)));};h();'])
  test('checker contracts: readonly argument accepted: '+body,()=>check(contractImport+'function f():void{'+body+'}f();',{'lib.ets':contractLibrary}));
for(const [body,code] of [['print(writer(constRef(shared)));',/E4207/],['print(forward(constRef(shared)));',/E4207/],['let b=new Box();print(b.bump(constRef(b)));',/E4206/],['print(new WrapWrite(constRef(shared)).n);',/E4207/],['let p:ptr<Box> =new Box();const q=move(p);print(reader(constRef(p)));print(q.value);',/E4102/],['let b=new Box();const r:ref<Box> =ref(b);print(reader(constRef(b)));r.value=3;',/E4207/],['let b=new Box();const r:ref<number[]> =ref(b.items);print(reader(constRef(b)));r.push(1);',/E4207/]] as const)
  test('checker contracts: conflicting argument rejected: '+body,()=>error(contractImport+'function f():void{'+body+'}f();',code,{'lib.ets':contractLibrary}));
test('checker contracts: a nested forward of a borrowed parameter is rejected at the outer call',()=>error(contractImport+'function g(b:constRef<Box>):number{return forward(b);}function f():void{print(g(constRef(shared)));}f();',/E4207/,{'lib.ets':contractLibrary}));
test('checker contracts: a callee body that starts writing invalidates the cached flows of its caller',()=>{
  const f=fixture(contractImport+'function f():void{print(reader(constRef(shared)));}f();',{'lib.ets':contractLibrary});run(f);run(f);
  writeFileSync(join(dirname(f.entry),'lib.ets'),contractLibrary.replace('reader(b:constRef<Box>):number{','reader(b:constRef<Box>):number{shared.value=5;'));
  const warm=run(f,1);assert.ok(warm.diagnostics.some((d:any)=>/E4207/.test(d.code+d.message)));
  const fresh=run({...f,cache:f.cache+'-fresh'},1);assert.deepEqual(warm.diagnostics,fresh.diagnostics);
});
// #457: un índice entero no se convierte a number (pasaría por double antes de size_t).
test('checker: un índice entero se queda como entero (#457)',()=>{
 for(const type of ['i8','u8','i16','u16','i32','u32','i64','u64']){
  const g=check('let a:number[]=[1,2];const i:'+type+'=1;print(a[i]);a[i]=3;');
  assert.ok(!g.files[0].conversions.includes('number'),type);
 }
 error('let a:number[]=[1];print(a["0"]);',/E3001/);
});
// estatic_ts#503: tipar los campos sintéticos de un literal (o el literal sin el contexto
// de un constRef<T>) lo dejaba sin el tipo esperado.
const literalTypes503='interface Item{title:string;align?:string;} interface Props{items:Item[];} function count(p:Props):number{return p.items.length;} ';
const borrow503='function g(s:constRef<string>):number{return 1;} function h(s:constRef<string>):number{return g(s);} ';
for(const [name,source] of [
 ['array de objetos','print(count({items:[{title:"a"},{title:"b",align:"r"}]}));'],
 ['array vacío','print(count({items:[]}));'],
 ['spread','const xs:Item[]=[{title:"a"}];print(count({items:[...xs,{title:"b"}]}));'],
 ['retorno','function mk():Props{return {items:[{title:"a"}]};} print(mk().items.length);'],
 ['arrow con bloque','const mk=():Props=>{return {items:[{title:"a"}]};};print(mk().items.length);'],
 ['arrow con expresión','const mk=():Props=>({items:[{title:"a"}]});print(mk().items.length);'],
 ['campo opcional','interface O{items?:Item[];} const o:O={items:[{title:"a"}]};const e:O={items:[]};'],
 ['i64[]','interface N{n:i64[];} const n:N={n:[1,2]};'],
 ['push','let ps:Props[]=[];ps.push({items:[{title:"a"}]});'],
] as const)for(const prefix of ["",borrow503,'function g(s:ref<number[]>):number{return 1;} function h(s:ref<number[]>):number{return g(s);} '])
 test(`checker: literal anidado con contexto (#503): ${name}${prefix===""?"":prefix===borrow503?", con constRef reenviado":", con ref reenviado"}`,()=>check(prefix+literalTypes503+source));
for(const [name,source] of [
 ['array de objetos','function f(x:constRef<Item[]>):number{return x.length;} f([{title:"a"},{title:"b",align:"r"}]);'],
 ['array vacío','function f(x:constRef<Item[]>):number{return x.length;} f([]);'],
 ['objeto','function f(x:constRef<Props>):number{return x.items.length;} f({items:[{title:"a"}]});'],
 ['sintaxis const T&','function f(x:const Item[]&):number{return x.length;} f([{title:"a"}]);'],
 ['unión','function f(x:constRef<(number|string)[]>):number{return x.length;} f([1,2]);'],
 ['i64[]','function f(x:constRef<i64[]>):number{return x.length;} f([1,2]);'],
 ['readonly','function f(x:readonly Item[]):number{return x.length;} f([{title:"a"},{title:"b",align:"r"}]);'],
 ['valor por defecto','function f(x:constRef<Item[]>=[]):number{return x.length;} f();'],
 ['genérico','function f<T>(x:constRef<T[]>):number{return x.length;} const a:number[]=[1];f(a);f([1]);function r(x:ref<string[]>):number{return f(x);} let b:string[]=["a"];r(b);'],
 ['campo desde un préstamo','function mk(s:constRef<string>,x:constRef<Item[]>):Props{const i:Item={title:s};return {items:x};} mk("a",[]);'],
 ['spread de un préstamo','function f(x:constRef<Item[]>):Props{return {items:[...x,{title:"z"}]};} f([]);'],
] as const)test(`checker: literal pasado a constRef<T> (#503): ${name}`,()=>check(literalTypes503+source));
test('checker: el contexto de constRef<T> no acepta literales incorrectos (#503)',()=>{
 error(literalTypes503+'function f(x:constRef<Item[]>):number{return x.length;} f([{titulo:"a"}]);',/Campo desconocido 'titulo'/);
 error(literalTypes503+'function f(x:constRef<Item[]>):number{return x.length;} f([{title:3}]);',/E3001/);
 error(literalTypes503+'function f():constRef<Item[]>{return [{title:"a"}];} f();',/E4203/);
 error(literalTypes503+'function f(x:ref<Item[]>):void{x.pop();} f([{title:"a"}]);',/E3008/);
 error('class R{n:number=0;} function f(x:constRef<ptr<R>[]>):ptr<R>[]{return [...x];}',/E4101/);
});
test('checker: un error de tipos no expande los literales de todo el programa (#503)',()=>{
 // Cada literal se expandía dentro de los demás (cúbico): 300 no terminaban.
 let source='interface P{v:string;} function f(p:P):string{return p.v;} ';
 for(let i=0;i<300;i++)source+=`const v${i}={a${i}:1,b:{c${i}:"x"}};`;
 // Sin límite de reloj (dependía de la máquina): se compara con el mismo programa sin error.
 const timed=(run:()=>void)=>{const started=process.hrtime.bigint();run();return Number(process.hrtime.bigint()-started);};
 const clean=timed(()=>check(source+'f({v:"a"});'));const failing=timed(()=>error(source+'f(3);',/E3008.*'P'/));
 assert.ok(failing<clean*8+2e9,`con error ${failing/1e6} ms, sin error ${clean/1e6} ms`);
});
for(const [name,source] of [
 ['arrow con expresión','function run(f:()=>Props):number{return f().items.length;} run(()=>({items:[{title:"a"}]}));'],
 ['arrow con bloque y varios return','function run(f:(n:number)=>Props):number{return f(1).items.length;} run((n:number)=>{if(n>0){return {items:[]};}return {items:[{title:"a"}]};});'],
 ['variable y campo','interface H{mk:()=>Props;opt?:()=>Item[];} const f:()=>Props=()=>({items:[{title:"a"}]});const h:H={mk:()=>({items:[]}),opt:()=>[{title:"a"}]};'],
 ['arrow que devuelve una arrow','function two(f:()=>()=>Props):number{return f()().items.length;} two(()=>()=>({items:[{title:"a"}]}));'],
 ['async','async function run(f:()=>Promise<Props>):Promise<void>{const p:Props=await f();} async function main():Promise<void>{await run(async()=>({items:[{title:"a"}]}));}'],
 ['unión y tipo literal','function u(f:(b:boolean)=>number|string):void{f(true);} u((b:boolean)=>{if(b){return "a";}return 1;});function d(f:()=>"a"|"b"):void{f();} d(()=>"b");'],
 ['owner y rc','class R{n:number=0;} function o(f:()=>ptr<R>):void{f();} function s(f:()=>rc<R>):void{f();} o(()=>new R());s(()=>new R());'],
 ['map, flatMap y reduce','const a:string[]=["a"];const m:Item[]=a.map((s:string)=>({title:s}));const e=a.map<Item>((s:string)=>({title:s}));const t:Item[]=e;const f:Item[]=a.flatMap((s:string)=>[{title:s},{title:s,align:"r"}]);const z:Props={items:[]};const r:Props=a.reduce((p:Props,s:string)=>({items:[...p.items,{title:s}]}),z);'],
] as const)test(`checker: retorno de una arrow según su contexto (#506): ${name}`,()=>check(literalTypes503+source));
test('checker: el retorno contextual no acepta valores incorrectos (#506)',()=>{
 const run=literalTypes503+'function run(f:()=>Props):number{return f().items.length;} ';
 error(run+'run(()=>({items:[{titulo:"a"}]}));',/Campo desconocido 'titulo'/);error(run+'run(()=>"a");',/E3008/);
 error(run+'let z:number=1;run(()=>{if(z>0){return 3;}return {items:[]};});',/E3008/);
 error('function d(f:()=>"a"|"b"):void{f();} d(()=>"c");',/no pertenece a/);
 error('class R{n:number=0;} function o(f:()=>ptr<R>):void{f();} function g(x:constRef<ptr<R>>):void{o(()=>x);}',/E4101/);
});
for(const [type,value] of [["u8","200"],["i8","-5"],["u16","0xff"],["i16","-300"],["u32","4294967295"],["i32","-7"],["f32","1.5"],["f64","-2.5"],["i64","-5"],["u64","18446744073709551615"]] as const)
 test(`checker: literal numérico en constRef<${type}> (#507)`,()=>check(`function f(x:constRef<${type}>):void{} f(${value});function g(x:constRef<${type}>):void{} function g(x:string):void{} g(${value});g("a");function h(x:constRef<${type}>=1):void{} h();`));
test('checker: un literal fuera de rango o un number no se prestan a constRef<u8> (#507)',()=>{
 const f='function f(x:constRef<u8>):void{} ';
 for(const value of ["300","-1","1.5"])error(f+`f(${value});`,/fuera de rango para u8/);
 error(f+'const a:number=5;f(a);',/E3008/);error('function f(x:ref<u8>):void{} f(5);',/E3008/);
});
// Uniones discriminadas (#497): lo que se sabe de una variable se olvida cuando puede haber cambiado.
const ev497='type Ev={type:"add";n:number}|{type:"reset"};';
for(const [name,source] of [
 ["global que cambia otra función",'let g:Ev={type:"add",n:1};function toca():void{g={type:"reset"};} if(g.type==="add"){toca();print(g.n);}'],
 ["variable que asigna una flecha",'function f(e:Ev):void{let x:Ev=e;const h=():void=>{x={type:"reset"};};if(x.type==="add"){h();print(x.n);}}'],
 ["variable prestada por ref",'function c(e:ref<Ev>):void{e={type:"reset"};} function f(e:Ev):void{let x:Ev=e;if(x.type==="add"){c(x);print(x.n);}}'],
 ["flecha que la lee después de reasignarla",'let x:Ev={type:"add",n:1};if(x.type==="add"){const h=():number=>x.n;x={type:"reset"};print(h());}'],
 ["bucle que la cambia",'let x:Ev={type:"add",n:1};if(x.type==="add"){for(let i=0;i<2;i=i+1){print(x.n);x={type:"reset"};}}'],
 ["for…of que la cambia",'let x:Ev={type:"add",n:1};if(x.type==="add"){for(const i of [1,2]){print(x.n);x={type:"reset"};}}'],
 ["for…of que la presta",'function c(e:ref<Ev>):void{e={type:"reset"};} let x:Ev={type:"add",n:1};if(x.type==="add"){for(const i of [1,2]){print(x.n);c(x);}}'],
 ["comprobada solo dentro de un bucle",'function f(e:Ev,xs:number[]):number{for(const i of xs){if(e.type!=="add")continue;print(e.n);} return e.n;}'],
 ["o con otra condición",'function f(e:Ev,b:boolean):number{if(e.type==="add"||b)return e.n;return 0;}'],
 ["campo de un objeto prestado",'interface C{e:Ev} function m(k:ref<C>):void{k.e={type:"reset"};} function f(i:C):void{let c:C=i;if(c.e.type==="add"){m(c);print(c.e.n);}}'],
 ["sin comprobar",'function f(e:Ev):number{return e.n;}'],
 ["case que cae en el siguiente",'function f(e:Ev):number{switch(e.type){case "reset":case "add":return e.n;}}'],
 ["case con break antes del final",'function f(e:Ev):number{switch(e.type){case "reset":break;} return e.n;}'],
] as const)test(`checker: unión discriminada (#497): ${name}`,()=>error(ev497+source,/no declara el miembro 'n'/));
test('checker: uniones discriminadas (#497): literales y exhaustividad',()=>{
 error(ev497+'const y:Ev={type:"otro"};',/Ninguna alternativa de la unión tiene ese 'type': puede ser "add" \| "reset"/);
 error(ev497+'const y:Ev={type:"add"};',/Falta el campo 'n'/);error(ev497+'const y:Ev={type:"reset",n:1};',/Campo desconocido 'n'/);
 error(ev497+'function f(e:Ev):number{switch(e.type){case "add":return 1;}}',/E3004/);
 error(ev497+'function f(e:Ev):number{switch(e.type){case "add":return 1;case "zzz":return 2;} return 0;}',/no pertenece a/);
 error('enum E{X,Y} function f(e:E):number{switch(e){case E.X:return 1;}}',/E3004/);
 check(ev497+'function f(e:Ev):number{switch(e.type){case "add":return e.n;case "reset":return 0;}} function g(e:Ev):number{if(e.type!=="add")return 0;print("log");return e.n;}');
});
test('checker: export type de un objeto y tipos sin nombre en la API pública (#501)',()=>{
 check('export type T={a:string};export const d:T={a:"x"};export type U={t:"a";v:number}|{t:"b"};export function f(u:U):T{return d;}export const l={z:1};export function g(o:{q:number}):number{return o.q;}');
 check('export type T={a:string;hijo?:{b:number[]}};export class C{t:T={a:"x"};}');
 error('interface Priv{x:number} export type T={a:Priv[]};',/E4401.*tipo privado 'Priv'/);
 error('type Q={b:number};export function h(q:Q):number{return q.b;}',/E4401.*alias privado 'Q'/);
});
test('checker: dos funciones o métodos con los mismos parámetros (#489)',()=>{
 const again=/ya está declarada con los mismos parámetros en la línea 1/;
 error('function d(v:number):void{} function d(v:number):void{}',again);error('function d(v:number):void{} function d(w:number):string{return "";}',again);
 error('class A{m(x:number):void{} m(y:number):number{return 1;}}',again);error('function g<T>(x:T):T{return x;} function g<U>(y:U):U{return y;}',again);
 check('class A{m(x:number):void{} static m(x:number):void{} m(s:string):void{}} class B{m(x:number):void{}}');
 check('function k(a:string):string;function k(a:number):string;function k(a:string|number):string{return "k";}');
 check('function z(a:number):void{function i(b:number):void{} i(a);} function z(a:string):void{function i(b:number):void{} i(1);}');
 check('function a(x:number):number{return x;} function a(...x:number[]):number{return x.length;} function b<T extends string>(x:T):T{return x;} function b<T extends number>(x:T):T{return x;}');
});
// Sintaxis de TypeScript (#532).
for(const [name,source,pattern] of [
 ["flecha sin tipos ni contexto",'const f=(x)=>x+1;',/'x' necesita tipo/],
 ["la flecha devuelve otra cosa",'function g(cb:(n:number)=>string):string{return cb(1);} g((n)=>n);',/se esperaba '\(number\)=>string'/],
 ["sobran parámetros",'function g(cb:(n:number)=>string):string{return cb(1);} g((a,b)=>"x");',/'b' necesita tipo/],
 ["callback de un campo sin comprobar",'interface O{cb?:(n:number)=>void} function k(o:O):void{o.cb(1);}',/'cb' puede no estar/],
 ["condición sin valor",'if(print("x"))print(1);',/no sirve como condición/],
 ["campo readonly de un tipo objeto",'const t:{readonly a:number}={a:1};t.a=2;',/inmutable/],
 ["|| no asegura el valor",'function l(s:string|undefined):number{if(s||true)return s.length;return 0;}',/no declara el miembro 'length'/],
 ["genérica con otro tipo",'interface Caja<T>{item:T} const c:Caja<number>={item:"a"};',/E3001/],
] as const)test(`checker: sintaxis de TypeScript (#532): ${name}`,()=>error(source,pattern));
test('checker: sintaxis de TypeScript (#532): lo comprobado con if (x) y con !x',()=>{
 check('function f(x?:string):number{if(!x)return 0;return x.length;} interface O{a?:{b?:string}} function g(o:O):string{if(o.a?.b)return o.a.b;return "";} function h(x:string|undefined):string{const y=x||"d";return y.toUpperCase();} function i(x:{n:number}|undefined):number{return x&&x.n>1?x.n:0;}');
 check('interface Caja<T>{item:T;otra?:Caja2<T>} interface Caja2<T>{item:T} type Par<A,B>={a:A;b:B};type Res<T>={ok:true;value:T}|{ok:false;error:string};function f<T>(x:T):Par<T,{y:T}>{return {a:x,b:{y:x}};} const r:Res<Caja<number>>={ok:true,value:{item:1}};if(r.ok)print(r.value.item);print(f(1).b.y);');
});
// Closures que modifican una variable y sobreviven a la función que la declara (antes, E4210).
for(const[name,source]of [
 ["directEscape",'function f():()=>number{let x=0;return ():number=>{x+=1;return x;};}'],
 ["aliasEscape",'function f():()=>number{let x=0;const g=():number=>{x+=1;return x;};const h=g;return h;}'],
 ["arrayEscape",'type Reader=()=>number;function f():Reader[]{let x=0;const g=():number=>{x+=1;return x;};return [g];}'],
 ["pushEscape",'type Reader=()=>number;function f():Reader[]{let x=0;const g=():number=>{x+=1;return x;};let a:Reader[]=[];a.push(g);return a;}'],
 ["transitiveEscape",'function f():()=>number{let x=0;const g=():number=>{x+=1;return x;};return ():number=>g();}'],
 ["globalEscape",'let global:()=>number=():number=>1;function f():void{let x=0;const g=():number=>{x+=1;return x;};global=g;}'],
 ["topLevelBlockToGlobal",'let global:()=>number=():number=>1;for(let i=0;i<2;i=i+1){let x=0;const g=():number=>{x+=1;return x;};global=g;}'],
 ["native safety: aliases do not erase closure risk through cycles",'function f():()=>number{let x=0;const risky=():number=>{x+=1;return x;};let a:()=>number=():number=>1;let b=a;a=b;b=risky;return a;}'],
 ["native safety: unsafe array extraction retains provenance",'type Reader=()=>number;function f():Reader{let x=0;const a:Reader[]=[():number=>{x+=1;return x;}];return a[0];}'],
 ["native safety: callback field of a returned interface retains provenance",'interface I{run:()=>number;}function f():I{let x=0;const g=():number=>{x+=1;return x;};const i:I={run:g};return i;}'],
 ["native safety: nested mutation marks all transported captures as references",'function f():()=>number{let x=0;let y=0;return ():number=>{const inc=():number=>{x+=1;y+=1;return x+y;};return inc();};}'],
 ["retained",'let saved:()=>number=():number=>1;function keep(f:()=>number):void{saved=f;}function use():void{let n=0;keep(():number=>{n+=1;return n;});}'],
 ["transitiveRetained",'let saved:()=>number=():number=>1;function keep(f:()=>number):void{saved=f;}function outer(f:()=>number):void{keep(f);}function use():void{let n=0;outer(():number=>{n+=1;return n;});}'],
 ["nestedRetained",'let saved:()=>number=():number=>1;function keep(f:()=>number):void{const g=():void=>{saved=f;};g();}function use():void{let n=0;keep(():number=>{n+=1;return n;});}'],
 ["identityEscape",'function identity(f:()=>number):()=>number{return f;}function use():()=>number{let n=0;return identity(():number=>{n+=1;return n;});}'],
 ["native effects preserves opaque interface callback retention",'interface I{keep(cb:()=>number):void;}function use(i:I):void{let n=0;i.keep(():number=>{n+=1;return n;});}'],
 ["retained Node stream callbacks reject mutable stack captures",'import process from "estatic:process"; function f():void{let count=0;process.stdin.on("data",(chunk:string):void=>{count=count+1;});}'],
 ["retained ChildProcess callbacks reject mutable stack captures",'import child_process from "estatic:child_process"; function f():void{let codeOut=0;const child=child_process.spawn("cat",[]);child.on("close",(code:number):void=>{codeOut=code;});}'],
 ["native block return inference retains escape checking",'function f():()=>number{let n=0;return ()=>{n+=1;return n;};}'],
 ["native rest callbacks cannot escape through global aggregate storage",'type Fn=()=>number;let saved:Fn[]=[];function retain(...callbacks:Fn[]):void{saved=callbacks;}function run():void{let n=0;retain(():number=>{n+=1;return n;});}'],
 ["native array push cannot retain a reference closure in global storage",'type Fn=()=>number;let saved:Fn[]=[];function f():void{let n=0;saved.push(():number=>{n+=1;return n;});}'],
 ["native map identity cannot hide a reference callback escape",'type Fn=()=>number;function f():Fn[]{let n=0;const cb:Fn=():number=>{n+=1;return n;};const a:Fn[]=[cb];return a.map((fn:Fn):Fn=>fn);}'],
 ["native union callbacks cannot hide a reference capture on return",'union U=Action(()=>number)|None;function f():U{let n=0;return Action(():number=>{n+=1;return n;});}'],
 ["native match preserves escaping callback return provenance",'type Fn=()=>number;function f():Fn{let n=0;return match(1,[otherwise(():Fn=>():number=>{n+=1;return n;})]);}'],
 ["native match returned subject callbacks preserve capture provenance",'type Fn=()=>number;function f():Fn{let n=0;const cb:Fn=():number=>{n+=1;return n;};return match(cb,[otherwise((fn:Fn):Fn=>fn)]);}'],
 ["escapingFrame",'async function use(cb:()=>number):Promise<number>{return cb();}function make():Promise<number>{let n=0;return use(():number=>{n+=1;return n;});}'],
 ["spawnFrame",'async function use(cb:()=>void):Promise<void>{cb();}function f():void{let n=0;spawn(use(():void=>{n+=1;}));}'],
 ["native async returned callback retains the capture of its input",'type F=()=>number;async function identity(cb:F):Promise<F>{return cb;}async function outer():Promise<F>{let n=0;return await identity(():number=>{n+=1;return n;});}'],
 ["native async rejects a task frame escaping the block of a reference capture",'async function use(cb:()=>void):Promise<void>{cb();}async function run():Promise<void>{let t=sleep(1);{let n=0;t=use(():void=>{n+=1;});}await t;}'],
 ["native async external code cannot silently retain a local reference closure",'async function external(cb:()=>void):Promise<void>;async function run():Promise<void>{let n=0;const t=external(():void=>{n+=1;});await t;}'],
 ["callbackEscape",'class C{cb:()=>number;}function f():C{let n=0;return new C(():number=>{n+=1;return n;});}'],
 ["timerCapture",'function f():void{let n=0;setTimeout(():void=>{n+=1;},1);}'],
 ["routeCapture",'import http from "estatic:http"; function f():void{let n=0;const app=http.express();app.get("/",(req:Request,res:Response):void=>{n+=1;});}'],
 ["campo del constructor",'class C{f:()=>number;constructor(){let n=0;this.f=():number=>{n+=1;return n;};}}'],
 ["campo de otro objeto",'class C{f:()=>number;constructor(f:()=>number){this.f=f;}}function g(o:ref<C>):void{let n=0;o.f=():number=>{n+=1;return n;};}'],
 ["closureEscape",'function f():()=>number{let n=0;const a=[():number=>{n+=1;return n;}];for(const cb of a){return cb;}return ():number=>0;}'],
 ["readonlyCapture",'function f():()=>number{let [x]=[1];return ():number=>{x+=1;return x;};}'],
 ["closureCarrier",'function f():()=>number{let n=0;const [cb]=[():number=>{n+=1;return n;}];return cb;}'],
 ["namedEscape",'function f():()=>number{let n=0;function g():number{n+=1;return n;}return g;}'],
 ["intersectionEscape",'interface A{cb:()=>number;}interface B{x:number;}function f():A&B{let n=0;const a:A&B={cb:():number=>{n+=1;return n;},x:1};return a;}'],
 ["callbackEscape 2",'function f():()=>number{let n=0;const o=optionalSome(():number=>{n+=1;return n;});return o.value();}'],
 ["callbackEscape 3",'let stored:()=>number=():number=>0;function f(n:number,cb:()=>number):void{stored=cb;}function g():void{let x=1;f(cb:():number=>{x+=1;return x;},n:0);}'],
 ["capturedEscape",'type Fn=()=>number;let m=new Map<string,Fn>();function f():void{let n=0;m.set("s",():number=>{n+=1;return n;});}'],
 ["returnedClosure",'function f():Optional<()=>number>{let n=0;const o:Optional<number> =optionalSome(1);return o.map((x:number):()=>number=>():number=>{n+=x;return n;});}'],
 ["returnedReference",'type Fn=()=>number;function f():Fn[]{let n=0;const a=[1];return a.map((x:number):Fn=>():number=>{n+=x;return n;});}'],
] as const)test(`closure compartida: ${name}`,()=>shares(source));
for(const[name,source]of Object.entries({
  this:'class C{n:number=0;f():()=>number{return ():number=>{this.n+=1;return this.n;};}}',
  prestamo:'function f(a:ref<number[]>):()=>void{return ():void=>{a.push(1);};}',
}))test(`una closure que sale no puede llevarse ${name}`,()=>error(source,/E4210/));
test('una closure que se usa a sí misma no se guarda si no sale de la función',()=>{const g=check('function f():number{const fact=(n:number):number=>n<=1?1:n*fact(n-1);return fact(5);}');assert.deepEqual(g.captures.map((c:any)=>c.mode),['scoped']);});
test('una closure const autorrecursiva que escapa usa modo self sin ciclo fuerte',()=>{const g=check('function make():(n:number)=>number{const fact=(n:number):number=>n<=1?1:n*fact(n-1);return fact;}');assert.deepEqual(g.captures.map((c:any)=>c.mode),['self']);});
test('una variable de una closure no se lee antes de declararse',()=>error('function f():void{print(x);const x=1;const g=():void=>{print(x);};g();}',/E4001/));
test('checker: operador no definido en clase nombra la clase y el operador (#490)',()=>{
 const files={'v.ts':'export class V { x: number; constructor(x: number) { this.x = x; } "+"(o: constRef<V>): V { return new V(this.x + o.x); } }'};
 const g=error('import { V } from "./v"; const a: V = new V(1); const c: V = a - a;',/La clase 'V' no define el operador '-'/ ,files);
 for(const d of g.diagnostics)assert.doesNotMatch(d.message,/#\d+/);
 const u=error('import { V } from "./v"; const a: V = new V(1); const c: V = -a;',/La clase 'V' no define el operador '-'/ ,files);
 for(const d of u.diagnostics)assert.doesNotMatch(d.message,/#\d+/);
 const iface=error('const o = { x: 1 }; const n = o - 1;',/Operador numérico sobre '\{ x: number \}'/);
 for(const d of iface.diagnostics)assert.doesNotMatch(d.message,/#\d+/);
});
test('checker: valor por defecto al desestructurar un campo ausente (#498)',()=>{
 const g=check('const { a, b = 2 } = { a: 1 }; print(a + b);');
 for(const [name,type] of [['a','number'],['b','number']]){const sid=g.binding.symbols.findIndex((s:any)=>s.name===name);assert.equal(g.symbolTypes[sid],type);}
 check('const { a, b: texto = "ok", c = a + 1 } = { a: 1 }; print(texto, c);');
 check('interface I { a: number; } const o: I = { a: 1 }; const { a, b = 2 } = o; print(a + b);');
 error('const { a, b } = { a: 1 };',/no declara el miembro 'b'/);
 error('const { b = 2 } = 1;',/no declara el miembro 'b'/);
 constantNumberResult('const { a, b = 2 } = { a: 1 }; return a + b;',3);
});
test('checker: comptime decodifica escapes en template literals (#500)',()=>{
 const g=check('const s = comptime((): string => { return `a\\x1b[0m`; }); print(s);');
 assert.equal(nativeConstants(g).at(-1).value,'a\x1b[0m');
 const h=check('const s = comptime((): string => { const v = "ok"; return `${v}\\n\\t\\u0041\\x1b[0m`; }); print(s);');
 assert.equal(nativeConstants(h).at(-1).value,'ok\n\tA\x1b[0m');
});
test('checker: identificadores Unicode (#492)',()=>{
 check('interface Año { número: number; } const año: Año = { número: 2026 }; function función(entrada: Año): number { return entrada.número; } print(función(año));');
});
