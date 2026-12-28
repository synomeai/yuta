import {makeMove} from "../../Yuta/Runtime/move.mjs";
import assert from "node:assert/strict";

const base = 1024;
const types = {
  num:{words:1}, bytes:{words:2}, fn:{words:1}, empty:{words:0},
  bytes2:{words:4,pair:["bytes","bytes"]},
  pair:{words:2,pair:["fn","fn"]},
  D:{words:1,makers:[["C",["num"]]]},
  E:{words:1,makers:[["C",["fn"]]]},
  erased:{words:1,makers:[["C",[null,"num","empty"]]]},
  equivalent:{words:2,pair:["D","erased"]},
  mixed:{words:2,pair:["D","E"]},
  Node:{words:1,makers:[["End",[]],["Next",["Node"]]]},
  R:{words:3,record:true,makers:[["R",["num",null,"pair"]]]},
  opt:{words:3,opt:"R"}
};
const closures = {0:[],1:["fn","fn"],2:["bytes","bytes"]};
function fixture(pages=1) {
  const memory = new WebAssembly.Memory({initial:pages});
  const global = (x=base) => new WebAssembly.Global({value:"i64",mutable:true},BigInt(x));
  const wasm = {memory,top:global(),low:global(),floor:global(),dataStart:global(8),
    reset() { this.top.value = this.low.value = this.floor.value = BigInt(base); }};
  const move = makeMove({wasm,types,closures});
  const read = (p,i=0) => new DataView(memory.buffer).getBigUint64(Number(p)+8*i,true);
  const put = (...ns) => {
    const p = wasm.top.value;
    const v = new DataView(memory.buffer);
    ns.forEach((n,i) => v.setBigUint64(Number(p)+8*i,n,true));
    wasm.top.value += BigInt(8*ns.length);
    return p;
  };
  return {wasm,move,read,put};
}
{
  const {wasm,move,put,read} = fixture();
  put(11n,12n,13n,14n);
  const child = put(0n), p = put(0n,child);
  // The same second field must be left unchanged as a number and relocated as a pointer.
  const snapshot = wasm.memory.buffer.slice(0);
  assert.throws(()=>move("mixed",[p,p]),/conflicting cell layout/);
  assert.deepEqual(wasm.memory.buffer,snapshot);
  assert.equal(wasm.top.value,p+16n);
  assert.deepEqual(move("equivalent",[p,p]),[1024n,1024n]);
  assert.equal(read(1024n,1),child);
  assert.equal(wasm.top.value,1040n);
  assert.deepEqual(move("num",[-1n]),[2n**64n-1n]);
  assert.equal(wasm.top.value,1024n);
  assert.deepEqual(move("empty",[]),[]);
  assert.equal(wasm.top.value,1024n);
}
for (const d of [0,1,2,12,60,1000,100000]) {
  const {wasm,move,read,put} = fixture(40);
  put(1n,2n,3n);
  let p=put(0n);
  for(let i=0;i<d;i++) p=put(1n,p,p);
  for(let i=0;i<2;i++) {
    const stats={};
    const [n,x,y]=move("opt",[2n**63n,p,p],stats);
    assert.equal(n,2n**63n);
    assert.equal(x,y);
    assert.equal(stats.cells,d+1);
    assert.equal(stats.reads,1+3*d);
    assert.equal(stats.writes,stats.reads);
    assert.equal(stats.steps,6+2*d);
    assert.equal(Number(wasm.top.value),base+8+24*d);
    assert.equal(x,1024n);
    p=x;
  }
  for(let i=0;i<d;i++) {
    assert.equal(read(p),1n);
    assert.equal(read(p,1),read(p,2));
    p=read(p,1);
  }
  assert.equal(read(p),0n);
}
for (const mode of ["bytes","Node"]) {
  const {wasm,move,read,put} = fixture(40);
  let p=0n;
  const n=100000, isBytes=mode==="bytes";
  for(let i=0;i<n;i++) p=isBytes ? put(7n,p,0n) : put(1n,p);
  const stats={};
  const r=isBytes ? move("bytes2",[p,0n,p,0n],stats) : move("Node",[p],stats);
  if (isBytes) assert.deepEqual(r,[1024n,0n,1024n,0n]);
  assert.equal(stats.reads,n*(isBytes?3:2));
  assert.equal(stats.reads,stats.writes);
  assert.equal(Number(wasm.top.value),base+stats.writes*8);
  p=r[0];
  for(let i=0;i<n;i++) {
    assert.equal(read(p),isBytes?7n:1n);
    p=read(p,1);
  }
  assert.equal(p,0n);
}
let count=0;
for(const n of [0,1,7,8,9,16,17]) for(let i=0;i<=n;i++) for(let j=0;j<=n;j++) {
  const {wasm,move,read,put}=fixture();
  const data = new Uint8Array(wasm.memory.buffer);
  data[base-1]=91;
  put(13n);
  const a=wasm.top.value, e=a+BigInt(n);
  for(let l=0;l<n;l++) data[Number(a)+l]=l+1;
  wasm.top.value+=BigInt(8*(1+Math.floor(n/8)));
  const p=put(2n,a+BigInt(i),e,a+BigInt(j),e);
  const stats={};
  const [q,q2]=move("pair",[p,p],stats);
  assert.equal(q,q2);
  assert.equal(stats.arrays,1);
  const k=Math.min(i,j);
  assert.equal(Number(wasm.top.value),base+40+8*(1+Math.floor((n-k)/8)));
  for(const [l,b] of [i,n,j,n].entries()) assert.equal(Number(read(q,l+1)),base+40+b-k);
  for(let l=k;l<n;l++) assert.equal(data[base+40+l-k],l+1);
  assert.equal(data[base-1],91);
  count++;
}
{
  const {wasm,move,put}=fixture();
  put(1n,2n,3n,4n);
  const stats={};
  assert.deepEqual(move("bytes2",[1028n,1037n,1033n,1040n],stats),[1024n,1033n,1029n,1036n]);
  assert.equal(stats.arrays,1);
  assert.equal(wasm.top.value,1040n);
}
console.log("shared DAG depth 100000, 2 moves, deep bytes and data 100000, suffix pairs",count);
