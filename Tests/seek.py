"""Scan parameters may be wider than one byte."""
import json
from pathlib import Path
import subprocess as sp
import tempfile

root = Path(__file__).resolve().parents[1]
bins = root / ".lake/build/bin"
files = ["Examples/Word/Word.yuta", "Examples/Word/Bytes.yuta", "Tests/Host/Seek.yuta"]
cases = [([0],256), ([],256), ([255],255), ([0],0), ([1],256), ([1,0],256),
         ([1],257), ([1]*15+[0],256), ([0]*16,257), ([1]*16+[0],256)]
text = ""
for bs, k in cases:
    row = "".join(f"More({x}, " for x in bs) + "End" + ")"*len(bs)
    text += f"{row}\t{k}\n"
answers = sp.check_output([bins/"yuta", "run", *files, "--", "Seek.has", "-"],
                          input=text, text=True, cwd=root, timeout=60).splitlines()
assert list(map(int,answers)) == [int(k%256 in bs) for bs,k in cases]
(root/".work").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root/".work") as tmp:
    base = Path(tmp)/"seek"
    sp.run([bins/"yuta-wasm",base,*files,"--","Seek.has"],check=True,cwd=root,timeout=90)
    sp.run(["node","-e","""
const w = new WebAssembly.Instance(new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))).exports;
for (const [[bs,k],want] of JSON.parse(process.argv[2])) {
  const p = w.top.value, e = p + BigInt(bs.length);
  new Uint8Array(w.memory.buffer).set(bs,Number(p));
  w.top.value = e;
  const got = w["Seek.has"](p,e,BigInt(k));
  if (got !== BigInt(want)) throw Error(JSON.stringify([bs,k,want,String(got)]));
}
""",base.with_suffix(".wasm"),json.dumps(list(zip(cases,answers)))],check=True,timeout=20)
print("Seek.has:",len(cases),"agree")
