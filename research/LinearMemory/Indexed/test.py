"""Run from any checkout after building yuta. All rejected examples have a
specific diagnostic, so missing imports or syntax errors cannot pass."""
import itertools
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
yuta = here.parents[2] / ".lake/build/bin/yuta"
spec, vector, spine, client, sealed, payload = [
    here / (p + ".yuta") for p in ("Spec", "Impl", "Spine", "Client", "Sealed", "Payload")
]

def invoke(files, fn=None, rows=(), reject=None):
    args = [yuta, *(["run"] if fn else []), *files, *(["--", fn, "-"] if fn else [])]
    stdin = "".join("\t".join(row) + "\n" for row in rows)
    r = subprocess.run(args, input=stdin, text=True, capture_output=True, timeout=60)
    log = r.stdout + r.stderr
    if reject:
        if r.returncode == 0 or not all(word in log for word in reject):
            raise RuntimeError(f"expected rejection {reject}, got {log}")
    elif r.returncode != 0 or (not fn and not r.stdout.startswith("checked")):
        raise RuntimeError(f"{args} failed: {log}")
    return r.stdout.strip().splitlines()

def equal(a, b):
    if a != b:
        raise RuntimeError(f"{a} != {b}")

bits = ["Off", "On"]
pairs = list(itertools.product(bits, repeat=2))
invoke([spec, client])
for impl in [vector, spine]:
    files = [spec, impl, client]
    equal(invoke(files), ["checked"])
    equal(invoke(files,"example",pairs), [f"({x}, ({y}, {y}))" for x,y in pairs])
    equal(invoke(files,"again",pairs), [y for x,y in pairs])
    rows = list(itertools.product(bits,bits,bits,bits,"ABCD","ABCD",bits))
    equal(invoke(files,"probe",rows), [x if i == j else cells["ABCD".index(j)]
                                       for *cells,i,j,x in rows])
equal(invoke([sealed],"sample",pairs), [y for x,y in pairs])
equal(invoke([sealed],"reopen",pairs), [y for x,y in pairs])
equal(invoke([payload],"inspect",[(x,) for x in bits]), ["Two(On, Off)", "Two(Off, On)"])

usage = ["does not use every value as declared"]
mismatch = ["type mismatch", "expected", "found"]
cases = [
    ("duplicate", "fn bad(index r: N, s: Region(r,0)): (Region(r,0), Region(r,0)) { (s,s) }", usage),
    ("drop", "fn bad(index r: N, s: Region(r,0)): Unit { Done }", usage),
    ("doubleClose", "fn bad(index r: N, s: Region(r,0)): Unit { match close(r,0,s) { Done => close(r,0,s); } }", usage),
    ("afterClose", "fn bad(index r: N, s: Region(r,1), i: Ref(r,1)): Bit { match close(r,1,s) { Done => see(r,1,s,i); } }", usage),
    ("wrongLength", "fn bad(index r: N, s: Region(r,1), i: Ref(r,2)): Bit { see(r,1,s,i) }", mismatch),
    ("wrongRegion", "fn bad(index r: N, index t: N, s: Region(r,1), i: Ref(t,1)): Bit { see(r,1,s,i) }", mismatch),
    ("capture", "fn bad(index r: N, s: Region(r,0)): (x: Bit) -> Unit { fn(x) { close(r,0,s) } }", usage),
    ("reuseOwner", "fn bad(index r: N, reuse s: Region(r,0)): Unit { close(r,0,s) }", ["sharing requires evidence"]),
]
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "Test.yuta"
    for name,body,reason in cases:
        path.write_text("Library Test { use Arena; " + body + " }\n")
        invoke([spec,path], reject=reason)
        print("rejected",name)
    path.write_text("""Library Test {
      use Sealed;
      fn mix(x: Bit, y: Bit): Bit {
        match create(x) { Live(r,s,i) => match close(r,s) { Done =>
          match create(y) { Live(t,b,j) => finish(t,b,i); };
        }; }
      }
    }""")
    invoke([sealed,path],reject=["found    Ref(r)", "expected Ref(t)"])
    print("rejected sealed cross-session read")
    path.write_text(sealed.read_text().replace("finish(t,b,j)", "finish(t,b,i)"))
    invoke([path], reject=["found    Ref(r)", "expected Ref(t)"])
    print("rejected escaped handle on reopened owner")
    path.write_text(payload.read_text().replace("data Cell", "type Cell"))
    invoke([path],reject=usage+["splitOwner"])
    print("rejected duplicate linear payload")
    path.write_text(vector.read_text().replace("Cons(j,x,t);", "Cons(j,b,t);"))
    invoke([spec,path],reject=["the two sides differ","b == x"])
    print("rejected no-op store")
print("1050 outputs matched")
