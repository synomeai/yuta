"""Check hand-written exchange rules and sample additional concrete programs."""
from itertools import product
from random import Random
from subprocess import PIPE
from tempfile import TemporaryDirectory
from pathlib import Path

from limit import HERE, ROOT, run

exe = ROOT / ".lake/build/bin/yuta"
cases, probes = HERE/"cases", HERE/"probes"

def yuta(*args, ok=True):
    p = run([exe,*args],stdout=PIPE,stderr=PIPE,text=True)
    assert p.returncode == (0 if ok else 1), (args,p.returncode,p.stdout,p.stderr)
    return p.stdout.strip() if ok else p.stderr

def check(files, name, value):
    assert yuta(*files) == "checked"
    got = yuta("run",*files,"--",name)
    assert got == value, (files,got,value)
    print(files[-1].stem,got)

def examples(tmp):
    for file, answer in [("GenericBad","(Off, On)"), ("Digits","(Off, On)"),
                         ("Drop","(On, Off)"), ("Route","(Off, On)"), ("Holds","(Off, Off)")]:
        check([probes/(file+".yuta")],"Client.both",answer)
    check([probes/"Tree.yuta"],"Client.check","(Off, (Off, On))")
    check([probes/"Evidence.yuta"],"M.both","(On, On)")
    check([cases/"Ix.yuta",probes/"IxFill.yuta"],"Client.both","(Off, Off)")
    assert yuta(probes/"Store.yuta") == "checked"
    check([probes/"Store.yuta",probes/"Plugin.yuta"],"Client.answer","On")
    for f in ["Common","Eq","Poly","High","Once"]:
        assert yuta(cases/(f+".yuta")).startswith("checked")
    assert yuta(probes/"Uniform.yuta").startswith("checked, open: Uniform.X, Uniform.Y, Uniform.Q")
    assert yuta(cases/"HighBad.yuta",ok=False)
    def reject(path,a,b,part):
        s = path.read_text()
        assert a in s
        tmp.write_text(s.replace(a,b))
        err = yuta(tmp,ok=False)
        assert part in err,err
        print(path.stem,err.splitlines()[0])
    reject(cases/"Once.yuta","(once x: State2)","(x: State2)","expected")
    reject(probes/"Tree.yuta","sample2 { More(Leaf) }","sample2 { Added }","expected")
    reject(probes/"Tree.yuta","sample { More(Leaf) }","sample { Gone }","expected")
    reject(probes/"Evidence.yuta","fn ask2(y,h) { On }","fn ask2(y,h) { Off }","Off")
    reject(probes/"Store.yuta","law live: Holds(start);","law live: Holds(start); fn take: Holds(start) { live }","uses the law")
    reject(probes/"Uniform.yuta","Z => x;", "Z => i;", "i")

def random_program(rng):
    # Sample both tables, R, and a move. Keep exactly the legal ones.
    bit = range(2)
    pair = list(product(bit,repeat=2))
    def table(): return [rng.randrange(2) for _ in bit]
    while True:
        r = [p for p in pair if rng.randrange(2)]
        a,b = table()
        f,g,u,v,m = [table() for _ in range(5)]
        if ((a,b) in r and all((i,m[i]) in r for i in bit)
                and all((f[i],g[j]) in r and u[i]==v[j] for i,j in r)):
            break
    def arms(p):
        return " ".join(f"R{i}{j} => {p(i,j)};" for i,j in r)
    def out(b): return ["Off","On"][b]
    rows = " ".join(f"R{i}{j}: R(A{i},B{j});" for i,j in r)
    return f"""Library Data {{ data Bit {{ Off; On; }} }}
Spec Old {{ use Data; data X; fn start: X; fn tick(x: X): X; fn see(x: X): Bit; }}
Spec New {{ use Data; data Y; fn start2: Y; fn tick2(y: Y): Y; fn see2(y: Y): Bit; }}
Spec Exchange {{ use Old; use New;
  data R(x: X,y: Y); fn move(x: X): Y;
  law root: R(start,start2); law moved(x: X): R(x,move(x));
  law ticks(x: X,y: Y,r: R(x,y)): R(tick(x),tick2(y));
  law sees(x: X,y: Y,r: R(x,y)): see(x) == see2(y);
}}
Impl O : Old {{ data X {{ A0; A1; }} fn start {{ A{a} }}
  fn tick(x) {{ match x {{ A0 => A{f[0]}; A1 => A{f[1]}; }} }}
  fn see(x) {{ match x {{ A0 => {out(u[0])}; A1 => {out(u[1])}; }} }}
}}
Impl N : New {{ data Y {{ B0; B1; }} fn start2 {{ B{b} }}
  fn tick2(y) {{ match y {{ B0 => B{g[0]}; B1 => B{g[1]}; }} }}
  fn see2(y) {{ match y {{ B0 => {out(v[0])}; B1 => {out(v[1])}; }} }}
}}
Impl M : Exchange {{ use O; use N; data R(x: X,y: Y) {{ {rows} }}
  fn move(x) {{ match x {{ A0 => B{m[0]}; A1 => B{m[1]}; }} }}
}}
Proof P : Exchange for M {{
  law root {{ R{a}{b} }}
  law moved(x) {{ match x {{ A0 => R0{m[0]}; A1 => R1{m[1]}; }} }}
  law ticks(x,y,r) {{ match r {{ {arms(lambda i,j:f'R{f[i]}{g[j]}')} }} }}
  law sees(x,y,r) {{ match r {{ {arms(lambda i,j:'refl')} }} }}
}}
Library Client {{ use Exchange;
  fn both: (Bit,(Bit,Bit)) {{ let s = tick(start);
    (see(tick(s)),(see2(tick2(move(s))),see2(tick2(tick2(start2))))) }}
}}"""

def main():
    with TemporaryDirectory(dir=HERE) as d:
        path = Path(d)/"Sample.yuta"
        examples(path)
        rng = Random(72)
        for _ in range(16):
            path.write_text(random_program(rng))
            assert yuta(path) == "checked"
            got = yuta("run",path,"--","Client.both")
            assert got in ["(Off, (Off, Off))","(On, (On, On))"], path.read_text()
        print("16 random checked programs, all three answers agree")

if __name__ == "__main__":
    main()
