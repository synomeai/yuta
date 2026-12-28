"""同じパスの内容を書き換え、通常の検査と監視の出力、診断、終了値を比べる。"""
import random
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/yuta"
work = ROOT / ".work"
work.mkdir(exist_ok=True)
rng = random.Random(9138)
total = 0


def sequence(edits, call=()):
    global total
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        files = [Path(tmp)/f"{i}.yuta" for i in range(len(edits[0]))]
        args = [*files, *(["--", *call] if call else [])]
        cmd = [BIN, *(["run"] if call else []), *args]
        log = Path(tmp)/"err"
        results = []
        with log.open("w") as err, subprocess.Popen(
                [BIN, "watch", "--stdin", *args], text=True,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as p:
            cursor = 0
            for edit in edits:
                if isinstance(edit,str):
                    print(edit,file=p.stdin,flush=True)
                    continue
                assert len(edit)==len(files)
                for f,source in zip(files,edit):
                    f.write_text(source)
                full = subprocess.run(cmd,text=True,capture_output=True,timeout=60)
                print("check",file=p.stdin,flush=True)
                out = []
                for line in p.stdout:
                    if line.startswith("@watch "):
                        break
                    out.append(line)
                else:
                    raise AssertionError(log.read_text())
                msg = log.read_text()
                observed = int(line.split()[1]), "".join(out), msg[cursor:]
                cursor = len(msg)
                expected = full.returncode, full.stdout, full.stderr
                assert observed == expected, (edit,observed,expected)
                fields = line.split()[2:]
                results.append((observed,dict(zip(fields[::2],fields[1::2]))))
                total += 1
            print("quit",file=p.stdin,flush=True)
            assert p.wait(timeout=10)==0
        return results


a = "Library L { data B { A; Z; } data D { K; } fn a: B { A } }"
b = "Library M { use L; fn b: B { a } fn c: B { b } }"
good = (a,b)
bad = (a.replace("a: B { A","a: D { K"),b)
changed = (a.replace("{ A }","{ Z }"),b)
edits = [good,good,bad,good,changed,"off",changed,"on",changed,"clear",changed,
         (a,b.replace("fn b: B { a }","")), (a,b.replace("fn c","fn b")),
         (b,a), (a,"\n"+b.replace("a }","missing }")), (a,b[:-1]),good]
r = sequence(edits,["M.c"])
assert [v[0][1].strip() for v in r[:5]] == ["A","A","","A","Z"]
assert [v[1]["whole"] for v in r[:8]] == "false true false true false false true false".split()
sequence(edits)
# 位置、負の探索、線形性、計算に依存する証明。
law = a[:-1]+" law same: a == A { refl } }"
resource = "Library R { type U { Token; } fn keep(x: U): U { x } }"
r = sequence([(law,), (law.replace("{ A }","{ Z }"),), (resource,),
              (resource.replace("{ x }","{ Token }"),), (resource,),
              (resource.replace("type U","data U").replace("{ x }","{ Token }"),)])
assert [v[0][0] for v in r] == [0,1,0,1,0,0]
spec = "Spec S { data B { A; Z; } fn a: B; }"
impl = "Impl I : S { fn a { A } }"
extra = "Spec T { data D { K; } fn d: D; } Impl J : T { fn d { K } }"
user = "Library U { use S; fn read: B { a } }"
s = (spec,impl,extra,user)
t = (spec,impl.replace("{ A }","{ Z }"),extra,user)
r = sequence([s,t,(spec,impl.replace("{ A }","{ K }"),extra,user),t,
              (impl,spec,extra,user), (spec,impl.replace("I :","Other :"),extra,user),
              (spec,impl,extra.replace("D;","B;"),user),s],["U.read"])
assert r[0][0][1].strip()=="A" and r[1][0][1].strip()=="Z",r
assert int(r[1][1]["checked"])==1 and int(r[1][1]["reused"])>0
assert r[2][0][0]==1 and r[3][1]["whole"]=="true"
assert r[1][1]["parsed"]=="1"
for name in ("Higher","Fold"):
    src = (ROOT/f"Tests/Transparency/{name}.yuta").read_text()
    different = src.replace("data Bit { A; }","data Bit { A; Z; }").replace("fn(x) { x }","fn(x) { Z }").replace("fn(y) { y }","fn(y) { Z }")
    r = sequence([(src,),(different,),(different.replace("{ Z }","{ missing }"),),(src,)],["Demo.works"])
    assert [v[0][1].strip() for v in r]==["A","Z","","A"], (name,r)
# 宣言順と名前解決も変える。壊れた候補は通常の失敗として照合する。
random_edits = []
for i in range(100):
    ds = ["fn a: B { "+rng.choice(["A","Z","missing","K"])+" }",
          "fn b: B { a }","fn c: B { b }"]
    rng.shuffle(ds)
    if rng.randrange(4)==0:
        ds.pop()
    if rng.randrange(5)==0:
        ds.append(ds[0])
    random_edits.append(("Library L { data B { A; Z; } data D { K; } "+" ".join(ds)+" }",))
sequence(random_edits,["L.c"])
# 新しい use の制約は、正常な世界を記憶した後にも適用する。
edge = ("Library A { use B; }", "Library B { }")
r = sequence([edge, (edge[0],"Library B { use A; }"), edge,
              ("Library A { use B; use B; }",edge[1]),edge])
assert [v[0][0] for v in r] == [0,1,0,1,0]
assert "each other" in r[1][0][2] and "twice" in r[3][0][2]
# 使われなくても型引数を未知のまま検査する。
generic = "Library Box { data Box[T] { Wrap(T); } }"
r = sequence([(generic,), (generic.replace("Wrap(T)", "Wrap(Missing)"),), (generic,)])
assert [v[0][0] for v in r] == [0,1,0]
assert r[-1][1]["whole"] == "true"
# 本体だけなら呼び出す側を残し、使用回数を変えれば直接の利用者まで戻る。
lib = "Library L { data B { A; Z; } fn a(x: B): B { x } fn b: B { a(A) } fn c: B { b } fn other: B { Z } }"
body = lib.replace("{ x }", "{ Z }")
once = lib.replace("a(x:", "a(once x:")
more = once[:-1] + " fn extra: B { c } }"
r = sequence([(x,) for x in [lib,body,lib,once,more,more.replace("{ c }","{ bad }"),more]],["L.c"])
assert [v[0][1].strip() for v in r] == ["A","Z","A","A","A","","A"], r
assert [int(r[i][1]["kernelReused"]) for i in [1,3,4]] == [1,1,2], r
assert [int(r[i][1]["replayed"]) for i in [1,3,4]] == [3,2,4], r
assert r[-1][1]["whole"] == "true"
assert int(sequence([good,changed])[1][1]["replayed"]) == 2
# 同じ参照名の値が変わった時、展開後の比較は呼出し側でもやり直す。
assert int(r[1][1]["bodyMisses"]) >= 2 and int(r[1][1]["bodyHits"]) >= 1, r[1]
shadow = lib.replace("fn b: B { a(A) }", "fn b: B { let a: B = A; a }")
renamed = shadow.replace("let a: B = A; a", "let x: B = A; x")
order = renamed.replace("fn c: B { b } fn other: B { Z }","fn other: B { Z } fn c: B { b }")
r = sequence([(x,) for x in [lib, shadow, renamed, order, body]],["L.c"])
assert [v[0][1].strip() for v in r] == ["A","A","A","A","Z"],r
# 引数の使用と各枝を含む核の判断を移す。外の定義を読む b は移さない。
match_fn = lib[:-1]+" fn flip(x: B): B { match x { A => Z; Z => A; } } }"
r = sequence([(match_fn,),(match_fn.replace("other: B { Z }","other: B { A }"),)])
assert int(r[1][1]["kernelReused"]) == 2, r
# 仕様の型と実装、呼出しを同じ回に替える。無関係な関数の項を残す。
use = user[:-1]+" fn other(x: B): B { x } }"
typed = (spec.replace("a:", "a(x: B):"),impl.replace("a { A", "a(x) { x"),use.replace("{ a }","{ a(Z) }"))
r = sequence([(spec,impl,use),typed,(typed[0],impl,typed[2]),typed],["U.read"])
assert [v[0][1].strip() for v in r] == ["A","Z","","Z"], r
assert int(r[1][1]["replayed"]) == 1 and r[3][1]["whole"] == "true",r
# 三つ目の成功で追い出された版に戻る。直前の二版の間では取り消しを繰り返せる。
third = lib.replace("{ x }", "{ A }")
r = sequence([(x,) for x in (lib,body,third,lib,third,lib)],["L.c"])
assert [x[1]["whole"] for x in r] == "false false false false true true".split(),r
assert [x[0][1].strip() for x in r] == ["A","Z","A","A","A","A"]
# 変更の二件目と追記で明らかな型違いを見つけた時は候補を作らない。

two = (a[:-1]+" fn more: B { Z } }",)
r = sequence([two,(two[0][:-1]+" fn wrong: B { K } }",), (two[0].replace("a: B { A","a: B { Z").replace("more: B { Z","more: B { K"),),two])
assert [x[0][0] for x in r] == [0,1,1,0]
assert [x[1]["attempted"] for x in r[1:3]] == ["false","false"]
assert r[-1][1]["whole"]=="true"
# 法則で拒まれた候補の後も成功した表からやり直す。修正は以前と違う本文。
fixed = law.replace("a: B { A","a: B { Z").replace("a == A","a == Z")
r = sequence([(law,),(law.replace("a: B { A","a: B { Z"),),(fixed,),(fixed,)])
assert [x[0][0] for x in r] == [0,1,0,0] and r[1][1]["attempted"]=="true",r
assert r[3][1]["whole"]=="true"
# 数の読み方も候補に付け、行がずれた後の位置へ移す。読み方がないと再読で必ず拒まれる。
digits = """Library L { data N { 0; S(N) = 1; } data B { A; Z; }
  fn two: N { 2 }
  fn far(x: B): N { match x { A => 3; Z => 1; } }
  fn low(x: N): B { match x { 0 => A; 1 => Z; S(S(y)) => A; } }
  fn other(x: B): B { x }
}"""
r = sequence([(x,) for x in (digits, digits.replace("{ x }","{ match x { A => Z; Z => A; } }"),
    digits.replace("  fn two","\n\n  fn two").replace("{ x }","{ A }"),
    digits.replace("2 }","4 }"), digits.replace("A => 3","A => Z"))],["L.far","A"])
assert [x[0][1].strip() for x in r[:4]] == [r[0][0][1].strip()]*4 and r[4][0][0] == 1, r
assert [int(x[1]["replayed"]) for x in r[1:4]] == [3,3,2], r
# `rewrite` の警告は毎回の展開で決まる。ほかの関数や利用先の本体を替えても通常と同じ。
idle = """Library L { data B { A; Z; }
  fn k(x: B): B { x }
  law kk(x: B): k(x) == x { refl }
  fn p(x: B): k(x) == k(x) { rewrite kk(x); refl }
  fn other(x: B): B { x }
}"""
r = sequence([(x,) for x in (idle, idle.replace("other(x: B): B { x","other(x: B): B { A"),
    idle.replace("k(x: B): B { x","k(x: B): B { match x { A => A; Z => Z; }").replace("== x { refl","== x { match x { A => refl; Z => refl; }"), idle)])
assert all(x[0][0]==0 for x in r) and "this rewrite leaves the goal" in r[1][0][1], r
assert int(r[1][1]["replayed"]) >= 1, r
print(f"増分検査と通常検査が {total} 件で一致")
