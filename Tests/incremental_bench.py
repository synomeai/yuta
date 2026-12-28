"""検査完了までの実時間。各系列は新しいプロセスから始める。"""
import json, os, subprocess, sys, time
from pathlib import Path
from contextlib import nullcontext

work = Path(".work/bench/input")
work.mkdir(parents=True, exist_ok=True)
cases = "first same append front middle type independent error fix".split()

def generated(n, kind, case):
    # 定数だけの列を独立させる。他は引数を受け、鎖は 20 個ずつで区切る。
    groups = 4 if kind == "modules" else 1
    spec = kind == "spec"
    head = "data B { A; Z; } data D { K; }"
    if spec:
        head = "Spec S { " + head + " fn source(x: B): B; }\nImpl I : S { fn source(x) { x } }"
        if case == "type":
            head = head.replace("source(x: B)", "source(x: B, flag: B)").replace("source(x)", "source(x, flag)")
        if case == "front":
            head = head.replace("source(x) { x }", "source(x) { A }")
    rows = []
    for i in range(n):
        edit = (case,i) in [("front",0),("middle",n//2),("independent",n-1)]
        wrong = case=="error" and i==n-1
        if kind=="constants":
            ty,body = ("D","K") if case=="type" and i==0 else ("B","Z" if edit else "A")
            rows.append(f"fn f{i}: {ty} {{ {'K' if wrong else body} }}")
            continue
        # 鎖の末尾は独立。10 個ごとに一つは引数を一度だけ使う。
        caller = (kind=="chain" and i%20 and i!=n-1) or i==1
        once = "once " if i%10==8 else ""
        body = "x" if once else "match x { A => Z; Z => A; }"
        if caller and not once:
            body = f"f{i-1}(x)"
        if spec and i==2:
            body = "source(x, A)" if case=="type" else "source(x)"
        if edit and not (spec and i==0):
            body = "match x { A => A; Z => Z; }"
        args = once+"x: B"
        if case=="type" and not spec:
            if i==0:
                args += ", flag: B"
                body = "match flag { A => x; Z => A; }"
            elif i==1:
                body = "f0(x, A)"
        rows.append(f"fn f{i}({args}): B {{ {'K' if wrong else body} }}")
    if case=="append":
        rows.append("fn extra: B { A }" if kind=="constants" else "fn extra(x: B): B { f0(x) }")
    result = [head] if spec else []
    for j in range(groups):
        prefix = "use S;" if spec else ("use M0;" if j else head)
        part = rows[j*n//groups:(j+1)*n//groups if j+1 < groups else None]
        result.append(f"Library M{j} {{ {prefix}\n" + "\n".join(part) + "\n}")
    return "\n".join(result)


def examples(name, src):
    # 本体は同じ値を返す別の書き方。型変更では引数を一つ増やし、呼出し側も直す。
    file, signature, call, arg, actual, body, changed = {
        "Compiler": (0, "fn plus(", "plus(", "spare: Stack", "Bottom", "match s {", "let t: Stack = s; match t {"),
        "Parser": (6, "fn word(", "word(", "spareStep: Step", "Out", "Got(Word(k, vs), r)", "let ws: Values = Word(k, vs); Got(ws, r)"),
        "Codegen": (1, "fn only(", "only(", "spareCode: Code", "Absent", "Off => Absent; On => c;", "On => c; Off => Absent;"),
    }[name]
    middle, error = src.copy(), src.copy()
    assert body in src[file]
    middle[file] = src[file].replace(body, changed, 1)
    error[file] = src[file].replace(body, "missingValue" if name=="Parser" else
                                   ("match missingValue {" if name=="Compiler" else "Off => missingValue; On => c;"), 1)
    typed = [s.replace(call, call+actual+", ").replace(signature+actual+", ", signature+arg+", ") for s in src]
    assert signature+arg in typed[file] and any(call+actual in s for s in typed)
    first, other, ty = {
        "Compiler": ("0 => a;", "0 => let z: Num = a; z;", "Num"),
        "Parser": ("0 => Out;", "0 => let z: Step = Out; z;", "Step"),
        "Codegen": ("{ code(t, l) }", "{ let z: Code = code(t, l); z }", "Code"),
    }[name]
    assert first in src[file]
    front, append = src.copy(), src.copy()
    front[file] = src[file].replace(first,other,1)
    head, tail = src[file].rsplit("}",1)
    append[file] = head + f"  fn extra(x: {ty}): {ty} {{ x }}\n}}" + tail
    # 独立した宣言を足した版を先に検査し、その本体だけを替える。
    independent = side(src,"Z")
    return list(zip(cases,(src,src,append,front,middle,typed,independent,error,src)))


def side(src, value):
    nearby = f"Library Nearby {{ data Flag {{ A; Z; }} fn flag(x: Flag): Flag {{ {value} }} }}"
    return [*src[:-1], src[-1]+"\n"+nearby+"\n"]


def workloads():
    for n in (100,1000):
        for kind in ("chain","independent","modules","spec","constants"):
            yield kind+str(n), [(case,[generated(n,kind,case)]) for case in cases]
    for name, files in [
        ("Compiler", ["Compiler"]),
        ("Parser", ["Parser/"+x for x in "Grammar Action Sets Lookahead Spec Brackets Descent DescentProof".split()]),
        ("Codegen", ["Codegen/"+x for x in "Spec Direct Proof".split()])]:
        src = [Path("Examples", x+".yuta").read_text() for x in files]
        yield name, examples(name,src)

base = work.parent / "yuta-847a632ef0eafaacff4974c9b5dadac4d1c0e65b"
exe = Path(".lake/build/bin/yuta")


def ordinary(binary, paths):
    with (work/"log").open("w") as log:
        start = time.perf_counter_ns()
        p = subprocess.Popen([binary,*paths], stdout=log, stderr=log)
        _,status,ru = os.wait4(p.pid,0)
        wall = time.perf_counter_ns() - start
        p.returncode = os.waitstatus_to_exitcode(status)
    rss = ru.ru_maxrss if sys.platform=="darwin" else ru.ru_maxrss*1024
    return dict(code=p.returncode, wall=wall, rss=rss)


def request(p):
    start = time.perf_counter_ns()
    print("check",file=p.stdin,flush=True)
    for line in p.stdout:
        if line.startswith("@watch "):
            wall = time.perf_counter_ns()-start
            fields = line.split()
            r = {k:int(v) for k,v in zip(fields[2::2],fields[3::2]) if v.isdigit()}
            r["rss"] *= 1024
            return dict(code=int(fields[1]), wall=wall, **r)
    raise RuntimeError(p.wait())


def resident(paths, off=False):
    return subprocess.Popen([exe,"watch","--stdin",*(["--off"] if off else []),*paths],
                            stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,text=True)


def write(paths, src):
    assert len(paths) == len(src)
    for path, text in zip(paths, src):
        path.write_text(text)


def measure(name, series, paths, rep, modes):
    slow = False
    # 一系列ずつ交互に走らせる。停止中の別の監視プロセスも残さない。
    for label in (reversed(modes) if rep%2 else modes):
        watch = label in ("watch","off")
        with resident(paths,label=="off") if watch else nullcontext() as p:
            if watch:
                time.sleep(.05)
            for i, (case, src) in enumerate(series):
                if watch and i > 1 and case != "fix" and series[i-1][1] != series[0][1]:
                    original = series[0][1]
                    if case=="independent" and name in ("Compiler","Parser","Codegen"):
                        original = side(original,"A")
                    write(paths, original)
                    reset = request(p)
                    assert reset["code"] == 0, (name,case,reset)
                write(paths, src)
                row = request(p) if watch else ordinary(base if label=="base" else exe, paths)
                assert row["code"] == int(case=="error"), (name,case,label,row)
                slow |= row["wall"] > 20_000_000_000
                print(json.dumps(dict(name=name, case=case, rep=rep, mode=label, **row)), flush=True)
            if watch:
                print("quit",file=p.stdin,flush=True)
                assert p.wait() == 0
    return slow


def growth():
    for kind in ("chain", "independent", "spec"):
        for n in (125, 250, 500, 1000, 2000):
            yield kind+str(n), [(case, [generated(n, kind, case)]) for case in ("first", "middle")]
    for n in (16, 32, 64, 128, 256, 512):
        src = "\n".join(f"Spec Q{i} {{ data N{i} {{ Z{i}; }} fn f{i}: N{i}; }} "
                         f"Impl I{i} : Q{i} {{ fn f{i} {{ Z{i} }} }}" for i in range(n))
        yield "pairs"+str(n), [("first", [src])]


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv)>1 else "pair"
    kinds = {"pair": ("base","cli","off","watch"), "control": ("off","watch"),
             "growth": ("watch",)}
    if mode not in kinds:
        raise SystemExit("python3 Tests/incremental_bench.py pair|control|growth [NAME ... | --all]")
    if mode=="pair" and not base.exists():
        subprocess.run([sys.executable,"Tests/incremental_baseline.py"],check=True,stdout=sys.stderr)
    wanted = sys.argv[2:] or (["independent125"] if mode=="growth" else ["independent100"])
    for name,series in (growth() if mode=="growth" else workloads()):
        if "--all" in wanted or name in wanted:
            paths = [work/f"p{i}.yuta" for i in range(len(series[0][1]))]
            slow = False
            for rep in range(5):
                slow |= measure(name, series, paths, rep, kinds[mode])
                if rep>=2 and slow:
                    break
