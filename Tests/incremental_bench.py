"""検査完了までの実時間。各系列は新しいプロセスから始める。"""
import json, os, subprocess, sys, time
from pathlib import Path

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
    front, error = src.copy(), src.copy()
    assert body in src[file]
    front[file] = src[file].replace(body, changed, 1)
    error[file] = src[file].replace(body, "missingValue" if name=="Parser" else
                                   ("match missingValue {" if name=="Compiler" else "Off => missingValue; On => c;"), 1)
    typed = [s.replace(call, call+actual+", ").replace(signature+actual+", ", signature+arg+", ") for s in src]
    assert signature+arg in typed[file] and any(call+actual in s for s in typed)
    return list(zip(("first","same","front","type","error","fix"),(src,src,front,typed,error,src)))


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

base = work.parent / "yuta-24324213ee976e8bd24cfaa9dfc051351353a37c"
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


def pair(name, series, paths, rep, mode):
    def write(src):
        for path,s in zip(paths,src):
            path.write_text(s)
    with resident(paths, mode=="off") as p:
        # 比較元を起動する前に監視側を入力待ちにしておく。
        time.sleep(0.1)
        for i,(case,src) in enumerate(series):
            if i > 1 and case!="fix":
                write(series[0][1])
                assert request(p)["code"] == 0
            write(src)
            # 直前の測定が終わってから次を起動する。奇数回は逆順。
            runs = [("watch", lambda: request(p))]
            if mode=="pair":
                runs.insert(0, ("base",lambda: ordinary(base,paths)))
                if i==0:
                    runs.append(("cli",lambda: ordinary(exe,paths)))
            for label,run in (reversed(runs) if rep%2 else runs):
                row = run()
                assert row["code"] == int(case=="error"), (name,case,row)
                print(json.dumps(dict(name=name,case=case,rep=rep,
                      mode="off" if mode=="off" else label,**row)),flush=True)
        print("quit",file=p.stdin,flush=True)
        assert p.wait() == 0


def control(name, series, paths, rep):
    # 同じ実行ファイルの監視同士を比べ、探索の改善と履歴の効果を分ける。
    with resident(paths) as on, resident(paths,True) as off:
        time.sleep(0.1)
        for i,(case,src) in enumerate(series):
            if i>1 and case!="fix":
                for path,s in zip(paths,series[0][1]):
                    path.write_text(s)
                assert request(on)["code"] == 0
            for path,s in zip(paths,src):
                path.write_text(s)
            order = [("watch",on),("off",off)]
            for label,p in (reversed(order) if rep%2 else order):
                r = request(p)
                assert r["code"]==int(case=="error")
                print(json.dumps(dict(name=name,case=case,rep=rep,mode=label,**r)),flush=True)
        for p in (on,off):
            print("quit",file=p.stdin,flush=True)
            assert p.wait()==0


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv)>1 else "pair"
    if mode not in ("pair","watch","off","control"):
        raise SystemExit("python3 Tests/incremental_bench.py pair|watch|off|control [NAME ... | --all]")
    if mode=="pair" and not base.exists():
        subprocess.run([sys.executable,"Tests/incremental_baseline.py"],check=True,stdout=sys.stderr)
    wanted = sys.argv[2:] or ["independent100"]
    for name,series in workloads():
        if "--all" in wanted or name in wanted:
            paths = [work/f"p{i}.yuta" for i in range(len(series[0][1]))]
            for rep in range(5):
                if mode=="control":
                    control(name,series,paths,rep)
                else:
                    pair(name,series,paths,rep,mode)
