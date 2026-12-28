"""検査完了までの実時間。各系列は新しいプロセスから始める。"""
import json, os, re, subprocess, sys
from pathlib import Path

work = Path(".work/bench/input")
work.mkdir(parents=True, exist_ok=True)
cases = "first same append front middle type independent error fix".split()

def generated(n, kind, case):
    # 先頭と中央以外の編集は末尾の独立な関数。型変更は利用側の型も合わせる。
    groups = 4 if kind == "modules" else 1
    spec = kind == "spec"
    head = "data B { A; Z; } data D { K; }"
    if spec:
        head = "Spec S { " + head + " fn source: B; }\nImpl I : S { fn source { A } }"
    rows = []
    for i in range(n):
        ty, body = "B", "A"
        if (kind == "chain" and 0 < i < n-1 and i%20) or i == 1:
            body = f"f{i-1}"
        if case == "type" and i < (20 if kind == "chain" else 2):
            ty = "D"
            if i == 0:
                body = "K"
        if (case, i) in [("front",0), ("middle", n//2), ("independent",n-1)]:
            body = "Z"
        if case == "error" and i == n-1:
            body = "K"
        if spec and case == "front" and i == 0:
            body = "A"
            head = head.replace("source { A","source { Z")
        if spec and i == 2:
            body = "source"
        rows.append(f"fn f{i}: {ty} {{ {body} }}")
    if case == "append":
        rows.append("fn extra: B { A }")
    result = [head] if spec else []
    for j in range(groups):
        prefix = "use S;" if spec else ("use M0;" if j else head)
        part = rows[j*n//groups:(j+1)*n//groups if j+1 < groups else None]
        result.append(f"Library M{j} {{ {prefix}\n" + "\n".join(part) + "\n}")
    return "\n".join(result)

def workloads():
    for n in (100,1000):
        for kind in ("chain","independent","modules","spec"):
            yield kind+str(n), [(case,[generated(n,kind,case)]) for case in cases]
    for name, files in [
        ("Compiler", ["Compiler"]),
        ("Parser", ["Parser/"+x for x in "Grammar Action Sets Lookahead Spec Brackets Descent DescentProof".split()]),
        ("Codegen", ["Codegen/"+x for x in "Spec Direct Proof".split()])]:
        src = [Path("Examples", x+".yuta").read_text() for x in files]
        yield name, [(case,src) for case in cases[:2]]

def record(name,case,rep,log,rss,mode):
    times = {k:int(v) for k,v in re.findall(r"\b(parse|split|link|read|total|checked|reused) (\d+)",log)}
    assert "total" in times and "split" in times, log
    print(json.dumps(dict(name=name,case=case,rep=rep,mode=mode,rss=rss,**times)),flush=True)

def watch(name, series, paths, rep):
    args = [".lake/build/bin/yuta","watch","--stdin",*paths]
    if sys.argv[1] == "off":
        args.insert(3,"--off")
    with subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,text=True) as p:
        def request(src):
            for path,s in zip(paths,src):
                path.write_text(s)
            print("check",file=p.stdin,flush=True)
            for line in p.stdout:
                if line.startswith("@watch "):
                    return line
            raise RuntimeError((name,p.wait()))
        for index,(case,src) in enumerate(series):
            # 各変更は初版から。失敗の後だけは間に成功を挟まない。
            if index > 1 and case not in ("same","fix"):
                assert request(series[0][1]).startswith("@watch 0 ")
            msg = request(src)
            assert int(msg.split()[1]) == int(case=="error"), (name,case,msg)
            rss = int(msg.split()[-1])*1024
            record(name,case,rep,msg,rss,"off" if sys.argv[1]=="off" else "watch")
        print("quit",file=p.stdin,flush=True)
        assert p.wait() == 0


def baseline(name, series, paths, rep):
    for case,src in series:
        for p,s in zip(paths,src):
            p.write_text(s)
        with (work/"log").open("w") as log:
            p = subprocess.Popen([".work/bench/base",*paths],stdout=log,stderr=log)
            _,status,ru = os.wait4(p.pid,0)
            p.returncode = os.waitstatus_to_exitcode(status)
        msg = (work/"log").read_text()
        assert p.returncode == int(case=="error"), (name,case,msg)
        rss = ru.ru_maxrss if sys.platform=="darwin" else ru.ru_maxrss*1024
        record(name,case,rep,msg,rss,"base")


def run():
    if len(sys.argv)<2 or sys.argv[1] not in ("base","watch","off","pair"):
        raise SystemExit("python3 Tests/incremental_bench.py base|watch|off|pair [NAME ...]")
    mode = sys.argv[1]
    if mode == "base":
        subprocess.run([sys.executable,"Tests/incremental_baseline.py"],check=True,stdout=sys.stderr)
    if mode == "pair" and not Path(".work/bench/base").is_file():
        raise SystemExit("先に base で比較用の実行ファイルを作ってください")
    for name, series in workloads():
        if sys.argv[2:] and name not in sys.argv[2:]:
            continue
        paths = [work/f"p{i}.yuta" for i in range(len(series[0][1]))]
        for rep in range(5):
            if mode == "pair":
                # 初回を交互に、仕様の例では実装の差し替えも続けて測る。
                pair = [row for row in series if row[0]=="first" or
                        (name.startswith("spec") and row[0]=="front")]
                for run_one in ((watch,baseline) if rep%2 else (baseline,watch)):
                    run_one(name,pair,paths,rep)
            elif mode == "base":
                baseline(name,series,paths,rep)
            else:
                watch(name,series,paths,rep)


if __name__ == "__main__":
    run()
