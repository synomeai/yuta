"""Build a temporary instrumented reader or run the native order survey.
Run under limit.py after lake build yuta. No project object is overwritten.
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[3]


def run(*args, **kw):
    return subprocess.run(args, cwd=root, check=True, **kw)


def survey(tmp, rsp):
    c = tmp / "Orders.c"
    exe = tmp / "orders"
    run("lake", "env", "lean", "-c", c, "research/LanguageEquationOrders.lean")
    link = tmp / "orders.rsp"
    assert "/Surface/Main.c.o" in rsp[0]
    link.write_text("".join(rsp[1:]))
    run("lake", "env", "leanc", "-O3", "-o", exe, c, "@" + str(link))
    total = 0
    for seed in range(777, 797):
        for mode in ("branch", "plain"):
            print(seed, mode, flush=True)
            p = subprocess.run([exe, "10", str(seed), mode], cwd=root, text=True, stdout=subprocess.PIPE)
            print(p.stdout, end="", flush=True)
            p.check_returncode()
            total += sum(int(line.split("total=")[1].split()[0])
                         for line in p.stdout.splitlines() if line.startswith("n="))
    assert total == 40 * (26 + 78 + 312 + 120), total
    print("total", total)


def measure(tmp, rsp):
    sys.path.insert(0, str(root / "research/scripts/meaning-reread"))
    sys.dont_write_bytecode = True
    from HintBench import groups

    path = Path("Yuta/Surface/Reread.lean")
    s = (root / path).read_text()

    # Count an expression as a tree, including the head of an application.
    def inject(before, added):
        nonlocal s
        assert s.count(before) == 1, before
        s = s.replace(before, added + before)

    inject("  match Ground.solve equations with", """  let sizes := equations.flatMap fun (a,b) => [nodes a,nodes b]
  dbg_trace s!"MEASURE inputs {equations.length} {sizes.max?.getD 0} {sizes.sum}"
""")
    inject("  let r := close ts", '  dbg_trace s!"MEASURE pool {ts.length}"\n')
    success = "  | .ok fs => .ok ((),{s with equations, facts := fs})"
    assert s.count(success) == 1
    s = s.replace(success, """  | .ok fs =>
    let sizes := fs.flatMap fun (a,b) => [nodes a,nodes b]
    dbg_trace s!"MEASURE table {fs.length} {sizes.max?.getD 0} {sizes.sum}"
    .ok ((),{s with equations, facts := fs})""")
    inject("  if facts.isEmpty then .ok t else", '  dbg_trace s!"MEASURE query {nodes t}"\n')
    inject("  let u := canon fs t", '  dbg_trace s!"MEASURE round {seen.length} {nodes t}"\n')
    inject("  if _h : support fs t ∉ seen", '  dbg_trace s!"MEASURE growth {seen.length} {if support fs t ∈ seen then 1 else 0}"\n')
    target = tmp / path
    target.parent.mkdir(parents=True)
    target.write_text(s)
    c = tmp / "Reread.c"
    obj = tmp / "Reread.o"
    link = tmp / "measure.rsp"
    exe = tmp / "measure"
    run("lake", "env", "lean", "-R", tmp, "-c", c, target, "--setup",
        root / ".lake/build/ir/Yuta/Surface/Reread.setup.json")
    run("lake", "env", "leanc", "-O3", "-c", "-o", obj, c)
    items = [line for line in rsp if "/Surface/Reread.c.o" not in line]
    assert len(rsp) == len(items) + 1
    link.write_text("".join(items))
    run("lake", "env", "leanc", "-o", exe, obj, "@" + str(link))
    counts, maxima, where = {}, {}, {}
    for group in groups:
        paths = [name if name.startswith("--") else root / "Examples" / (name + ".yuta")
                 for name in group]
        p = subprocess.run([exe, *paths], cwd=root, capture_output=True, text=True)
        assert p.returncode == int("Format/Draft" in group), (group, p.stdout, p.stderr[-500:])
        for line in p.stderr.splitlines():
            if not line.startswith("MEASURE "):
                continue
            _, kind, *data = line.split()
            counts[kind] = counts.get(kind, 0) + 1
            for i, value in enumerate(map(int, data)):
                key = (kind, i)
                if value > maxima.get(key, -1):
                    maxima[key], where[key] = value, " ".join(group)
    assert counts["inputs"] == counts["table"]
    print(counts)
    for k in sorted(maxima):
        print(*k, maxima[k], where[k])


if __name__ == "__main__":
    os.environ["LEAN_NUM_THREADS"] = "2"
    with tempfile.TemporaryDirectory() as d:
        {"survey": survey, "measure": measure}[sys.argv[1]](
            Path(d), (root / ".lake/build/bin/yuta.rsp").read_text().splitlines(True))
