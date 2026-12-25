"""Check the foundations notebooks from a yuta-next checkout. Python 3.10+."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]
LEAN = BASE / "lean"
PY = BASE / "experiments"
UNITS = {f.stem: f for f in LEAN.glob("*.lean")}
IMPORTS = {name: re.findall(r"^import +([\w.]+)", f.read_text(), re.M)
           for name, f in UNITS.items()}

def inventory():
    index = (BASE / "README.md").read_text()
    for folder, suffix in [(LEAN, ".lean"), (PY, ".py"), (BASE/"notes", ".md")]:
        for f in folder.glob("*" + suffix):
            if f"({f.relative_to(BASE)})" not in index:
                raise SystemExit(f"Unindexed file: {f}")
    hub = ROOT / "research/notes/csz"
    pages = sorted(hub.rglob("*.md"))
    for page in pages:
        if page == hub / "README.md":
            continue
        parent = page.parent.parent if page.name == "README.md" else page.parent
        if f"({page.relative_to(parent)})" not in (parent / "README.md").read_text():
            raise SystemExit(f"Unindexed research page: {page}")
    for page in [BASE/"README.md", BASE/"plan.md", ROOT/"docs/plan.md",
                 ROOT/"docs/b22-extension.md", ROOT/"README.md", *pages]:
        for link in re.findall(r"\]\(([^)]+)\)", page.read_text()):
            if "://" in link or link.startswith("#"):
                continue
            if not (page.parent/link.split("#")[0]).exists():
                raise SystemExit(f"Missing link: {page.name} -> {link}")
    print(f"Index and local links OK ({len(pages)} research pages)", flush=True)

def run(*cmd, env=None):
    print("+", *cmd, flush=True)
    subprocess.run(cmd, cwd=ROOT, env=env, check=True)

def verify(target):
    seen, ordered, external = set(), [], set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for dep in IMPORTS[name]:
            if dep in UNITS:
                visit(dep)
            elif dep.startswith("Yuta"):
                raise SystemExit(f"Missing research module: {dep}")
            else:
                external.add(dep)
        ordered.append(name)
    for name in ([target] if target else sorted(UNITS)):
        visit(name)
    run("lake","build",*sorted(external))
    with TemporaryDirectory(prefix="yuta-foundations-") as build:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([build,str(ROOT/".lake/build/lib/lean")]))
        for name in ordered:
            run("lean","-DwarningAsError=true",f"--root={LEAN}",
                "-o",Path(build)/(name+".olean"),UNITS[name],env=env)
    print(f"Validated {len(ordered)} Lean modules")

def experiments():
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    files = sorted(PY.glob("*.py"))
    for path in files:
        run(sys.executable,"-B",path)
    print(f"Ran {len(files)} experiments")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="all", choices=["all","index","lean","python"])
    parser.add_argument("--module",choices=sorted(UNITS))
    args=parser.parse_args()
    if args.module and args.mode!="lean":
        parser.error("--module requires lean")
    if args.mode in ("index","all"):
        inventory()
    if args.mode in ("lean","all"):
        verify(args.module)
    if args.mode in ("python","all"):
        experiments()
