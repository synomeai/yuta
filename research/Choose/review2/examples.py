"""Check every example in context, including the draft and migration."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "review"))
from limit import run

root = Path("Examples")
seen = set()


def group(name):
    return sorted((root / name).glob("*.yuta"))


def check(*files, draft=False):
    code, out = run(".lake/build/bin/yuta", *files, timeout=120)
    seen.update(f for f in files if isinstance(f, Path))
    if draft:
        ok = code == 1 and "?rest" in out and "unfinished" in out
    elif files[0] == "exchange":
        ok = code == 0 and out.startswith("exchangeable")
    else:
        ok = code == 0 and out.startswith("checked") and "was not checked because" not in out
    print(files[0], out.splitlines()[:1], flush=True)
    assert ok, (files, code, out)


for f in group("") + group("Data"):
    check(f)
for name in "Bounded Box Codegen Format Frame Lexer Loans Machine Notes Policy Queue Sort".split():
    check(*(f for f in group(name) if f.stem not in ("Draft", "Move")))
check(root/"Format/Spec.yuta", root/"Format/Draft.yuta", draft=True)
q = root / "Queue"
check("exchange", q/"Spec.yuta", q/"Chain.yuta", "--", q/"Spec.yuta", q/"Tagged.yuta",
      "--", q/"Move.yuta")
check(*group("Word"), *group("Outside"), *group("Copy"), *group("Count"), *group("Tool"))
for grammar in ["Brackets", "Yuta"]:
    check(*(f for f in group("Parser") if
            (f.stem != "Brackets" if grammar == "Yuta" else not f.stem.startswith("Yuta"))))
assert seen == set(root.rglob("*.yuta")), set(root.rglob("*.yuta")) - seen
print(len(seen), "files")
