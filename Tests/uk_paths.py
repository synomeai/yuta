"""No Lean file may import the removed kernel or the removed front end
(docs/uk-migration.md, docs/removed-commands.md)."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OLD = re.compile(r"^(?:public )?import (Yuta(?:Core|Check|Link|Lang|Gen)(?:\.\S*)?)\s*$", re.M)

assert OLD.search("import YutaCore.Typing\n")  # the pattern itself finds one
files = [p for p in ROOT.rglob("*.lean") if not {".lake", ".git"} & set(p.relative_to(ROOT).parts)]
assert len(files) > 500, len(files)
found = {str(p.relative_to(ROOT)): m for p in files if (m := OLD.findall(p.read_text()))}
assert not found, found
for name in ["YutaCore", "YutaCheck", "YutaLink", "YutaLang", "YutaGen"]:
    assert not (ROOT / name).exists(), name
print(f"{len(files)} Lean files, none imports the old kernel or front end")
