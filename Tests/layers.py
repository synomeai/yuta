"""Check project imports, the flat library layout and local document links."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:public )?import +([\w.]+)", re.M)
LINK = re.compile(r"\]\(([^)\s]+)\)")

library = ROOT / "Yuta"
sources = list(library.glob("*.lean")) + list((ROOT / "Tests").rglob("*.lean"))
assert len(sources) > 200
assert not list((ROOT / "labs").rglob("*.lean")), "Lean sources belong in Yuta or Tests"
for f in library.rglob("*.lean"):
    assert f.parent == library, f"nested module: {f.relative_to(ROOT)}"
for f in sources:
    testing = f.is_relative_to(ROOT / "Tests")
    for m in IMPORT.findall(f.read_text()):
        head, _, name = m.partition(".")
        if head in {"Init", "Std", "Lean", "Lake"}:
            continue
        assert head == "Yuta" or (testing and head == "Tests"), f"{f.name}: unexpected import {m}"
        assert (ROOT / (m.replace(".", "/") + ".lean")).is_file(), f"{f.name}: no module {m}"
        if m.startswith("Yuta.Lab_"):
            assert testing or f.stem.startswith("Lab_"), f"experimental dependency in {f.name}: {m}"

pages = [ROOT / "README.md", *(ROOT / "Yuta/Kernel6").glob("*.md")]
broken = []
for page in pages:
    text = re.sub(r"```.*?```|~~~.*?~~~|`[^`\n]*`", "", page.read_text(), flags=re.S)
    for link in LINK.findall(text):
        path = link.split("#")[0]
        # `f[X](x)` in prose is not a link to a file.
        if "://" in link or not ("/" in path or re.search(r"\.\w+$", path)):
            continue
        if not (page.parent / path).exists():
            broken.append(f"{page.relative_to(ROOT)} -> {link}")
assert not broken, "\n".join(broken)
print(f"{len(sources)} Lean files in Yuta and Tests, links of {len(pages)} pages exist")
