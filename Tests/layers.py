"""What may import what: `Yuta` uses only itself, `Tests` uses `Yuta`, and
`research` may use both. Every link between the documents must exist."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MAY = {"Yuta": {"Yuta"}, "Tests": {"Yuta", "Tests"}, "research": {"Yuta", "Tests", "research"}}
IMPORT = re.compile(r"^(?:public )?import +([\w.]+)", re.M)
LINK = re.compile(r"\]\(([^)\s]+)\)")

assert IMPORT.findall("import Yuta.A\npublic import Tests.B\n") == ["Yuta.A", "Tests.B"]
kernel = ROOT / "Yuta/Kernel"
for source in kernel.rglob("*.lean"):
    assert source.parent == kernel, f"nested kernel module: {source.relative_to(ROOT)}"

count = 0
for top, allowed in MAY.items():
    for f in (ROOT / top).rglob("*.lean"):
        count += 1
        for m in IMPORT.findall(f.read_text()):
            head = m.split(".")[0]
            if head in MAY:
                assert head in allowed, f"{f.relative_to(ROOT)} imports {m}"
                assert (ROOT / (m.replace(".", "/") + ".lean")).exists(), f"{f.relative_to(ROOT)}: no module {m}"
assert count > 200, count

pages = [ROOT / "README.md", *(p for d in ("docs", "research", "Yuta", "Examples") for p in (ROOT / d).rglob("*.md"))]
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
print(f"{count} Lean files in their layers, links of {len(pages)} pages exist")
