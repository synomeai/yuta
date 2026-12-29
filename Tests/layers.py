"""What may import what: the kernel uses only itself, `Yuta` only itself with the kernel, `Tests` uses `Yuta`, and
`research` may use both. Every link between the documents must exist."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MAY = {"Yuta/Kernel": {"Yuta/Kernel"}, "Yuta": {"Yuta", "Yuta/Kernel"}, "Tests": {"Yuta", "Yuta/Kernel", "Tests"},
       "research": {"Yuta", "Yuta/Kernel", "Tests", "research"}}
IMPORT = re.compile(r"^(?:public )?import +([\w.]+)", re.M)
LINK = re.compile(r"\]\(([^)\s]+)\)")

assert IMPORT.findall("import Yuta.A\npublic import Tests.B\n") == ["Yuta.A", "Tests.B"]
count = 0
# The files of the kernel are read twice, once as a part of `Yuta`.
for top, allowed in MAY.items():
    for f in (ROOT / top).rglob("*.lean"):
        count += 1
        for m in IMPORT.findall(f.read_text()):
            head = "Yuta/Kernel" if m.startswith("Yuta.Kernel.") else m.split(".")[0]
            if head in MAY:
                assert head in allowed, f"{f.relative_to(ROOT)} imports {m}"
                assert (ROOT / (m.replace(".", "/") + ".lean")).exists(), f"{f.relative_to(ROOT)}: no module {m}"
assert count > 300, count

listed = set(re.findall(r'"research\.(\w+)"', (ROOT / "lakefile.toml").read_text().split('name = "Research"')[1].split("]")[0]))
there = {f.stem for f in (ROOT / "research").glob("*.lean")}
assert listed == there, f"the Research library in lakefile.toml: {sorted(listed ^ there)}"

pages = [ROOT / "README.md", ROOT / "README.ja.md", *(p for d in ("docs", "research", "Yuta", "Examples") for p in (ROOT / d).rglob("*.md"))]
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
