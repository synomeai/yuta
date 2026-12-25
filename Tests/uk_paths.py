"""The checking, proof and execution paths, and the kernel itself, must not import the old kernel."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PATHS = {
    "YutaLang": "Laws Replay Execute Exchange Induction Compare Goals Draft LocalProof Model Obligations Thread".split(),
    "YutaGen": "Prove Realize Backward Discover RealizeMain".split(),
}
OLD = re.compile(r"Yuta(Core|Check|Link)(\.|$)")


def imports(module):
    path = ROOT / (module.replace(".", "/") + ".lean")
    return re.findall(r"^import (\S+)", path.read_text(), re.M) if path.exists() else []


def chain(root):
    parent, queue = {root: None}, [root]
    for m in queue:
        if OLD.match(m):
            out = []
            while m:
                out.append(m)
                m = parent[m]
            return " <- ".join(out)
        for x in imports(m):
            if x not in parent:
                parent[x] = m
                queue.append(x)


assert chain("YutaLang.Lower")  # the search itself finds a known dependency
for package, names in PATHS.items():
    for name in names:
        assert imports(f"{package}.{name}"), name
        assert not (found := chain(f"{package}.{name}")), found
# The kernel with its tests, M1 and the single language.
for folder in ["research/UK2", "research/UK25", "research/UK3", "research/UK35", "research/UK4",
               "research/UK0", "research/UKModel", "research/M1", "Surface"]:
    files = sorted((ROOT / folder).glob("*.lean"))
    assert files, folder
    for file in files:
        assert not (found := chain(f"{folder.replace('/', '.')}.{file.stem}")), found
assert not (found := chain("Tests.UKBoundary")), found
print("no old kernel module on the checking, proof and execution paths")
