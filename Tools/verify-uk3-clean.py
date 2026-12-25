"""Rebuild the UK3 review in a fresh directory using local source inputs only."""
import argparse
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r'^(?:(?:public|private|meta) )*import\s+([\w.]+)', re.MULTILINE)
INCLUDE = re.compile(r'include_str\s+"([^"]+)"')


def inputs(include_uk35=False, include_uk4=False):
    # The Lake targets cover the modules, while the script also runs a file
    # as an executable and passes it a separate .yuta fixture.
    todo = [Path(p) for p in (
        "lakefile.toml", "lean-toolchain", "lake-manifest.json",
        "Tools/verify-uk2.sh", "Tools/verify-uk3.sh", "Examples/UK2/Trail.yuta",
    )]
    packages = ["UK0", "UK2", "UK25", "UK3"]
    if include_uk4:
        packages.append("UK4")
        todo.append(Path("Tools/verify-uk4.sh"))
    if include_uk35 or include_uk4:
        packages.append("UK35")
        todo.extend(Path(p) for p in ("Tools/verify-uk35.sh", "Tests/B60.lean",
            "Examples/B60/Spec.yuta", "Examples/B60/Proof.yuta",
            "Examples/B60/Impl.yuta", "Examples/B61/Impl.yuta"))
    for package in packages:
        todo.extend(p.relative_to(ROOT) for p in (ROOT / "research" / package).glob("*.lean"))
    seen = set()
    while todo:
        rel = todo.pop()
        if rel in seen:
            continue
        src = ROOT / rel
        if src.resolve() != src or not src.is_file():
            raise ValueError(f"Invalid review input {rel}")
        seen.add(rel)
        if rel.suffix != ".lean":
            continue
        source = src.read_text(encoding="utf-8")
        for name in IMPORT.findall(source):
            if name.split(".")[0] not in {"Init", "Std", "Lean", "Lake"}:
                todo.append(Path(*name.split(".")).with_suffix(".lean"))
        for name in INCLUDE.findall(source):
            todo.append((src.parent / name).resolve().relative_to(ROOT))
    return sorted(seen)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--uk35", action="store_true", help="include the UK3.5 integration review")
    parser.add_argument("--uk4", action="store_true", help="include UK3.5 and UK4")
    args = parser.parse_args()
    paths = inputs(args.uk35, args.uk4)
    target = "uk4" if args.uk4 else ("uk35" if args.uk35 else "uk3")
    with tempfile.TemporaryDirectory(prefix="uk3-review-") as work:
        dest = Path(work)
        for rel in paths:
            out = dest / rel
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, out)
        print(f"{target.upper()} clean build from {len(paths)} inputs", flush=True)
        subprocess.run(["bash", f"Tools/verify-{target}.sh"], cwd=dest, check=True)


if __name__ == "__main__":
    main()
