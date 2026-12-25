#!/usr/bin/env python3
"""Local completion client for the B4.2 yuta executable, Python 3.10+."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

IDENT = r"[A-Za-z_][A-Za-z_0-9]*"
HOLE = re.compile(r"\?" + IDENT)
ARM = re.compile(r"=>\s*([^;{}]+);")


class Pending(Exception):
    pass


def invoke(argv):
    try:
        p = subprocess.run(argv, text=True, capture_output=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Pending(str(e)) from e
    return p.returncode, p.stdout, p.stderr


def prepare(src):
    """Expose even complete arms to goals, pinning them to their original RHS."""
    names = HOLE.findall(src)
    if not names or len(set(names)) != len(names):
        raise ValueError("expected distinct named holes")
    fixed = {}
    pieces = []
    start = 0
    for i, arm in enumerate(ARM.finditer(src)):
        if "?" in arm[1]:
            continue
        name = f"?b43fixed{i}"
        while name in names or name in fixed:
            name += "x"
        fixed[name] = arm[1].strip()
        pieces.extend((src[start:arm.start(1)], name))
        start = arm.end(1)
    return "".join(pieces) + src[start:], fixed, names


def choose(report, original, fixed, names, flags):
    """Pick a whole row per independent arm. Don't take a product of columns."""
    laws = report["pendingProofs"]
    steps = {law: [] for law in laws}
    if report["status"] != "pending" or len(steps) != len(laws):
        raise ValueError("invalid goals report")
    selected, bindings, choices = {}, {}, []
    for group in report["groups"]:
        slots = {h["hole"] for h in group["holes"]}
        if not slots or slots.intersection(selected):
            raise ValueError("missing or overlapping group")
        if not group["rows"]:
            raise Pending("no checked row available")
        row = group["rows"][0]
        terms = row["terms"]
        binding = row["binding"]
        if set(terms) != slots or binding not in ("whole", "fields"):
            raise ValueError("malformed row")
        selected.update(terms)
        bindings.update(dict.fromkeys(slots, binding))
        steps[group["law"]].append(f"    {binding} {group['input']};")
        choices.append(dict(law=group["law"], input=group["input"], binding=binding,
                            supportedRows=len(group["rows"])))
    if set(selected) != set(names).union(fixed) or not all(steps.values()):
        raise ValueError("incomplete evidence coverage")
    def compact(t):
        return "".join(t.split())
    for k, v in fixed.items():
        if compact(selected[k]) != compact(v):
            raise ValueError("changed complete branch")
    for kind,k,v in flags:
        actual = bindings[k] if kind == "--binding" else selected[k]
        if compact(actual) != compact(v):
            raise ValueError("assignment not honored")
    impl = HOLE.sub(lambda m: selected[m[0]], original)
    proof = [f"Proof Local : Spec.{report['spec']} for Impl.{report['impl']} {{"]
    for law in laws:
        proof.extend([f"  fn {law} {{", *steps[law], "  }"])
    proof.append("}")
    return impl, "\n".join(proof)+"\n", dict(terms={k:selected[k] for k in names}, choices=choices)


def complete(spec, draft, out, flags, binary, run=invoke, preview=False):
    spec, draft, out = map(Path, (spec, draft, out))
    if os.path.lexists(out):
        raise ValueError("output already exists")
    original = draft.read_bytes().decode()
    query, fixed, names = prepare(original)
    seen = set()
    for kind,k,v in flags:
        if k not in names or (kind,k) in seen:
            raise ValueError("unknown or duplicate assignment: "+k)
        seen.add((kind,k))
    # Use one snapshot for discovery and verification. Never edit the inputs.
    with tempfile.TemporaryDirectory() as wd:
        root = Path(wd)
        basis = root/"Spec.yuta"
        basis.write_bytes(spec.read_bytes())
        tmp = root/"Draft.yuta"
        tmp.write_text(query)
        args = [binary,"goals",basis,tmp]
        for k,v in fixed.items():
            args.extend(["--set",k,v])
        for flag in flags:
            args.extend(flag)
        if preview:
            from b43_preview import report
            constraints = list(flags)+[("--set",k,v) for k,v in fixed.items()]
            goals = report(basis.read_text(),query,constraints)
        else:
            rc,stdout,stderr = run(args)
            if rc != 3:
                raise Pending(stderr.strip() or f"goals exited {rc}")
            goals = json.loads(stdout)
        impl,proof,details = choose(goals,original,fixed,names,flags)
        a,b = root/"Impl.yuta",root/"Proof.yuta"
        a.write_bytes(impl.encode())
        b.write_text(proof)
        if not preview:
            rc,_,error = run([binary,"verify",basis,a,b])
            if rc != 0:
                raise Pending(error.strip() or f"verify exited {rc}")
        if spec.read_bytes()!=basis.read_bytes() or draft.read_bytes()!=original.encode():
            raise Pending("inputs changed during completion")
        out.mkdir()
        try:
            for file in (a,b):
                with (out/file.name).open("xb") as dest:
                    dest.write(file.read_bytes())
        except BaseException:
            shutil.rmtree(out)
            raise
    return dict(status="unverified-preview" if preview else "proposed", **details)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec")
    p.add_argument("draft")
    p.add_argument("out")
    p.add_argument("--yuta", default=os.environ.get("YUTA","yuta-old"))
    p.add_argument("--preview",action="store_true",help="unverified, unguarded equations only")
    for key in ("set","binding"):
        p.add_argument("--"+key, nargs=2, action="append", default=[])
    a=p.parse_args()
    flags=[("--"+key,k,v) for key in ("set","binding") for k,v in getattr(a,key)]
    try:
        result=complete(a.spec,a.draft,a.out,flags,a.yuta,preview=a.preview)
    except (Pending, OSError, KeyError, TypeError, ValueError) as e:
        print(json.dumps(dict(status="unknown" if isinstance(e,Pending) else "error",
                              detail=str(e))), file=sys.stderr)
        return 3 if isinstance(e,Pending) else 1
    print(json.dumps(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
