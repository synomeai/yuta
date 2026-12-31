#!/bin/bash
# Run from the checkout. All kernel edits and build products are temporary.
set -eu
cd "$(dirname "$0")/../.."
out=$(mktemp -d /tmp/issued-verify.XXXXXX)
trap 'rm -rf "$out"' EXIT
modules=(IssuedOnly IssuedFork IssuedParallel IssuedTests)
case ${1:-stock} in
stock) modules+=(SeqIssue SeqIssueTests FrameIssue) ;;
uses)
for f in Walk CodeTransport Tables Consumption; do
  file="Yuta/Kernel/OneContext/$f.lean"
  mkdir -p "$out/$(dirname "$file")"
  cp "$file" "$out/$file"
done
mkdir -p "$out/Yuta/Surface"
cp Yuta/Surface/Direct.lean "$out/Yuta/Surface/"
(cd "$out" && patch -F 0 -p0) < research/ExecutionCommon/IssuedUses.patch
;;
*) echo 'usage: bash check-issued-only.sh [stock|uses]' >&2; exit 2 ;;
esac
export LEAN_PATH="$out"
python3 - <<'PY'
import os,subprocess,shutil
from pathlib import Path
out=Path(os.environ['LEAN_PATH'])
seen={}
def visit(f):
 if f in seen:return seen[f]
 src=Path(f+'.lean')
 deps=[visit(l.split()[1].replace('.','/')) for l in ((out/src) if (out/src).exists() else src).read_text().splitlines() if l.startswith('import Yuta.')]
 target=out/(f+'.olean')
 target.parent.mkdir(parents=True,exist_ok=True)
 cached=Path('.lake/build/lib/lean/'+f+'.olean')
 seen[f]=any(deps) or not cached.exists() or src.stat().st_mtime>cached.stat().st_mtime
 if (out/src).exists():
  seen[f]=True
  subprocess.run(['lean','-DwarningAsError=true','-o',target,'-c',out/(src.stem+'.c'),src],cwd=out,check=True)
 elif seen[f]:
  print('building',f,flush=True)
  subprocess.run(['lean','-o',target,src],check=True)
 else:shutil.copyfile(cached,target)
 return seen[f]
visit("Yuta/Surface/Direct")

PY
cd research
lean -o "$out/Ownership.olean" Ownership.lean
cd ExecutionCommon
for f in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$out/$f.olean" -c "$out/$f.c" "$f.lean"
done
# The module initializer remains because Count and Via live in Sparse.lean.
if [[ -f "$out/Walk.c" ]] && grep -E '(^|[^[:alnum:]_])l_Yuta_Admission_(Sparse|Good_use|Actions_)' "$out"/*.c; then exit 1; fi
grep ' = lean_task_spawn' "$out"/IssuedFork.c
echo PASS
