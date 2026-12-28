#!/bin/sh
# The functions are private. Check the lemmas in the same Lean file.
set -eu
d=research/scripts/language-choice/review
mkdir -p .work/review
export LEAN_NUM_THREADS=2 TMPDIR="$PWD/.work/review"
cat Yuta/Surface/Choose.lean "$d/Proofs.lean.txt" > "$TMPDIR/All.lean"
python3 /private/tmp/claude-501/s/328529050281/scratchpad/runs/turn.py python3 "$d/limit.py" lake env lean -M3072 "$TMPDIR/All.lean"
