#!/bin/sh
# From the repo root after lake build yuta. Supply just the relation.
# Recheck the generated migration and its proofs in a fresh process.
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in Spec Plain Stack Move; do
  git show "exp/editor-html:Examples/Editor/$name.yuta" > "$d/$name.yuta"
done
sed '/^  fn moveState/,$d' "$d/Move.yuta" > "$d/Draft.yuta"
printf '  fn moveState(s) { ?move }\n}\n' >> "$d/Draft.yuta"
y=.lake/build/bin/yuta
exchange() {
  "$y" exchange "$d/Spec.yuta" "$d/Plain.yuta" -- "$d/Spec.yuta" "$d/Stack.yuta" -- "$@"
}
exchange "$d/Draft.yuta" > "$d/result"
grep -qx exchangeable "$d/result"
sed '/^exchangeable/,$d' "$d/result" > "$d/Generated.yuta"
sed -n '/^Library Live /,$p' "$d/Move.yuta" > "$d/Live.yuta"
session='Doc(At(Nil, Nil), Save(At(Nil, Nil), End), End)'
actual=$(exchange "$d/Generated.yuta" "$d/Live.yuta" -- swap "$session")
test "$actual" = "$session"
cat "$d/Generated.yuta"
echo "$actual"
