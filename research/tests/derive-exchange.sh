#!/bin/sh
# Run from the repository root. Use only the editor Spec and implementations.
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in Spec Plain Stack Update App; do
  git show "exp/editor-html:Examples/Editor/$name.yuta" > "$d/$name.yuta"
done
y=.lake/build/bin/yuta
lake env lean --run research/DeriveExchange.lean "$d/Spec.yuta" "$d/Plain.yuta" "$d/Stack.yuta" > "$d/Auto.yuta"
session='Doc(At(Nil, Nil), Save(At(Nil, Nil), End), End)'
for old in Plain Stack Update; do
  for new in Plain Stack Update; do
    [ "$old" != "$new" ] || continue
    result=$("$y" exchange "$d/Spec.yuta" "$d/$old.yuta" -- "$d/Spec.yuta" "$d/$new.yuta" -- "$d/Auto.yuta" -- swap "$session")
    test "$result" = "$session"
  done
done
"$y" exchange "$d/Spec.yuta" "$d/Plain.yuta" -- "$d/Spec.yuta" "$d/Stack.yuta" -- "$d/Auto.yuta" "$d/App.yuta"
