#!/usr/bin/env bash
# Run after lake build deliver, in the repository root.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
tool=.lake/build/bin/deliver
v=Examples/VerifiedBuffer
l=Examples/Link
foundation=("$v/Spec.yuta" "$v/Model.yuta" "$v/Replace.yuta" "$v/StateSpec.yuta" "$l/Entry.yuta")
policy=(runEdit WriteLeft:edit LeftState:runEdit --base "${foundation[@]}")
base="$tmp/base.json"
common="$tmp/common.json"
"$tool" pack base "${foundation[@]}" --deps >"$base"
"$tool" pack common "$v/Specialize.yuta" --deps "$base" >"$common"
for name in WriteLeft WriteSplit; do
  dir="$tmp/$name"
  mkdir "$dir"
  edit="$dir/edit.json"
  proof="$dir/correct.json"
  run="$dir/run.json"
  final="$dir/final.json"
  "$tool" pack edit "Examples/Environment/$name.yuta" --deps "$base" >"$edit"
  "$tool" pack correct "$v/Proof.yuta" --deps "$base" "$edit" >"$proof"
  "$tool" pack run "$v/Run.yuta" --deps "$base" "$edit" >"$run"
  "$tool" pack final "$l/Finish.yuta" --deps "$base" "$common" "$edit" "$proof" "$run" >"$final"
  selected=("$base" "$common" "$edit" "$proof" "$run" "$final")
  "$tool" issue "${policy[@]}" --parts "${selected[@]}" >"$dir/image.json"
  "$tool" check "$dir/image.json" "${policy[@]}" --parts "${selected[@]}"
done
reject() {
  local message="$1"
  shift
  if "$tool" "$@" >"$tmp/out" 2>"$tmp/error"; then
    echo "unexpected acceptance: $message" >&2
    exit 1
  fi
  grep -F "$message" "$tmp/error"
}
reject "correct: dependency snapshot" check "$dir/image.json" "${policy[@]}" --parts \
  "$base" "$common" "$edit" "$tmp/WriteLeft/correct.json" "$run" "$final"
reject "image mismatch" check "$tmp/WriteLeft/image.json" "${policy[@]}" --parts "${selected[@]}"
