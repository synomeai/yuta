#!/bin/sh
if ! command -v node >/dev/null 2>&1; then
  echo 'This program needs Node.js 22 or later (node on PATH).' >&2
  exit 3
fi
# Read the module from this file and keep the caller's input on descriptor 3.
exec node --input-type=module - "$0" "$@" 3<&0 <<'YUTA_MODULE'
