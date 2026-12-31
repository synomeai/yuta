#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build research.MemoryReuse.Audit
lake env bash -ec '
  for f in research/MemoryReuse/*.lean; do
    lean -DwarningAsError=true "$f"
  done
'
