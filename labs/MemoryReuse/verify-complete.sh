#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build Tests.MemoryReuse_Audit
lake env bash -ec '
  for f in Yuta/Ownership_MemoryReuse_*.lean Tests/MemoryReuse_*.lean; do
    lean -DwarningAsError=true "$f"
  done
'
