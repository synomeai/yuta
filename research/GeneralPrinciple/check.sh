#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build research.UKModel.Unification
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Tests"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
lean -DwarningAsError=true -o "$tmp/Tests/UKHandoff.olean" Tests/UKHandoff.lean
lean -DwarningAsError=true -R research/GeneralPrinciple -o "$tmp/General.olean" research/GeneralPrinciple/General.lean
lean -DwarningAsError=true research/GeneralPrinciple/Handoff.lean
