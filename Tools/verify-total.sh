#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build M1TotalReview
for name in Direct Normalize Conversion Decision Unpack Schema Real Infer Enumeration TotalTests \
    Declarations Scopes Admission Realize AdmissionTests \
    Foundation Header FamilyAudit Audit AuditTests LayerTests Unified UnifiedTests Preservation PreservationTests NormalContract DirectTests Batch BatchTests \
    Residual RequirementComposition ClientContract FiniteContract PolicyBoundary Dependencies Separation PhaseBTests \
    Reconstruction OutputReview Repetition BudgetAlgebra ProbeTerms PrimeTests; do
  result=$(lake env lean -DwarningAsError=true "research/M1/$name.lean") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  if [[ "$result" == *sorryAx* ]]; then exit 1; fi
done
python3 Tests/m1_audit_paths.py
lake build yuta:exe
python3 Tests/m1_context_probes.py
