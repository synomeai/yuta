#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
dir=labs/AutoRegion
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# The standalone checks below also inspect the C emitted by Lean.
set_modules=$(printf '%s\n' Yuta/Ownership_AutoRegion_*.lean Tests/AutoRegion_*.lean | sed 's/\.lean$//;s|/|.|g')
lake build -q yuta $set_modules Yuta.Surface_DerivationMinimum Yuta.Surface_Link Yuta.Kernel_DirectEvaluation Tests.Witnesses Tests.NativeRun Yuta.Kernel_Dependencies Yuta.Surface_Observation Yuta.Surface_Closed Yuta.Surface_Parse Yuta.Surface_Optimize Yuta.Ownership_Routing Yuta.Ownership_AuthorityCore >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean "Tests/AutoRegion_IssuedMemoryTests.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointDepth.olean" Yuta/Ownership_AutoRegion_JointDepth.lean
cp ".lake/build/ir/Yuta/Ownership_CheckedEmission.c" "$tmp/checked.c"
lake env lean -DwarningAsError=true "Tests/AutoRegion_DerivationFoldTests.lean"
grep -q 'WalkWith_descend' "$tmp/checked.c"
grep -q 'CheckedEmission_settle' "$tmp/checked.c"
grep -q 'CheckedEmission_conclude' "$tmp/checked.c"
if grep -E 'DirectFn_compile|Certificate_certify|Yuta_Admission_budgetR|Machine_Code_|Emission_(model|reify|instructions)|(Visit_issue|Direct_issue)(___redArg|\()' "$tmp/checked.c"; then
  echo 'Unexpected separate issuance, budget pass or compilation in CheckedEmission' >&2
  exit 1
fi
cp ".lake/build/ir/Yuta/Ownership_DirectWork.c" "$tmp/driver.c"
cp ".lake/build/ir/Yuta/Ownership_JointClosure.c" "$tmp/closure.c"
lake env lean -DwarningAsError=true "Tests/AutoRegion_JointClosureTests.lean"
lake env lean -DwarningAsError=true -o "$tmp/MinimalSlots.olean" "Yuta/Ownership_AutoRegion_MinimalSlots.lean"
lake env lean -DwarningAsError=true -o "$tmp/CompactCapture.olean" "Yuta/Ownership_AutoRegion_CompactCapture.lean"
lake env lean -DwarningAsError=true -o "$tmp/BindSeq.olean" "Yuta/Ownership_AutoRegion_BindSeq.lean"
lake env lean -DwarningAsError=true -o "$tmp/HeapRelation.olean" "Yuta/Ownership_AutoRegion_HeapRelation.lean"
lake env lean -DwarningAsError=true -o "$tmp/ResourceMap.olean" "Yuta/Ownership_AutoRegion_ResourceMap.lean"
lake env lean -DwarningAsError=true -o "$tmp/OwnedEnvironment.olean" "Yuta/Ownership_AutoRegion_OwnedEnvironment.lean"
lake env lean -DwarningAsError=true -o "$tmp/ReturnConstruction.olean" "Yuta/Ownership_AutoRegion_ReturnConstruction.lean"
lake env lean -DwarningAsError=true -c "$tmp/result-bind.c" "Yuta/Ownership_AutoRegion_ResultBind.lean"
if grep -q 'Permit' "$tmp/result-bind.c"; then
  echo 'Unexpected runtime Permit check in ResultBind' >&2
  exit 1
fi
# Static evidence must erase to the same bind without a heap scan.
sed -n '/^LEAN_EXPORT .*ResultBind_bindStatic___redArg(.*){/,/^}/p' "$tmp/result-bind.c" > "$tmp/static-bind"
grep -q ' = .*ResultBind_bind___redArg(' "$tmp/static-bind"
if grep -E 'tryBind|Grant|lean_apply_|lean_alloc_|lean_array_|if \(' "$tmp/static-bind"; then
  echo 'Unexpected runtime decision in static handoff' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/TailWrite.olean" "Yuta/Ownership_AutoRegion_TailWrite.lean"
lake env lean -DwarningAsError=true -o "$tmp/PremiseFold.olean" "Yuta/Ownership_AutoRegion_PremiseFold.lean"
lake env lean -DwarningAsError=true -o "$tmp/InitialDerivation.olean" "Yuta/Ownership_AutoRegion_InitialDerivation.lean"
lake env lean -DwarningAsError=true -o "$tmp/IssuedRun.olean" "Yuta/Ownership_AutoRegion_IssuedRun.lean"
cp ".lake/build/ir/Yuta/Ownership_IssuedRun.c" "$tmp/issued-run.c"
lake env lean -DwarningAsError=true -c "$tmp/fused.c" "Yuta/Ownership_AutoRegion_FusedProgram.lean"
# The proof model, derivation and reference interpreter must erase.
# Lean may inline derive and call its specialized descent directly.
# Count both forms together, rejecting a second traversal.
test "$(grep -Ec ' = lp_yuta_(AutoRegion_CheckedEmission_derive|Yuta_Admission_WalkWith_descend___at___00AutoRegion_CheckedEmission_derive_spec__[0-9]+)___redArg\(' "$tmp/fused.c")" -eq 1
grep -q ' = lp_yuta_AutoRegion_Joint_Closure_IssuedRun_execute___redArg(' "$tmp/fused.c"
if grep -E 'PremiseFold_|LocalRule_|Machine_Code_|(Direct_issue|WalkWith_project|FusedProgram_(lookup|reference|finalize))(___|\()' "$tmp/fused.c"; then
  echo 'Unexpected reference computation in fused program' >&2
  exit 1
fi
cp ".lake/build/ir/Yuta/Ownership_ClosureEntry.c" "$tmp/entry.c"
lake env lean -DwarningAsError=true "Yuta/Ownership_AutoRegion_ReturnAuthority.lean"
lake env lean -DwarningAsError=true -o "$tmp/ClosureReuse.olean" -c "$tmp/into.c" "Yuta/Ownership_AutoRegion_ClosureReuse.lean"
grep -q 'IssuedRun_pairInto' "$tmp/into.c"
if grep -E 'instMonadAction|IssuedRun_(entryModel|observe)|comparisonSlot|binderIndex|Closure_Fn_apply|Machine_Code_|TailDPS_|Emission_(instructions|model)' "$tmp/into.c"; then
  echo 'Unexpected probe, reference interpreter or proof in direct construction' >&2
  exit 1
fi
cp ".lake/build/ir/Yuta/Ownership_ClosureRoute.c" "$tmp/route.c"
# The ordinary array read still needs its bounds check. No comparison
# of the returned pointer against the input extent selects authority.
grep -q 'IssuedRun_Route_supplyFields' "$tmp/route.c"
grep -q 'IssuedRun_Route_walk' "$tmp/route.c"
if grep -E 'Route_(feedK|passK|substitute)|Relay_(of|table)|Direct_(exits|supply)|Val_feed|Entry_resume|returnedRoot|lean_nat_dec_le\(|lean_nat_max| = .*Machine_Code_|Emission_(model|instructions)' "$tmp/route.c"; then
  echo 'Unexpected return probe or interpreter call in forwarding fold' >&2
  exit 1
fi
cp ".lake/build/ir/Yuta/Ownership_JointInitial.c" "$tmp/initial.c"
lake env lean -DwarningAsError=true -o "$tmp/JointFilling.olean" -c "$tmp/filling.c" "Yuta/Ownership_AutoRegion_JointFilling.lean"
lake env lean -DwarningAsError=true -o "$tmp/ReleaseMinimum.olean" "Yuta/Ownership_AutoRegion_ReleaseMinimum.lean"
lake env lean -DwarningAsError=true -o "$tmp/CertifiedMinimum.olean" "Yuta/Ownership_AutoRegion_CertifiedMinimum.lean"
cp .lake/build/ir/Yuta/Ownership_Observation.c "$tmp/owned.c"
# Proof erasure leaves a single physical run followed by a read of its heap.
sed -n '/^LEAN_EXPORT .*IssuedRun_observeOwned___redArg(.*){/,/^}/p' "$tmp/owned.c" > "$tmp/observe-owned"
test "$(grep -c ' = .*IssuedRun_runClosed___redArg(' "$tmp/observe-owned")" -eq 1
grep -q ' = .*IssuedRun_heapView(' "$tmp/observe-owned"
if grep -E 'Native_execute|Kernel_directAt|Machine_viewAt|Direct_evalProgram' "$tmp/owned.c"; then
  echo 'Unexpected second evaluator in the ownership projection' >&2
  exit 1
fi
# Follow the production CLI through the shared surface pipeline.
python3 Tests/native_projection.py
lake env lean -DwarningAsError=true -o "$tmp/OwnedRun.olean" "Yuta/Ownership_AutoRegion_OwnedRun.lean"
lake env lean -DwarningAsError=true "Tests/AutoRegion_JointInitialTests.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointStart.olean" -c "$tmp/start.c" "Yuta/Ownership_AutoRegion_JointStart.lean"
for unit in initial start; do
  grep -q " = .*IssuedRun_Route_bind" "$tmp/$unit.c"
done
lake env lean -DwarningAsError=true -o "$tmp/JointInitialSequence.olean" "Yuta/Ownership_AutoRegion_JointInitialSequence.lean"
lake env lean -DwarningAsError=true "Tests/AutoRegion_ClosureInductionTests.lean"
if grep -E 'Entry_resume|returnedRoot|afterArgs|FreshArms|Root_after|Machine_parameters|Direct_supply|Direct_exits' "$tmp/entry.c" "$tmp/initial.c" "$tmp/filling.c" "$tmp/start.c"; then
  echo 'Unexpected second traversal in recursive ownership transfer' >&2
  exit 1
fi
sed -n '/IssuedRun_execute___redArg(.*){/,/^}/p' "$tmp/issued-run.c" > "$tmp/issued-body"
grep -q 'Closure_Worker_direct' "$tmp/issued-body"
if grep -E 'CheckedEmission_|Direct_issue|Closure_Program|Closure_Logical_|Machine_evalWith|Machine_Code_|Emission_(reify|instructions)|lean_thunk_get' "$tmp/issued-body"; then
  echo 'Unexpected rechecking or rebuilding a projected Issued' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/Realize.olean" -c "$tmp/realize.c" "Yuta/Ownership_AutoRegion_Realize.lean"
lake env lean -DwarningAsError=true -o "$tmp/Behavior.olean" "Yuta/Ownership_AutoRegion_Behavior.lean"
# Check the two specialized recursive functions, not the generic fallback.
# Each carries only the original arguments and two capture-free continuations.
check_worker() {
  for worker in direct branch; do
    case "$worker" in
      direct) arity=3; step="${2}_stepTerm" ;;
      branch) arity=5; step=Driver_stepArm ;;
    esac
    sed -n "/^LEAN_EXPORT lean_object\* lp_yuta_AutoRegion_Joint_Driver_${worker}___at.*___redArg(lean_object.*){/,/^}/p" "$1" > "$tmp/worker-body"
    test "$(grep -c '^LEAN_EXPORT' "$tmp/worker-body")" -eq 1
    test "$(head -1 "$tmp/worker-body" | grep -o 'lean_object\* v_' | wc -l)" -eq "$arity"
    grep -q "${step}___redArg(" "$tmp/worker-body"
    test "$(grep -c 'lean_alloc_closure' "$tmp/worker-body")" -eq 2
    grep -q 'lean_alloc_closure(.*), 5, 0);' "$tmp/worker-body"
    grep -q 'lean_alloc_closure(.*), 7, 0);' "$tmp/worker-body"
    if grep -E 'lean_alloc_ctor\([01], (3|5), 0\)|lean_apply_|lean_closure_set' "$tmp/worker-body"; then
      echo "Unexpected recursive dispatch or query allocation in $2.$worker" >&2
      exit 1
    fi
  done
  if grep -E 'Driver_(direct|branch)___redArg\(|Driver_(Plan|Query|foldPlan|selectArm|bounded)(_|\()' "$1"; then
    echo "Unspecialized driver in $2" >&2
    exit 1
  fi
}
check_worker "$tmp/closure.c" Worker
# Inspect the whole switch, including the cases after the first closing brace.
awk 'body && /^LEAN_EXPORT/ { exit }
     /^LEAN_EXPORT .*Worker_stepTerm___redArg\(.*\)\{/ { body=1 }
     body' "$tmp/closure.c" > "$tmp/step"
test "$(grep -c '^switch(' "$tmp/step")" -eq 1
test "$(grep -c 'lean_apply_' "$tmp/step")" -eq 1
if grep -E 'lean_alloc_closure|lean_closure_set' "$tmp/step"; then
  echo 'Unexpected runtime closure for a layer rule' >&2
  exit 1
fi
if grep -E 'Joint_(Closure|Total)_(walk|solve|old|test|body|layer)(___redArg|\()|Driver_(Plan|Query|foldPlan|selectArm|bounded)(_|\()' "$tmp/closure.c" "$tmp/driver.c"; then
  echo 'Unexpected plan interpreter in a direct worker' >&2
  exit 1
fi
sed -n '/Realize_fromIssued___redArg(.*){/,/^}/p' "$tmp/realize.c" > "$tmp/from-issued"
grep -q 'lean_apply_[0-9]*(v_build_' "$tmp/from-issued"
if grep -E 'CheckedEmission_derive|WalkWith_descend|Direct_issue|Emission_(model|reify|instructions)|Direct_Output_code' "$tmp/from-issued"; then
  echo 'Stored derivation unexpectedly rechecked or interpreted' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/ProofDependencies.olean" "Yuta/Ownership_AutoRegion_ProofDependencies.lean"
grep -q 'CheckedEmission_derive' "$tmp/closure.c"
# The direct call must survive, but the five Plan-level wrappers must not.
grep -q ' = .*Joint_Driver_call___redArg(' "$tmp/closure.c"
if grep -E 'Joint_Closure_(term|arm|enter|saveCell|readCell)\(' "$tmp/closure.c"; then
  echo 'Unexpected closure-specific Driver wrapper' >&2
  exit 1
fi
grep -q 'lean_apply_[0-9]*(v_build_' "$tmp/closure.c"
if grep -E 'Yuta_Admission_budgetR|Visit_issue|Direct_issue|Machine_Code_|DirectFn_(compile|fetch|saveFn|invokeFn|oracle)|Joint_Total_(solve|execute)|Joint_Closure_(old|foldPlan|compile|test)(___redArg|\()|Emission_(model|reify|instructions)|Direct_Output_code|lean_apply_1\(v_code_' "$tmp/closure.c"; then
  echo 'Unexpected label, instruction projection or reference evaluator in JointClosure' >&2
  exit 1
fi
# Check that depth approximations and retries have been erased.
if grep -E 'Joint_(eval|dispatch|run|runIssued|Depth_(seek|bounded|total)|DirectHeap_prepare)(___|\()' "$tmp/closure.c"; then
  echo 'Unexpected bounded evaluator in JointClosure' >&2
  exit 1
fi
grep -q 'IssuedRun_relink' "$tmp/filling.c"
grep -q 'Worker_direct' "$tmp/entry.c"
if grep -E 'Direct_(checked|issue)|Yuta_Admission_(budgetR|walk)|Machine_Code_|Emission_(model|reify|instructions)|Native_Memory_Form|DirectHeap_(pick|paired|unpacked|invoke|method|link|prepare|relink|run)|Closure_(old|solve|test|foldPlan)' "$tmp/entry.c" "$tmp/initial.c" "$tmp/filling.c" "$tmp/start.c"; then
  echo 'Unexpected client recheck or instruction generation after filling' >&2
  exit 1
fi
grep -q 'Direct_foldEntries' "$tmp/initial.c"
# The loader and local bindings share the cached closure projection.
sed -n '/IssuedRun_Route_bind___redArg(.*){/,/^}/p' "$tmp/route.c" > "$tmp/load-body"
grep -q 'lean_thunk_get_own(v_issued_' "$tmp/load-body"
grep -q 'lean_apply_3(v_fst_' "$tmp/load-body"
grep -q "Joint_Closure_ops" "$tmp/load-body"
if grep -E 'Yuta_Admission_(step|Known_put)|Direct_knownOfBuilt|Machine_Code_|Direct_Output_code|Emission_Fragment_code|Joint_eval|Machine_evalWith|Emission_(model|reify|instructions)|lean_apply_1\(v_code_' "$tmp/initial.c"; then
  echo 'physical execution rechecked declarations or requested instructions' >&2
  exit 1
fi
if [ "${1:-}" = "--reference" ] || [ "${1:-}" = "--all" ]; then
  lake build -q Tests.Memory_MemoryTests Tests.Memory_MemoryFailuresTests Tests.Memory_MemoryMachineTests
  lake env lean -DwarningAsError=true "Yuta/Ownership_AutoRegion_ReferenceAgreement.lean"
  if [ "$1" = "--reference" ]; then exit 0; fi
fi
if [ "${1:-}" = "--all" ]; then shift; fi
if [ "${1:-}" = "--start" ]; then exit 0; fi
lake env lean -o "$tmp/Inference.olean" "Yuta/Ownership_AutoRegion_Inference.lean"
lake env lean -o "$tmp/SourceRule.olean" "Yuta/Ownership_AutoRegion_SourceRule.lean"
lake env lean -o "$tmp/Cut.olean" "Yuta/Ownership_AutoRegion_Cut.lean"
lake env lean -o "$tmp/TreeShape.olean" "Yuta/Ownership_AutoRegion_TreeShape.lean"
lake env lean -o "$tmp/Fusion.olean" "Yuta/Ownership_AutoRegion_Fusion.lean"
lake env lean -o "$tmp/FusionCost.olean" "Yuta/Ownership_AutoRegion_FusionCost.lean"
lake env lean -o "$tmp/Cross.olean" "Yuta/Ownership_AutoRegion_Cross.lean"
lake env lean "Yuta/Ownership_AutoRegion_CrossCost.lean"
lake env lean -o "$tmp/Chain.olean" "Yuta/Ownership_AutoRegion_Chain.lean"
lake env lean -o "$tmp/Deforest.olean" "Yuta/Ownership_AutoRegion_Deforest.lean"
lake env lean "Yuta/Ownership_AutoRegion_Spine.lean"
lake env lean -o "$tmp/DeforestCost.olean" "Yuta/Ownership_AutoRegion_DeforestCost.lean"
lake env lean -o "$tmp/Branch.olean" "Yuta/Ownership_AutoRegion_Branch.lean"
lake env lean -o "$tmp/Unified.olean" "Yuta/Ownership_AutoRegion_Unified.lean"
lake env lean "Yuta/Ownership_AutoRegion_UnifiedCost.lean"
lake env lean -o "$tmp/Extract.olean" "Tests/AutoRegion_Extract.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointBranch.olean" "Yuta/Ownership_AutoRegion_JointBranch.lean"
lake env lean -o "$tmp/JointRelease.olean" "Yuta/Ownership_AutoRegion_JointRelease.lean"
lake env lean -o "$tmp/JointShared.olean" "Yuta/Ownership_AutoRegion_JointShared.lean"
lake env lean -DwarningAsError=true -o "$tmp/StaticRelease.olean" "Yuta/Ownership_AutoRegion_StaticRelease.lean"
lake env lean -DwarningAsError=true "Tests/AutoRegion_JointTests.lean"
lake env lean -o "$tmp/Sound.olean" "Tests/AutoRegion_Sound.lean"
lake env lean -o "$tmp/Safety.olean" "Tests/AutoRegion_Safety.lean"
lake env lean "Yuta/Ownership_AutoRegion_Freshness.lean"
lake env lean -o "$tmp/LastUse.olean" "Tests/AutoRegion_LastUse.lean"
lake env lean -o "$tmp/ReadEnd.olean" "Tests/AutoRegion_ReadEnd.lean"
lake env lean "Tests/AutoRegion_Authority.lean"
lake env lean "Tests/AutoRegion_Isolation.lean"
lake env lean "Tests/AutoRegion_TailDPS.lean"
# A reusable field must not silently duplicate a linear argument.
sed 's/Enclose(once Box)/Enclose(Box)/' "$dir/Flow.yuta" >"$tmp/Flow.yuta"
if .lake/build/bin/yuta "$tmp/Flow.yuta" >"$tmp/negative" 2>&1; then
  echo 'unexpected acceptance of reusable field' >&2
  exit 1
fi
grep -q 'wrapOnce does not use every value as declared' "$tmp/negative"
if [ "${1:-}" = "--unified" ] || [ "${1:-}" = "--deforest" ] || [ "${1:-}" = "--cross" ]; then
  AUTO_REGION_BUILD="$tmp" python3 -B "$dir/fusion_tests.py" "$@"
elif [ "${1:-}" = "--fusion" ]; then
  shift
  AUTO_REGION_BUILD="$tmp" python3 -B "$dir/fusion_tests.py" "$@"
elif [ "${1:-}" = "--compare" ]; then
  shift
  AUTO_REGION_BUILD="$tmp" python3 -B "$dir/compare.py" "$@"
else
  AUTO_REGION_BUILD="$tmp" python3 -B "$dir/tests.py" "$@"
fi
