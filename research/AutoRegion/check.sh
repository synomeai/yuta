#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
dir=research/AutoRegion
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build -q yuta research.DerivationMinimum Yuta.Surface.Link Yuta.Kernel.DirectEvaluation Tests.Witnesses Yuta.Kernel.Dependencies Yuta.Surface.Observation Yuta.Surface.Closed Yuta.Surface.Parse Yuta.Surface.Optimize Yuta.Kernel.PlacementPreservation >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -o "$tmp/Ownership.olean" research/Ownership.lean
lake env lean -o "$tmp/Storage.olean" research/Optimization/Storage.lean
lake env lean -o "$tmp/Routing.olean" research/LinearMemory/Routing.lean
lake env lean -o "$tmp/Regions.olean" research/LinearMemory/Regions.lean
lake env lean -o "$tmp/AuthorityCore.olean" "$dir/AuthorityCore.lean"
lake env lean -o "$tmp/IssuedMemory.olean" "$dir/IssuedMemory.lean"
lake env lean -o "$tmp/ContextMemory.olean" "$dir/ContextMemory.lean"
lake env lean -o "$tmp/TransportMemory.olean" "$dir/TransportMemory.lean"
lake env lean -o "$tmp/RuleMemory.olean" "$dir/RuleMemory.lean"
lake env lean "$dir/IssuedMemoryTests.lean"
lake env lean -o "$tmp/JointRuns.olean" "$dir/JointRuns.lean"
lake env lean -o "$tmp/JointOwnership.olean" "$dir/JointOwnership.lean"
lake env lean -o "$tmp/JointUse.olean" "$dir/JointUse.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointPreservation.olean" "$dir/JointPreservation.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointLayout.olean" "$dir/JointLayout.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointInput.olean" "$dir/JointInput.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointDepth.olean" research/AutoRegion/JointDepth.lean
lake env lean -DwarningAsError=true -o "$tmp/DerivationFold.olean" "$dir/DerivationFold.lean"
lake env lean -DwarningAsError=true -o "$tmp/CheckedEmission.olean" -c "$tmp/checked.c" "$dir/CheckedEmission.lean"
lake env lean -DwarningAsError=true "$dir/DerivationFoldTests.lean"
grep -q 'WalkWith_descend' "$tmp/checked.c"
grep -q 'CheckedEmission_settle' "$tmp/checked.c"
grep -q 'CheckedEmission_conclude' "$tmp/checked.c"
if grep -E 'DirectFn_compile|Certificate_certify|Yuta_Admission_budgetR|Machine_Code_|Native_(model|reify|instructions)|(Visit_issue|Direct_issue)(___redArg|\()' "$tmp/checked.c"; then
  echo 'Unexpected separate issuance, budget pass or compilation in CheckedEmission' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/JointPlan.olean" "$dir/JointPlan.lean"
lake env lean -DwarningAsError=true -o "$tmp/DirectWork.olean" -c "$tmp/driver.c" "$dir/DirectWork.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointClosure.olean" -c "$tmp/closure.c" "$dir/JointClosure.lean"
lake env lean -DwarningAsError=true "$dir/JointClosureTests.lean"
lake env lean -DwarningAsError=true -o "$tmp/MinimalSlots.olean" "$dir/MinimalSlots.lean"
lake env lean -DwarningAsError=true -o "$tmp/CompactCapture.olean" "$dir/CompactCapture.lean"
lake env lean -DwarningAsError=true -o "$tmp/BindSeq.olean" "$dir/BindSeq.lean"
lake env lean -DwarningAsError=true -o "$tmp/HeapRelation.olean" "$dir/HeapRelation.lean"
lake env lean -DwarningAsError=true -o "$tmp/ResourceMap.olean" "$dir/ResourceMap.lean"
lake env lean -DwarningAsError=true -o "$tmp/OwnedEnvironment.olean" "$dir/OwnedEnvironment.lean"
lake env lean -DwarningAsError=true -o "$tmp/ReturnConstruction.olean" "$dir/ReturnConstruction.lean"
lake env lean -DwarningAsError=true -c "$tmp/result-bind.c" "$dir/ResultBind.lean"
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
lake env lean -DwarningAsError=true -o "$tmp/TailWrite.olean" "$dir/TailWrite.lean"
lake env lean -DwarningAsError=true -o "$tmp/PremiseFold.olean" "$dir/PremiseFold.lean"
lake env lean -DwarningAsError=true -o "$tmp/InitialDerivation.olean" "$dir/InitialDerivation.lean"
lake env lean -DwarningAsError=true -o "$tmp/ClosureResult.olean" "$dir/ClosureResult.lean"
lake env lean -DwarningAsError=true -o "$tmp/IssuedRun.olean" -c "$tmp/issued-run.c" "$dir/IssuedRun.lean"
lake env lean -DwarningAsError=true -c "$tmp/fused.c" "$dir/FusedProgram.lean"
# The proof model, derivation and reference interpreter must erase.
# Lean may inline derive and call its specialized descent directly.
# Count both forms together, rejecting a second traversal.
test "$(grep -Ec ' = l_(AutoRegion_CheckedEmission_derive|Yuta_Admission_WalkWith_descend___at___00AutoRegion_CheckedEmission_derive_spec__[0-9]+)___redArg\(' "$tmp/fused.c")" -eq 1
grep -q ' = l_AutoRegion_Joint_Closure_IssuedRun_execute___redArg(' "$tmp/fused.c"
if grep -E 'PremiseFold_|LocalRule_|Machine_Code_|(Direct_issue|WalkWith_project|FusedProgram_(lookup|reference|finalize))(___|\()' "$tmp/fused.c"; then
  echo 'Unexpected reference computation in fused program' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/ClosureInduction.olean" "$dir/ClosureInduction.lean"
lake env lean -DwarningAsError=true -o "$tmp/ClosureEntry.olean" -c "$tmp/entry.c" "$dir/ClosureEntry.lean"
lake env lean -DwarningAsError=true "$dir/ReturnAuthority.lean"
lake env lean -DwarningAsError=true -o "$tmp/ClosureReuse.olean" -c "$tmp/into.c" "$dir/ClosureReuse.lean"
grep -q 'IssuedRun_pairInto' "$tmp/into.c"
if grep -E 'instMonadAction|IssuedRun_(entryModel|observe)|comparisonSlot|binderIndex|Closure_Fn_apply|Machine_Code_|TailDPS_|Native_(instructions|model)' "$tmp/into.c"; then
  echo 'Unexpected probe, reference interpreter or proof in direct construction' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/FeedSubstitution.olean" "$dir/FeedSubstitution.lean"
lake env lean -DwarningAsError=true -o "$tmp/ClosureRoute.olean" -c "$tmp/route.c" "$dir/ClosureRoute.lean"
# The ordinary array read still needs its bounds check. No comparison
# of the returned pointer against the input extent selects authority.
grep -q 'IssuedRun_Route_supplyFields' "$tmp/route.c"
grep -q 'IssuedRun_Route_walk' "$tmp/route.c"
if grep -E 'Route_(feedK|passK|substitute)|Relay_(of|table)|Direct_(exits|supply)|Val_feed|Entry_resume|returnedRoot|lean_nat_dec_le\(|lean_nat_max| = .*Machine_Code_|Native_(model|instructions)' "$tmp/route.c"; then
  echo 'Unexpected return probe or interpreter call in forwarding fold' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/ContextChain.olean" "$dir/ContextChain.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointInitial.olean" -c "$tmp/initial.c" "$dir/JointInitial.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointFilling.olean" -c "$tmp/filling.c" "$dir/JointFilling.lean"
lake env lean -DwarningAsError=true -o "$tmp/ReleaseMinimum.olean" "$dir/ReleaseMinimum.lean"
lake env lean -DwarningAsError=true "$dir/CertifiedMinimum.lean"
lake env lean -DwarningAsError=true "$dir/JointInitialTests.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointStart.olean" -c "$tmp/start.c" "$dir/JointStart.lean"
for unit in initial start; do
  grep -q " = .*IssuedRun_Route_bind" "$tmp/$unit.c"
done
lake env lean -DwarningAsError=true -o "$tmp/JointInitialSequence.olean" "$dir/JointInitialSequence.lean"
lake env lean -DwarningAsError=true "$dir/ClosureInductionTests.lean"
if grep -E 'Entry_resume|returnedRoot|afterArgs|FreshArms|Root_after|Machine_parameters|Direct_supply|Direct_exits' "$tmp/entry.c" "$tmp/initial.c" "$tmp/filling.c" "$tmp/start.c"; then
  echo 'Unexpected second traversal in recursive ownership transfer' >&2
  exit 1
fi
sed -n '/IssuedRun_execute___redArg(.*){/,/^}/p' "$tmp/issued-run.c" > "$tmp/issued-body"
grep -q 'Closure_Worker_direct' "$tmp/issued-body"
if grep -E 'CheckedEmission_|Direct_issue|Closure_Program|Closure_Logical_|Machine_evalWith|Machine_Code_|Native_(reify|instructions)|lean_thunk_get' "$tmp/issued-body"; then
  echo 'Unexpected rechecking or rebuilding a projected Issued' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/Realize.olean" -c "$tmp/realize.c" "$dir/Realize.lean"
lake env lean -DwarningAsError=true -o "$tmp/Behavior.olean" "$dir/Behavior.lean"
# Check the two specialized recursive functions, not the generic fallback.
# Each carries only the original arguments and two capture-free continuations.
check_worker() {
  for worker in direct branch; do
    case "$worker" in
      direct) arity=3; step="${2}_stepTerm" ;;
      branch) arity=5; step=Driver_stepArm ;;
    esac
    sed -n "/^LEAN_EXPORT lean_object\* l_AutoRegion_Joint_Driver_${worker}___at.*___redArg(lean_object.*){/,/^}/p" "$1" > "$tmp/worker-body"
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
  if grep -E 'Driver_(direct|branch)___redArg\(|Driver_(Plan|Query|foldPlan|selectArm)(_|\()' "$1"; then
    echo "Unspecialized driver in $2" >&2
    exit 1
  fi
}
check_worker "$tmp/closure.c" Worker
if grep -E 'Joint_(Closure|Total)_(walk|solve|old|test|body|layer)(___redArg|\()|Driver_(Plan|Query|foldPlan|selectArm)(_|\()' "$tmp/closure.c" "$tmp/driver.c"; then
  echo 'Unexpected plan interpreter in a direct worker' >&2
  exit 1
fi
sed -n '/Realize_fromIssued___redArg(.*){/,/^}/p' "$tmp/realize.c" > "$tmp/from-issued"
grep -q 'lean_apply_[0-9]*(v_build_' "$tmp/from-issued"
if grep -E 'CheckedEmission_derive|WalkWith_descend|Direct_issue|Native_(model|reify|instructions)|Direct_Output_code' "$tmp/from-issued"; then
  echo 'Stored derivation unexpectedly rechecked or interpreted' >&2
  exit 1
fi
lake env lean -DwarningAsError=true -o "$tmp/ProofDependencies.olean" "$dir/ProofDependencies.lean"
grep -q 'CheckedEmission_derive' "$tmp/closure.c"
grep -q 'Joint_Closure_enter' "$tmp/closure.c"
grep -q 'lean_apply_[0-9]*(v_build_' "$tmp/closure.c"
if grep -E 'Yuta_Admission_budgetR|Visit_issue|Direct_issue|Machine_Code_|DirectFn_(compile|fetch|saveFn|invokeFn|oracle)|Joint_Total_(solve|execute)|Joint_Closure_(old|foldPlan|compile|test)(___redArg|\()|Native_(model|reify|instructions)|Direct_Output_code|lean_apply_1\(v_code_' "$tmp/closure.c"; then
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
if grep -E 'Direct_(checked|issue)|Yuta_Admission_(budgetR|walk)|Machine_Code_|Native_(model|reify|instructions)|Native_Memory_Form|DirectHeap_(pick|paired|unpacked|invoke|method|link|prepare|relink|run)|Closure_(old|solve|test|foldPlan)' "$tmp/entry.c" "$tmp/initial.c" "$tmp/filling.c" "$tmp/start.c"; then
  echo 'Unexpected client recheck or instruction generation after filling' >&2
  exit 1
fi
grep -q 'Direct_foldEntries' "$tmp/initial.c"
# The loader and local bindings share the cached closure projection.
sed -n '/IssuedRun_Route_bind___redArg(.*){/,/^}/p' "$tmp/route.c" > "$tmp/load-body"
grep -q 'lean_thunk_get_own(v_issued_' "$tmp/load-body"
grep -q 'lean_apply_3(v_fst_' "$tmp/load-body"
grep -q "Joint_Closure_ops" "$tmp/load-body"
if grep -E 'Yuta_Admission_(step|Known_put)|Direct_knownOfBuilt|Machine_Code_|Direct_Output_code|Native_Fragment_code|Joint_eval|Machine_evalWith|Native_(model|reify|instructions)|lean_apply_1\(v_code_' "$tmp/initial.c"; then
  echo 'physical execution rechecked declarations or requested instructions' >&2
  exit 1
fi
if [ "${1:-}" = "--reference" ] || [ "${1:-}" = "--all" ]; then
  lake build -q research.Memory.MemoryTests research.Memory.MemoryFailuresTests research.Memory.MemoryMachineTests
  lake env lean -DwarningAsError=true "$dir/ReferenceAgreement.lean"
  if [ "$1" = "--reference" ]; then exit 0; fi
fi
if [ "${1:-}" = "--all" ]; then shift; fi
if [ "${1:-}" = "--start" ]; then exit 0; fi
lake env lean -o "$tmp/Inference.olean" "$dir/Inference.lean"
lake env lean -o "$tmp/SourceRule.olean" "$dir/SourceRule.lean"
lake env lean -o "$tmp/Cut.olean" "$dir/Cut.lean"
lake env lean -o "$tmp/TreeShape.olean" "$dir/TreeShape.lean"
lake env lean -o "$tmp/Fusion.olean" "$dir/Fusion.lean"
lake env lean -o "$tmp/FusionCost.olean" "$dir/FusionCost.lean"
lake env lean -o "$tmp/Cross.olean" "$dir/Cross.lean"
lake env lean "$dir/CrossCost.lean"
lake env lean -o "$tmp/Chain.olean" "$dir/Chain.lean"
lake env lean -o "$tmp/Deforest.olean" "$dir/Deforest.lean"
lake env lean "$dir/Spine.lean"
lake env lean -o "$tmp/DeforestCost.olean" "$dir/DeforestCost.lean"
lake env lean -o "$tmp/Branch.olean" "$dir/Branch.lean"
lake env lean -o "$tmp/Unified.olean" "$dir/Unified.lean"
lake env lean "$dir/UnifiedCost.lean"
lake env lean -o "$tmp/Extract.olean" "$dir/Extract.lean"
lake env lean -DwarningAsError=true -o "$tmp/JointBranch.olean" "$dir/JointBranch.lean"
lake env lean -o "$tmp/JointRelease.olean" "$dir/JointRelease.lean"
lake env lean -o "$tmp/JointShared.olean" "$dir/JointShared.lean"
lake env lean -DwarningAsError=true -o "$tmp/StaticRelease.olean" "$dir/StaticRelease.lean"
lake env lean -DwarningAsError=true "$dir/JointTests.lean"
lake env lean -o "$tmp/Sound.olean" "$dir/Sound.lean"
lake env lean -o "$tmp/Safety.olean" "$dir/Safety.lean"
lake env lean "$dir/Freshness.lean"
lake env lean -o "$tmp/LastUse.olean" "$dir/LastUse.lean"
lake env lean -o "$tmp/ReadEnd.olean" "$dir/ReadEnd.lean"
lake env lean "$dir/Authority.lean"
lake env lean "$dir/Isolation.lean"
lake env lean "$dir/TailDPS.lean"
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
