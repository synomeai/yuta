#!/bin/sh
# Usage: sh check.sh [kernel checkout] [live|all|direct|common-step|physical-sub|paid-code|origin-drop|local-release]
set -eu
proofs=$(cd "$(dirname "$0")" && pwd)
cd "${1:-$proofs/../..}"
suite=${2:-all}
if [ "$#" -eq 0 ]; then suite=live; fi
case "$suite" in
  live)
    lake build -q Yuta.Ownership.AuthorityCore Yuta.Kernel.Compute Yuta.Surface.Observation research.Memory.Main research.Memory.Compile research.Memory.Acceptance ;;
  common-step|physical-sub|paid-code|origin-drop|local-release)
    test -f .lake/build/lib/lean/Yuta/Surface/Memory.olean || {
      echo 'Prepare Yuta.Surface.Runs and Yuta.Surface.Memory in the reference checkout first.' >&2
      exit 1
    } ;;
  all|direct)
    test -f Yuta/Kernel/Memory/Main.lean || {
      echo 'Pass the checkout of synomeai/yuta at 9b559551 as the first argument.' >&2
      exit 1
    }
    lake build -q Yuta.Surface.Runs Yuta.Surface.Memory ;;
  *) echo "Unknown suite: $suite" >&2; exit 2 ;;
esac

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

# Compile once in dependency order. Emit C for the regression checks below.
modules() {
  for mod do
    case "$mod" in
      *Tests) lean -R "$proofs" -o "$out/$mod.olean" "$proofs/$mod.lean" ;;
      *) lean -R "$proofs" -o "$out/$mod.olean" -c "$out/$mod.c" "$proofs/$mod.lean" ;;
    esac
  done
}

# A reference checkout predates Yuta.Ownership. Keep its other Yuta modules
# visible under the same search root when compiling the standalone proofs.
if [ "$suite" != live ]; then
  mkdir -p "$out/Yuta/Ownership"
  for path in "$PWD"/.lake/build/lib/lean/Yuta/*; do
    [ "${path##*/}" = Ownership ] || ln -s "$path" "$out/Yuta/"
  done
  for mod in Ownership Regions AuthorityCore; do
    lean -R "$proofs/../.." -o "$out/Yuta/Ownership/$mod.olean" "$proofs/../../Yuta/Ownership/$mod.lean"
  done
fi

# The live-row proofs use the current kernel. They do not need the
# reference checkout's instruction emitter or its replacement walk.
if [ "$suite" = live ]; then
  modules ExecutionCommon Projection Generate CommonKernel Arena Fragment
  modules Pop Residual Flow Live GenerateTests ArenaTests FlowTests LiveTests
  exit 0
fi

modules ExecutionCommon Projection Generate Instructions CommonKernel Arena Fragment Emission
# The reference definitions stay reducible in proofs. Check the compiled path.
for rule in var imm fn call make split dispatch; do
  grep -q "Fused_Layout_Raw_$rule" "$out/Emission.c" || {
    echo "Expected shared fragment layout for $rule" >&2
    exit 1
  }
done
# The reference checkout has its own walk and calls Param.Each M1.Total.Each.
# Compile the shared recursion against that kernel, then prove equality
# to its independent implementation before checking the machine adapter.
{
  echo 'import Yuta.Kernel.OneContext.Walk'
  echo 'namespace OneContext'
  echo 'section'
  echo 'open UK2 UK3 Expr Param Via'
  echo 'open M1.Total (Each yields)'
  echo 'variable {D : Fams} {S : Scope} (ok : Ready D.sig) (w : Formed D.sig S.ctx)'
  echo 'include ok w'
  sed -n '/^-- Shared demand premises/,/^-- End shared demand premises/p' "$proofs/../../Yuta/Kernel/Walk.lean"
  echo 'end'
  echo 'namespace WalkWith'
  echo 'open UK2 UK3 Param'
  echo 'open YutaUsage (Mode)'
  echo 'open M1.Total (Each)'
  echo 'variable {D : Fams} {S : Scope} {s : Sig} {t : Expr}'
  cat "$proofs/PlacedProjection.lean"
  sed -n '/^-- Shared walk recursion$/,/^end WalkWith$/p' "$proofs/../../Yuta/Kernel/Walk.lean"
  echo 'end OneContext'
} > "$out/WalkWith.lean"
lean -R "$out" -o "$out/WalkWith.olean" -c "$out/WalkWith.c" "$out/WalkWith.lean"
modules WalkReference
sed 's/^import Yuta\.Kernel\.Walk$/import WalkReference/' \
  "$proofs/Fused.lean" > "$out/Fused.lean"
lean -R "$out" -o "$out/Fused.olean" -c "$out/Fused.c" "$out/Fused.lean"
# Demand supplies the normalized heads. The emitter must not normalize
# them again or reconstruct the pair modes by inspecting the annotation.
if grep -E ' = l(p_yuta)?_(Param_(headR|normalR|Sig_find)|Generate_pairModes|M1_Total_nf)' "$out/Fused.c"; then
  echo 'Repeated demand calculation or family lookup in the emitter.' >&2
  exit 1
fi
modules KernelAlgebra Direct
modules Pop Residual Flow Live Transfer Bare Unique Conserve FusedConserve
modules GenerateTests ArenaTests FlowTests LiveTests TransferTests BareTests ConserveTests
modules DirectTests FusedTests FusedConserveTests KernelAlgebraTests

# Unit needs only the checker. The reference kernel implements walk by DAG.cached.
if grep -E ' = l_(Fused_(compileFor|compileSource|prepareSource|bundle|runtime)|OneContext_WalkWith_|Yuta_Memory_(Tree|Frag)|Generate_generate)' "$out/KernelAlgebra.c" ||
   ! grep -Eq ' = l(p_yuta)?_OneContext_(walk|DAG_cached)(___redArg)?\(' "$out/KernelAlgebra.c"; then
  echo 'Unexpected runtime backend in the kernel-only entry.' >&2
  exit 1
fi

if grep -E 'Memory_Tree|l_Generate_(build|derive|generate)(_|\()' "$out/Direct.c"; then
  echo 'Unexpected reference to the Tree path in generated C.' >&2
  exit 1
fi
if ! grep -q ' = l_OneContext_WalkWith_project___at___00OneContext_WalkWith_walkBoth_spec' "$out/Fused.c" ||
   grep -E 'Memory_Tree|l_Direct_(emit|compile)|l_Generate_(answer|binder|build|derive|generate)|_Param_walk|_OneContext_termR|_Surface_Kernel_accepts\(' "$out/Fused.c"; then
  echo 'Unexpected reference to a second entry check or erasure pass.' >&2
  exit 1
fi
if grep -E 'Memory_Tree|l_Direct_(compile|emit)|l_Arena_Conserve_(execute|due|rights)|l_Arena_(PortCut|ShapeCut|Bare|Transfer)_' "$out/FusedConserve.c"; then
  echo 'Unexpected reference path in fused execution.' >&2
  exit 1
fi

# No separate source checker in the direct entry point.
if ! grep -q ' = l_Fused_compileRuntime(' "$out/Direct.c" ||
   grep -q ' = l_.*_Surface_Kernel_accepts(' "$out/Direct.c"; then
  echo 'Direct.compile must use the runtime projection of walkBoth.' >&2
  exit 1
fi

[ "$suite" != direct ] || exit 0
if [ "$suite" != paid-code ] && [ "$suite" != local-release ]; then
  modules Lifetime OriginDrop OriginDropTests
  [ "$suite" != origin-drop ] || exit 0
fi
if [ "$suite" = all ] || [ "$suite" = paid-code ] || [ "$suite" = local-release ]; then
  modules ShapeCut Ports PortCut ShapeCutTests PaidCode PaidCodeTests
  if grep -E 'l_Arena_Transfer_|l_Arena_PortCut_(infer|methods|args|execute)|l_Generate_(generate|build|derive)|l_ReleaseOrder_|l_Arena_Flow_spend' "$out/PaidCode.c" ||
     ! grep -q ' = l_Fused_compileRuntime(' "$out/PaidCode.c"; then
    echo 'Unexpected runtime dependency in PaidCode.c' >&2
    exit 1
  fi
  [ "$suite" != paid-code ] || exit 0
fi
modules CommonStep CommonIntro JointResult Schedule Weave
if [ "$suite" = local-release ]; then
  modules Lifetime Returning Partition RegionRun Owned DerivationIR RulesOnly ResourceAlgebra WalkEmit
fi
check_release() {
  modules Issued LocalRelease LocalReleaseTests
  if grep -E 'l_(OneContext_WalkWith_Target_product|LocalRelease_(hints|attach|decorateBlocks)|Yuta_Memory_Frag_program|Fused_Algebra_eval|WalkEmit_compile)' "$out/LocalRelease.c" "$out/Issued.c" ||
     ! grep -q ' = l_Fused_compileSource' "$out/LocalRelease.c"; then
    echo 'Expected one source compilation with direct release instructions.' >&2
    exit 1
  fi
}
if [ "$suite" = local-release ]; then
  check_release
  exit 0
fi
modules Returning Boundary Partition RegionRun Owned OwnedOrder SharedRun SharedHeap
modules CommonStepTests JointTests ScheduleTests WeaveTests SharedHeapTests
modules DerivationIR DerivationIRTests
modules RulesOnly RulesOnlyTests
modules ResourceAlgebra ResourceAlgebraTests
grep -q 'Fused_Layout_Raw_args' "$out/ResourceAlgebra.c" || {
  echo 'Expected shared argument layout for parallel lanes' >&2
  exit 1
}
modules WalkEmit WalkEmitTests WalkReturn WalkReturnTests
if [ "$suite" = all ]; then check_release; fi
modules ReadSub ReadSubTests
if ! grep -q ' = l_Fused_sourceWith' "$out/WalkEmit.c" ||
   grep -E 'l_(RulesOnly_|DerivationIR_splitAt|Fused_Algebra_eval|Direct_emit|Generate_generate|Yuta_Memory_Tree)' "$out/WalkEmit.c" ||
   grep -E 'l_OneContext_(walk|sharedWalk)|l_Param_walk' "$out/WalkWith.c" "$out/WalkEmit.c" ||
   grep -E 'l_(WalkEmit_|Yuta_Memory_)' "$out/WalkWith.c"; then
  echo 'Unexpected second checker or machine dependency in WalkWith.' >&2
  exit 1
fi
modules Composition CompositionTests
if grep -E 'l_(DerivationIR_splitAt|Fused_Algebra_eval|Generate_generate|Yuta_Memory_Tree_lower|ResourceAlgebra_Spec_)' "$out/ResourceAlgebra.c" ||
   ! grep -q ' = l_Fused_compileRuntime(' "$out/ResourceAlgebra.c"; then
  echo 'Unexpected reference pass in resource interpretation.' >&2
  exit 1
fi
if grep -E 'l_Generate_(answer|binder|build|derive|generate)|l_Fused_Algebra_eval|_Surface_Kernel_accepts\(' "$out/DerivationIR.c" ||
   ! grep -q ' = l_Fused_compileFor(' "$out/DerivationIR.c"; then
  echo 'Unexpected reference pass in the structured compiler.' >&2
  exit 1
fi

[ "$suite" != common-step ] || exit 0
modules ContextPlace PhysicalSub PhysicalSubTests
modules Absent AbsentTests
modules ReleaseOrder ReleaseOrderTests

[ "$suite" = all ] || exit 0
modules ContextRun Oldest DependencyRun EarlyDrop
modules InstructionTests ResidualTests PortTests ReturningTests ContextTests
modules RegionTests OwnedTests DependencyTests EarlyDropTests PlaceTests

# No borrower bits, reference accounting, instruction pass or heap tracing.
if grep -E ' = l_(Arena_(Transfer_|Flow_|RegionRun_|Conserve_|Lifetime_|Partition_|ContextRun_encode)|Schedule_|Generate_|Fused_compile)' "$out/Oldest.c" "$out/DependencyRun.c"; then
  echo 'Unexpected dependency in lifetime execution.' >&2
  exit 1
fi
# Only the one-shot wrapper compiles. The precompiled entry takes no kernel.
if grep -E ' = l_(Arena_(Returning|Partition|Owned|Conserve|Flow|ContextRun)_|CommonStep_Machine_run|Generate_|Direct_|Schedule_|Fused_Emitted_(compute|normalize|order)|UK2_computeAt|M1_Total_nf|M1_Direct_body)' "$out/Owned.c" ||
   ! grep -q ' = l_Arena_RegionRun_evaluate(' "$out/Owned.c"; then
  echo 'Unexpected dependency in Fused owned execution.' >&2
  exit 1
fi
# Only Transfer's local action is required, no cutoff, ticket calculation or marking pass.
if grep -E ' = l_Arena_(Partition_|Boundary_|ContextRun_|Flow_|Lifetime_|Conserve_|Pop_(pop|reclaim)|Transfer_(weight|edges|trim))' "$out/RegionRun.c"; then
  echo 'Unexpected analysis or prefix dependency in local region return.' >&2
  exit 1
fi
if grep -E ' = l_Arena_(Lifetime_|Flow_|Boundary_endOf|ContextRun_encode|ContextRun_atState)' "$out/ContextRun.c"; then
  echo 'Unexpected context traversal or proof dependency.' >&2
  exit 1
fi
# Proof-only usage accounts and alternative ownership analyses must not
# enter the direct compiler or the runtime wrapper.
if grep -E 'Memory_Tree|l_Generate_(build|derive|generate)(_|\()|l_Arena_(PortCut|ShapeCut|Bare|Transfer)_|l_Arena_Conserve_(due|rights)\(' "$out/Direct.c" "$out/Conserve.c" "$out/Returning.c" "$out/ContextRun.c"; then
  echo 'Unexpected dependency in direct execution.' >&2
  exit 1
fi
