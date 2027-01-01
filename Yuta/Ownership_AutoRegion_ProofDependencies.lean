import Yuta.Ownership_AutoRegion_JointInitialSequence
import Yuta.Ownership_AutoRegion_ClosureReuse
import Yuta.Ownership_AutoRegion_Behavior
import Lean

/-! Source dependencies of certificates, including proof terms. Runtime
dependencies are checked separately against the generated C in check.sh. -/
open Lean
open AutoRegion

private def dependencies (env : Environment) (root : Name) : IO NameSet := do
  let output := (← IO.getEnv "YUTA_PROOF_INDEX").isSome
  let mut seen : NameSet := {}
  let mut todo := [root]
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if [`Lean, `Std, `Init].contains mod.getRoot then continue
    let some info := env.find? n | continue
    if output then
      IO.println s!"{root}\t{mod}\t{n}"
    todo := info.getUsedConstantsAsSet.toList ++ todo
  return seen

private def auditAxioms (root : Name) : Elab.Command.CommandElabM Unit := do
  let axioms ← collectAxioms root
  for a in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains a do
      throwError "unexpected axiom {a} in {root}"

def auditExecution (roots : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  for root in roots do
    auditAxioms root
    let deps ← dependencies env root
    for required in [``CheckedEmission.checkWith_eq, ``Joint.projectedRuns, ``Joint.accountRange,
        ``Joint.Depth.witness, ``Joint.Closure.exact_heap] do
      unless deps.contains required do
        throwError "{root} bypasses {required}"

run_cmd do
  auditExecution [``Joint.Closure.success, ``Joint.Closure.certifiedRun]

-- The three preservation results must continue to share the induction
-- on the written rules, including hole filling and execution after placement.
run_cmd do
  let env ← getEnv
  for root in [``Yuta.Admission.Admit.move, ``Yuta.Admission.Admit.shown, ``Yuta.Admission.Admit.pays,
      ``Yuta.Admission.TermOK.fill, ``Yuta.Admission.Built.safeAt] do
    auditAxioms root
    let deps ← dependencies env root
    unless deps.contains ``Yuta.Admission.Admit.preservation do
      throwError "{root} bypasses the common preservation theorem"

-- The target universe still includes the optional syntax type. No
-- instruction construction, interpretation or simulation may justify
-- a direct generation theorem or the concrete worker calculation.
open Surface.Machine in
run_cmd do
  let env ← getEnv
  for root in [``Joint.projectedRuns, ``Joint.accountRange, ``IssuedMemory.Fits.reissue, ``IssuedMemory.Fits.rebuild, ``Joint.Closure.IssuedRun.rebuild,
      ``Joint.Closure.IssuedRun.entrySimulation, ``Joint.Closure.IssuedRun.linkedPhysical,
      ``Joint.Closure.IssuedRun.Suspended.known, ``Joint.Closure.IssuedRun.Suspended.pending,
      ``Joint.Closure.IssuedRun.Suspended.move, ``Joint.Closure.IssuedRun.Suspended.extend,
      ``Joint.Closure.IssuedRun.resumeEntry, ``Joint.Closure.IssuedRun.fieldEntry,
      ``Joint.Closure.IssuedRun.argumentEntry, ``Joint.Closure.IssuedRun.frameEntry, ``Joint.Closure.IssuedRun.linkedPart, ``Joint.Closure.IssuedRun.bindPhysical,
      ``Joint.Closure.IssuedRun.pairEntry, ``Joint.Closure.IssuedRun.pairInto_safe,
      ``Joint.Closure.IssuedRun.borrowedEntry, ``Joint.Closure.IssuedRun.commit,
      ``Joint.Closure.IssuedRun.physical, ``Joint.Closure.IssuedRun.live,
      ``Joint.Closure.Logical.simulation, ``Direct.preservation, ``evalRunsOn, ``afterUse,
      ``Yuta.Admission.Admit.generation, ``Direct.Output.generated, ``Generates.unique, ``Joint.Closure.generated,
      ``Joint.Closure.Realize.behavior, ``Joint.Closure.IssuedRun.uniqueEntry,
      ``Joint.Closure.IssuedRun.swap, ``CheckedEmission.generated_iff,
      ``CheckedEmission.interpreter_iff, ``Joint.Closure.Behavior.characterization] do
    auditAxioms root
    let deps ← dependencies env root
    if root == ``Yuta.Admission.Admit.generation then
      for required in [``Yuta.Admission.Admit.output, ``Direct.Output.generates_iff, ``Generates.unique] do
        unless deps.contains required do
          throwError "{root} bypasses {required}"
    if [``CheckedEmission.generated_iff, ``CheckedEmission.interpreter_iff].contains root then
      if deps.contains ``Yuta.Admission.Admit.output then
        throwError "{root} reconstructs an output instead of using the checked one"
      for required in [``Direct.issue_generated_iff, ``Yuta.Admission.WalkWith.Checked.realizes,
          ``Yuta.Admission.WalkWith.Checked.projects, ``Yuta.Admission.WalkWith.Checked.resolve_iff,
          ``Yuta.Admission.Walk.joint_iff, ``Yuta.Admission.Walk.exact_iff, ``Yuta.Admission.Good.judgment_iff,
          ``Direct.Output.generates_iff, ``Direct.Output.generated, ``Generates.unique] do
        unless deps.contains required do
          throwError "{root} bypasses {required}"
    if [``Joint.Closure.IssuedRun.physical, ``Joint.Closure.IssuedRun.linkedPhysical].contains root then
      for required in [``Joint.projectedRuns, ``Joint.accountRange, ``Joint.Closure.IssuedRun.physicalIn] do
        unless deps.contains required do
          throwError "{root} bypasses {required}"
    if [``Joint.Closure.IssuedRun.frameEntry, ``Joint.Closure.IssuedRun.bindPhysical].contains root then
      for required in [``Joint.Closure.IssuedRun.Suspended.extend, ``Surface.Machine.FrameFor.push,
          ``Joint.resultPermits, ``Joint.lastNext, ``Joint.RepOnFor.cons] do
        unless deps.contains required do
          throwError "{root} bypasses {required}"
    if root == ``Joint.Closure.IssuedRun.frameEntry then
      for required in [``Joint.Closure.IssuedRun.Suspended.move, ``IssuedMemory.partitionUse, ``Yuta.Admission.Admit.useSplit,
          ``Joint.remainingRoots.waiting_iff, ``Joint.Closure.IssuedRun.entrySimulation,
          ``Joint.Retains.onUses, ``Joint.Retains.right] do
        unless deps.contains required do
          throwError "{root} bypasses {required}"
    if [``Joint.Closure.IssuedRun.pairInto_safe, ``Joint.Closure.IssuedRun.bindPhysical].contains root then
      for required in [``Joint.Closure.IssuedRun.entrySimulation, ``Joint.Retains.onUses,
          ``Joint.HeapModel.place, ``Joint.Closure.IssuedRun.rebuild, ``IssuedMemory.Fits.rebuild,
          ``IssuedMemory.Fits.reissue, ``TailDPS.lastWrite] do
        unless deps.contains required do
          throwError "{root} bypasses {required}"
    for name in [``reference, ``evalWith, ``Joint.Closure.compile, ``Joint.Closure.preservation,
        ``Joint.Closure.live_emit, ``Joint.eval, ``Joint.Closure.Sim, ``Joint.Closure.IssuedRun.comparisonSlot_eq,
        ``Joint.Closure.IssuedRun.comparisonSlot,
        ``Joint.Closure.IssuedRun.linkOutput_ok, ``Joint.preserveAll, ``Code.layer, ``Emission.instructions, ``Emission.reify, ``Emission.model, ``Direct.Output.code,
        ``Direct.Output.correct, ``Joint.Closure.emit_eq] do
      if deps.contains name then
        throwError "{root} unexpectedly uses {name}"

-- Both evaluations must transport values and sequence heap updates through
-- the same relation, even when their closure bodies have different types.
run_cmd do
  let env ← getEnv
  for root in [``Joint.joint, ``Joint.Closure.Logical.simulation] do
    let deps ← dependencies env root
    for required in [``Joint.RepFor, ``Joint.ManyFor, ``Yuta.Paired, ``Yuta.Paired.mapM, ``Yuta.Paired.reverse,
        ``Joint.ManyFor.rename, ``Joint.ManyFor.move, ``Joint.HeapModel.Rel.mono,
        ``Joint.Simulates.bind, ``Joint.Simulates.ret, ``Joint.HeapModel.place, ``Joint.HeapModel.calls,
        ``Joint.Retains.one, ``Joint.Retains.many, ``Joint.HeapModel.application, ``Joint.HeapModel.arguments, ``Joint.HeapModel.feedReady, ``Joint.HeapModel.feedSim] do
      unless deps.contains required do
        throwError "{root} bypasses {required}"

-- Single-root transport is the singleton case of list transport.
run_cmd do
  let env ← getEnv
  for (one,many) in [(``Joint.RepFor.move,``Joint.ManyFor.move),
      (``Joint.RepFor.keep,``Joint.ManyFor.keep),(``Joint.Retains.one,``Joint.Retains.many)] do
    unless (← dependencies env one).contains many do
      throwError "{one} bypasses {many}"

-- Both public entries must use the same well-founded worker.
run_cmd do
  let env ← getEnv
  for root in [``Joint.Closure.run, ``Joint.Closure.executeIn] do
    auditAxioms root
    let deps ← dependencies env root
    for required in [``Joint.Driver.direct, ``Joint.Driver.stepArm, ``Joint.Driver.wellFounded] do
      unless deps.contains required do
        throwError "{root} bypasses {required}"

-- The actual continuation must use the emitted selector and the same
-- substitution and layout lemmas as the general argument simulation.
open Joint.Closure.IssuedRun.Route in
run_cmd do
  let root := ``Joint.Closure.IssuedRun.Route.advance
  auditAxioms root
  let deps ← dependencies (← getEnv) root
  for required in [``Chosen.path, ``Path.choose, ``advancePath, ``Supplied.sound,
      ``Joint.HeapModel.feedReady, ``Joint.layoutFrom] do
    unless deps.contains required do
      throwError "{root} bypasses {required}"

-- Local terms issue their own selector. Modules recover it from the
-- checked entry. Both must use the same ownership transfer.
open Joint.Closure.IssuedRun in
run_cmd do
  for root in [``Start.compile_ok, ``module_ok, ``sequenceClosed, ``chainOfBuilt] do
    auditAxioms root
    let deps ← dependencies (← getEnv) root
    unless deps.contains ``Chain.put do
      throwError "{root} bypasses the common substitution theorem"
    if root == ``chainOfBuilt || root == ``module_ok then
      for dep in [``Yuta.Admission.BuiltWith.rec, ``Yuta.Admission.Known.put] do
        unless deps.contains dep do
          throwError "{root} bypasses {dep}"
    if root == ``sequenceClosed then
      unless deps.contains ``moduleChain && deps.contains ``Start.finishChain do
        throwError "{root} does not extend the declaration prefix"
    unless deps.contains ``Route.advance do
      throwError "{root} bypasses Route.advance"
    if root == ``Start.compile_ok && !deps.contains ``Surface.Machine.Direct.Output.relays_eq then
      throwError "{root} bypasses the generated return selector"
