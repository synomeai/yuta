import Lean
import research.MemoryReuse.Fundamental
import research.MemoryReuse.LinkedOwnership
import research.MemoryReuse.LinkExamples
import research.MemoryReuse.PrivateReach
import research.MemoryReuse.Transfer
import research.MemoryReuse.TransferLimits
import research.MemoryReuse.Store
import research.MemoryReuse.InPlace
import research.MemoryReuse.ReuseLimits
import research.MemoryReuse.RecycleVM
import research.MemoryReuse.Overwrite
import research.MemoryReuse.FundamentalLimits
import research.MemoryReuse.FusedRun
import research.MemoryReuse.ReuseExample
import research.MemoryReuse.SizedStore
import research.MemoryReuse.SizedVM
import research.MemoryReuse.Renew
import research.MemoryReuse.Scan
import research.MemoryReuse.Detect
import research.MemoryReuse.GenericCases
import research.MemoryReuse.GeneralLimits
import research.MemoryReuse.AutoExamples
import research.MemoryReuse.Complete
import research.MemoryReuse.Components
import research.MemoryReuse.Miss
import research.MemoryReuse.TypedMiss
import research.MemoryReuse.CompleteCases

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List Name := [`research.MemoryReuse.Fundamental, `research.MemoryReuse.LinkedOwnership, `research.MemoryReuse.LinkExamples, `research.MemoryReuse.PrivateReach, `research.MemoryReuse.Transfer, `research.MemoryReuse.TransferLimits, `research.MemoryReuse.Store, `research.MemoryReuse.InPlace, `research.MemoryReuse.ReuseLimits, `research.MemoryReuse.RecycleVM, `research.MemoryReuse.Overwrite, `research.MemoryReuse.FundamentalLimits, `research.MemoryReuse.FusedRun, `research.MemoryReuse.ReuseExample, `research.MemoryReuse.SizedStore, `research.MemoryReuse.SizedVM, `research.MemoryReuse.Renew, `research.MemoryReuse.Scan, `research.MemoryReuse.Detect, `research.MemoryReuse.GenericCases, `research.MemoryReuse.GeneralLimits, `research.MemoryReuse.AutoExamples, `research.MemoryReuse.Complete, `research.MemoryReuse.Components, `research.MemoryReuse.Miss, `research.MemoryReuse.TypedMiss, `research.MemoryReuse.CompleteCases]
  let mut checked : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless targets.contains env.header.moduleNames[idx.toNat]! do continue
    if info.isUnsafe then continue
    let deps ← collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    checked := checked + 1
  if checked == 0 then throwError "no declarations audited"
  logInfo m!"Audited {checked} safe declarations across {targets.length} modules"
