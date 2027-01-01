import Lean
import Yuta.Ownership_MemoryReuse_Fundamental
import Yuta.Ownership_MemoryReuse_LinkedOwnership
import Tests.MemoryReuse_LinkExamples
import Yuta.Ownership_MemoryReuse_Transfer
import Yuta.Ownership_MemoryReuse_TransferLimits
import Yuta.Ownership_MemoryReuse_Store
import Yuta.Ownership_MemoryReuse_InPlace
import Yuta.Ownership_MemoryReuse_ReuseLimits
import Yuta.Ownership_MemoryReuse_RecycleVM
import Yuta.Ownership_MemoryReuse_Overwrite
import Yuta.Ownership_MemoryReuse_FundamentalLimits
import Tests.MemoryReuse_ReuseExample
import Yuta.Ownership_MemoryReuse_SizedStore
import Yuta.Ownership_MemoryReuse_Renew
import Yuta.Ownership_MemoryReuse_Scan
import Yuta.Ownership_MemoryReuse_Detect
import Tests.MemoryReuse_GenericCases
import Yuta.Ownership_MemoryReuse_GeneralLimits
import Tests.MemoryReuse_AutoExamples
import Yuta.Ownership_MemoryReuse_Complete
import Yuta.Ownership_MemoryReuse_Miss
import Tests.MemoryReuse_TypedMiss
import Tests.MemoryReuse_CompleteCases

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List Name := [`Yuta.Ownership_MemoryReuse_Fundamental, `Yuta.Ownership_MemoryReuse_LinkedOwnership, `Tests.MemoryReuse_LinkExamples, `Yuta.Ownership_MemoryReuse_Transfer, `Yuta.Ownership_MemoryReuse_TransferLimits, `Yuta.Ownership_MemoryReuse_Store, `Yuta.Ownership_MemoryReuse_InPlace, `Yuta.Ownership_MemoryReuse_ReuseLimits, `Yuta.Ownership_MemoryReuse_RecycleVM, `Yuta.Ownership_MemoryReuse_Overwrite, `Yuta.Ownership_MemoryReuse_FundamentalLimits, `Tests.MemoryReuse_ReuseExample, `Yuta.Ownership_MemoryReuse_SizedStore, `Yuta.Ownership_MemoryReuse_Renew, `Yuta.Ownership_MemoryReuse_Scan, `Yuta.Ownership_MemoryReuse_Detect, `Tests.MemoryReuse_GenericCases, `Yuta.Ownership_MemoryReuse_GeneralLimits, `Tests.MemoryReuse_AutoExamples, `Yuta.Ownership_MemoryReuse_Complete, `Yuta.Ownership_MemoryReuse_Miss, `Tests.MemoryReuse_TypedMiss, `Tests.MemoryReuse_CompleteCases]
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
