import Lean
import Fundamental
import LinkedOwnership
import LinkExamples
import PrivateReach
import Transfer
import TransferLimits
import Store
import InPlace
import ReuseLimits
import RecycleVM
import Overwrite
import FundamentalLimits
import FusedRun
import ReuseExample
import SizedStore
import SizedVM
import Renew
import Scan
import Detect
import GenericCases
import GeneralLimits
import AutoExamples
import Complete
import Components
import Miss
import TypedMiss
import CompleteCases

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List Name := [`Fundamental, `LinkedOwnership, `LinkExamples, `PrivateReach, `Transfer, `TransferLimits, `Store, `InPlace, `ReuseLimits, `RecycleVM, `Overwrite, `FundamentalLimits, `FusedRun, `ReuseExample, `SizedStore, `SizedVM, `Renew, `Scan, `Detect, `GenericCases, `GeneralLimits, `AutoExamples, `Complete, `Components, `Miss, `TypedMiss, `CompleteCases]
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
