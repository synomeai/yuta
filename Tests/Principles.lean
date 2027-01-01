import Lean
import Yuta.Kernel_Exchange
import Yuta.Kernel_Tables
import Yuta.Kernel_DataRenaming
import Yuta.Kernel_Walk
import Tests.SourceProof.Programs
import Yuta.Surface_Parts
import Yuta.Kernel_BasisChange
import Yuta.Kernel_Closure_Agreement
import Yuta.Surface_ContextExchange_Join
import Yuta.Surface_ContextExchange_Replay
import Yuta.Kernel_ObservationOrder
import Yuta.Kernel_Instances_Claims
import Yuta.Kernel_ComponentService
import Yuta.Kernel_RequiredInputs
import Yuta.Kernel_RequirementExchange
import Yuta.Kernel_ParallelAdmission
import Yuta.Kernel_ResourcePartition
import Yuta.Kernel_RequirementRefinement
import Yuta.Kernel_PolicyRefinement
import Yuta.Surface_PublicSame_Public
import Yuta.Kernel_ProgramTermination
import Yuta.Kernel_AdmissionPreservation

/-! 設計上の主張と、その証明の対応。

名前が変わるか、証明に `sorry` か新しい公理が入ると、このファイルのビルドが止まる。 -/
open Lean Elab Command

/-- `principle "7" "主張" a b` は、証明 `a`、`b` があり、標準の3つの公理だけを使うことを確かめる。 -/
elab "principle " num:str claim:str names:ident+ : command => do
  for n in names do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    for a in ← liftCoreM <| collectAxioms c do
      unless [``propext,``Classical.choice,``Quot.sound].contains a do
        throwErrorAt n "定理 {num.getString}({claim.getString}): {c} が公理 {a} を使う"

principle "1" "Acc(Γ ⊢ t : A) は決定可能。Γ に穴があってもよい"
  Yuta.Admission.termR
  Yuta.Admission.push_iff
  Yuta.Admission.dataR

principle "2" "簡約は合流し、型は共通の簡約先を除いて1つに決まる"
  Yuta.Metatheory.confluence
  Yuta.Typing.typeUnique

principle "3" "t →* t′ は型と複製の証拠を保ち、使用量は u′ ≼ u"
  Yuta.Typing.multiType
  Yuta.Admission.multiShown
  Yuta.Typing.multiUse
  Yuta.Admission.Built.safe

principle "4" "u′ ≼ u は、どの文脈でも費用の条件が保たれることと同値"
  Yuta.Decision.Total.within_iff_clients
  Yuta.Decision.Total.budgetTestsMissBranch

principle "5" "型の付く項は必ず止まる。穴がなければ値になり、⊥ の項はない"
  Yuta.Typing.strong
  Yuta.Admission.Built.canonical
  Yuta.Admission.Built.consistent
  Yuta.Metatheory.Termination.insufficient

principle "6" "Δ ⊢ t : ⊥ なら、Δ の穴を全部埋める部品はない"
  Yuta.Admission.Linked.conflict

principle "7" "穴を埋めても受理と使用量は変わらない。代入は合成で閉じる"
  Yuta.Admission.TermOK.fill
  Yuta.Admission.Built.fill
  Yuta.Admission.Admit.move
  Yuta.Admission.Moved.then
  Yuta.Metatheory.runRun
  Yuta.Admission.Admit.pays

principle "8" "受理された部品は、つないでも受理される"
  Yuta.Admission.linkAll
  Yuta.Admission.Linked.term
  Yuta.Admission.Built.beside
  Yuta.Admission.union

principle "8b" "Δ への2つの射は混ざらず、値は穴に入る値だけで決まる"
  Yuta.Admission.Instances.whole
  Yuta.Admission.Instances.keeps
  Yuta.Admission.Instances.apart
  Yuta.Admission.Instances.noMix
  Yuta.Admission.Instances.coherent
  Yuta.Admission.Instances.client
  Yuta.Admission.Instances.Witness.coherentCounter
  Yuta.Admission.Instances.Witness.clientCounter

principle "9" "P(x;y) = P(x);y は、P が1つの射との合成であることと同値"
  Yuta.Decision.Wiring.characterize

principle "10" "全操作が R を保てば、(σ₁*t, σ₂*t) ∈ ⟦A⟧ᴿ。一階の答えは一致する"
  Yuta.Admission.Many.abstraction
  Yuta.Admission.Many.interchange
  Yuta.Admission.Many.modules
  Yuta.Admission.Many.simulation

principle "11" "線形資源の割り当て c を固定すれば、埋め方は穴ごとの直積"
  Yuta.Decision.Parallel.merge
  Yuta.Decision.Parallel.allocated
  Yuta.Decision.Parallel.touched
  Yuta.Decision.Parallel.pairsFit

principle "12" "独立に選べる欄への最も細かい分割が、一意にある"
  Yuta.Decision.Partition.finest
  Yuta.Decision.Partition.assemble

principle "13" "a を満たす実装が全部 b を満たすことを、a と b だけで判定する式"
  BasisChange.reuseIff
  BasisChange.trans

principle "13b" "s ≈ t は、観測と1歩を保つ最大の関係。正確な表現は、≈ でない状態を区別する。観測か操作を足しても、≈ は粗くならない"
  Yuta.Foundation.stable
  Yuta.Foundation.classes
  Yuta.Foundation.saved
  Yuta.Foundation.enough
  Yuta.Foundation.lower
  Yuta.Foundation.irreducible
  Yuta.Foundation.PublicSame.same
  Yuta.Foundation.Shows.finer
  Yuta.Foundation.timed.shows
  Yuta.Foundation.timed.strict
  Yuta.Foundation.act.strict

principle "14" "応答が一意で、必ず答えるなら、同じ仕様の実装は同じ動作をする"
  PolicyRefinement.exchange
  Yuta.Decision.Refinement.sharedSpecOnly

principle "15" "状態を複製できる利用者かどうかで、交換の基準が変わる"
  Yuta.Decision.Refinement.linearClients
  Yuta.Decision.Refinement.copyingClients
  Yuta.Decision.Refinement.copyingMatters

principle "16" "文脈による同値は、合成で保たれる最大の関係"
  Yuta.Decision.Exchange.equiv
  Yuta.Decision.Exchange.both
  Yuta.Decision.Exchange.largestStable
  Yuta.Decision.Exchange.Pair.hidden

principle "17" "シミュレーションは合成できる"
  PolicyRefinement.Sim.compose
  Yuta.Decision.Refinement.agreeNotTransitive

principle "18" "対応する全部の状態で t ⊑ s なら、移行は履歴を増やさない"
  Yuta.Decision.Refinement.unseen_iff
  Yuta.Decision.Refinement.Unseen.twice
  Yuta.Decision.Refinement.Fresh.notTwice

principle "18b" "移行が存在するのは、s₀ ≈ t₀ かつ ∀s ∃t. s ≈ t のとき"
  Yuta.Foundation.PublicSame.possible
  Yuta.Foundation.PublicSame.fixed
  Yuta.Foundation.PublicSame.reachable

principle "18c" "操作が2つの状態を取ると、組ごとに合っても一様な移行がない"
  Yuta.ContextExchange.Join.gap
  Yuta.ContextExchange.Join.noLargest
  Yuta.ContextExchange.universal
  Yuta.ContextExchange.every

principle "19" "復旧できるのは、途中の保存内容が状態を区別するとき"
  Yuta.Decision.Refinement.recoverable

principle "20" "有限直積では必要な欄の全体が最小の十分集合になる"
  Yuta.Decision.Dependence.needed_iff
  Yuta.Decision.Dependence.leastSupport
  Yuta.Decision.Dependence.support_of_path
  Yuta.Decision.Dependence.exactSupport
  Yuta.Decision.Dependence.coupled

principle "20b" "μ(F ∪ C) = μF は C ⊆ μF と同値"
  Yuta.Closure.redundant
  Yuta.Closure.laterLayer
  Yuta.Closure.exactAll
  Yuta.Closure.acceptance
  Yuta.ContextExchange.Replay.exactCache
  Yuta.ContextExchange.Replay.retained
  Yuta.ContextExchange.Replay.kernel
  Yuta.ContextExchange.Replay.circular

principle "変換" "判定できる前提の下で、⟦e⟧ は e の値を表す"
  Surface.Reread.Program.right
  Surface.Reread.Program.join
