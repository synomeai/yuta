import Lean
import Yuta.Kernel.OneContext.Exchange
import Yuta.Kernel.OneContext.Tables
import Yuta.Kernel.OneContext.Data
import Yuta.Kernel.OneContext.Walk
import Tests.SourceProof.Programs
import Yuta.Surface.Parts
import research.ExchangeBasisChange
import research.PrinciplesClosureAgreement
import research.ExchangeContextJoin
import research.ExchangeContextReplay
import research.PrinciplesRulesObserve
import research.HolesInstancesClaims
import research.ExchangeComponent
import research.ExchangeDependence
import research.ExchangeWires
import research.HolesParallel
import research.ExchangePartition
import research.ExchangeRefinement
import research.ExchangePolicyRefinement
import research.ExchangePublicSame
import research.ExecutionFirstOrderTermination
import research.CheckerTotalPreservation

/-! `docs/principles.md` の定理と、その証明の対応。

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
  OneContext.termR
  OneContext.push_iff
  OneContext.dataR

principle "2" "簡約は合流し、型は共通の簡約先を除いて1つに決まる"
  UK3.confluence
  Param.typeUnique

principle "3" "t →* t′ は型と複製の証拠を保ち、使用量は u′ ≼ u"
  Param.multiType
  OneContext.multiShown
  Param.multiUse
  OneContext.Built.safe

principle "4" "u′ ≼ u は、どの文脈でも費用の条件が保たれることと同値"
  M1.Total.within_iff_clients
  M1.Total.budgetTestsMissBranch

principle "5" "型の付く項は必ず止まる。穴がなければ値になり、⊥ の項はない"
  Param.strong
  OneContext.Built.canonical
  OneContext.Built.consistent
  UK3.Termination.insufficient

principle "6" "Δ ⊢ t : ⊥ なら、Δ の穴を全部埋める部品はない"
  OneContext.Linked.conflict

principle "7" "穴を埋めても受理と使用量は変わらない。代入は合成で閉じる"
  OneContext.TermOK.fill
  OneContext.Built.fill
  OneContext.Admit.move
  OneContext.Moved.then
  UK3.runRun
  OneContext.Admit.pays

principle "8" "受理された部品は、つないでも受理される"
  OneContext.linkAll
  OneContext.Linked.term
  OneContext.Built.beside
  OneContext.union

principle "8b" "Δ への2つの射は混ざらず、値は穴に入る値だけで決まる"
  OneContext.Instances.whole
  OneContext.Instances.keeps
  OneContext.Instances.apart
  OneContext.Instances.noMix
  OneContext.Instances.coherent
  OneContext.Instances.client
  OneContext.Instances.Witness.coherentCounter
  OneContext.Instances.Witness.clientCounter

principle "9" "P(x;y) = P(x);y は、P が1つの射との合成であることと同値"
  M1.Wiring.characterize

principle "10" "全操作が R を保てば、(σ₁*t, σ₂*t) ∈ ⟦A⟧ᴿ。一階の答えは一致する"
  OneContext.Many.abstraction
  OneContext.Many.interchange
  OneContext.Many.modules
  OneContext.Many.simulation

principle "11" "線形資源の割り当て c を固定すれば、埋め方は穴ごとの直積"
  M1.Parallel.merge
  M1.Parallel.allocated
  M1.Parallel.touched
  M1.Parallel.pairsFit

principle "12" "独立に選べる欄への最も細かい分割が、一意にある"
  M1.Partition.finest
  M1.Partition.assemble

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
  M1.Refinement.sharedSpecOnly

principle "15" "状態を複製できる利用者かどうかで、交換の基準が変わる"
  M1.Refinement.linearClients
  M1.Refinement.copyingClients
  M1.Refinement.copyingMatters

principle "16" "文脈による同値は、合成で保たれる最大の関係"
  M1.Exchange.equiv
  M1.Exchange.both
  M1.Exchange.largestStable
  M1.Exchange.Pair.hidden

principle "17" "シミュレーションは合成できる"
  PolicyRefinement.Sim.compose
  M1.Refinement.agreeNotTransitive

principle "18" "対応する全部の状態で t ⊑ s なら、移行は履歴を増やさない"
  M1.Refinement.Safe.unseen
  M1.Refinement.Safe.twice
  M1.Refinement.Fresh.notTwice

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
  M1.Refinement.recoverable

principle "20" "Enough(K) は、必要な欄が全部 K に入ることと同値"
  M1.Dependence.exactSupport
  M1.Dependence.coupled

principle "20b" "μ(F ∪ C) = μF は C ⊆ μF と同値"
  Yuta.Closure.exactAll
  Yuta.Closure.acceptance
  Yuta.ContextExchange.Replay.exactCache
  Yuta.ContextExchange.Replay.retained
  Yuta.ContextExchange.Replay.kernel
  Yuta.ContextExchange.Replay.circular

principle "変換" "判定できる前提の下で、⟦e⟧ は e の値を表す"
  Surface.Reread.Program.right
  Surface.Reread.Program.join
