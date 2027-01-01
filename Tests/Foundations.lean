import Lean
import Yuta.Kernel_Dependencies
import Yuta.Kernel_Noninterference
import Yuta.Kernel_Walk

/-!
# yuta の数学的基盤

このファイルは検査対象の索引。各宣言に移動すると原典を読める。
`lake env lean Tests/Foundations.lean` で現在の定理の型と主要な結論の所在を確認する。
ここから処理系へは何もインポートしない。
-/

/-! ## 1. 文脈と代入

Ctx は型を付ける変数の列。Scope は書いた名前と代入先の変数を区別する。
Column は大域名とその本体を解決する。Known は実行時の検索表と正しさの証拠を持つ。
-/
#check Yuta.Term.Ctx
#check Yuta.Typing.Formed
#check Yuta.Metatheory.Ren.shift
#check Yuta.Metatheory.ImageAt
#check Yuta.Metatheory.ContextMap.bind
#check Yuta.Metatheory.ContextMap.empty
#check Yuta.Metatheory.Ren.images
#check Yuta.Metatheory.ImageAt.bind
#check Yuta.Typing.Maps
#check Yuta.Typing.actsOn
#check Yuta.Typing.transport
#check Yuta.Typing.substitution
#check Yuta.Typing.weaken
#check Yuta.Typing.substitutionOn
#check Yuta.Metatheory.BranchPrefix.more
#check Yuta.Metatheory.BranchPrefix.ihType
#check Yuta.Metatheory.caseOfArm
#check Yuta.Metatheory.Policy.next
#check Yuta.Metatheory.Policy.insertion
#check Yuta.Metatheory.Policy.replace
#check Yuta.Typing.weakenUse
#check Yuta.Typing.spendSub
#check Yuta.Typing.Moves.fam
#check Yuta.Typing.Links.row
#check Yuta.Typing.Links.join

/-! ### 型を含めた文脈の縮小

shrink_min は残す個数の下界。required_iff は元の位置ごとの必要十分条件。
TermOK.select は名前と使用量を同時に改名する。projectCtx_ok は配置後の型判断を保つ。
-/
#check Yuta.Typing.shrinkCtx
#check Yuta.Typing.renameOn
#check Yuta.Typing.shrink_ren
#check Yuta.Typing.shrink_formed
#check Yuta.Typing.strengthen
#check Yuta.Typing.shrink_min
#check Yuta.Typing.Column
#check Yuta.Admission.Scope
#check Yuta.Admission.Scope.bind
#check Yuta.Admission.Scope.put
#check Yuta.Admission.Scope.at_
#check Yuta.Admission.Known
#check Yuta.Admission.Admit.retype
#check Yuta.Admission.Scope.select
#check Yuta.Admission.TermOK.select
#check Yuta.Admission.CheckedTerm.strengthen
#check Yuta.Typing.Covers
#check Yuta.Minimality.context
#check Yuta.Typing.dependencies_iff
#check Yuta.Typing.dependencies_mono
#check Yuta.Typing.dependencies_union
#check Yuta.Typing.dependencies_sublist
#check Yuta.Typing.projection_eq
#check Yuta.Admission.CheckedTerm.required_iff
#check Yuta.Admission.CheckedTerm.projectCtx_ok

-- x : A, unused : Type, A : Type の順に新しい。x の型だけが A を要求する。
example : Yuta.Typing.dependencies [⟨.index, .var 1⟩, ⟨.index, .univ 0⟩, ⟨.index, .univ 0⟩]
    (Yuta.Metatheory.footprint (.var 0)) = [0, 2] := by rfl

/-! ## 2. 型・由来・使用量

三つの判断の定義元は Derivation。Origin は最外の変換を除いた判断。
Types は配置後の式を、Admit は元の式と指定された需要を扱う。
-/
#check Yuta.Typing.Derivation
#check Yuta.Typing.Origin
#check Yuta.Typing.TypesWith.iff_shape
#check Yuta.Metatheory.exposePair_run
#check Yuta.Metatheory.ContextMap.expose
#check Yuta.Decision.Total.exactJoin
#check Yuta.Typing.Types
#check Yuta.Typing.has_iff_origin
#check Yuta.Typing.exactTarget
#check Yuta.Admission.Admit
#check Yuta.Admission.Judgment
#check Yuta.Admission.TermOK

/-! ## 3. コピー可能性と使用量の制約

Asks は束縛子、Gives は引数に課す条件。Budget は文脈内の全変数が
モードの上下限を満たすこと。Upper へ射影すると下限は失われる。
-/
#check Yuta.Admission.Copyable
#check Yuta.Admission.Asks
#check Yuta.Admission.Gives
#check Yuta.Admission.copiesNF
#check YutaUsage.Fits
#check Yuta.Typing.Budget
#check Yuta.Typing.Budget.iff_fin
#check Yuta.Metatheory.Within
#check Yuta.Metatheory.Usage.Small.le
#check Yuta.Metatheory.within_iff_padding
#check Yuta.Metatheory.pays_iff_within
#check Yuta.Metatheory.Additive.within
#check Yuta.Metatheory.Additive.budget_iff
#check Yuta.Metatheory.Linear.once
#check Yuta.Metatheory.Linear.arms

-- 分岐ごとの証明を渡さずに、任意の分岐族の料金を移せる。
section
open Yuta.Term Yuta.Metatheory
example (F : Uses → Uses)
    (add : ∀ u v, F (plus u v) = plus (F u) (F v))
    (scale : ∀ a u, F (times a u) = times a (F u))
    {J : Type} {ms : J → List YutaUsage.Grant} {b k} (h : Settles ms b k) :
    Settles ms (fun j => F (b j)) (F k) :=
  Linear.arms ⟨add,scale⟩ h

-- 予算保存にスカラー倍の保存は要らない。空の枠の外にも使用量は残る。
example {F : Uses → Uses} (a : Additive F) (g h : Ctx)
    (test : InBudget h (F (ceiling g))) (u) (ok : InBudget g u) :
    InBudget h (F u) := (a.budget_iff g h).mpr test u ok

-- 枠外をゼロで埋めてしまうと、恒等写像でさえ誤って安全と判定する。
example : ∃ h : Ctx, InBudget h zero ∧
    ¬ (∀ u, InBudget [] u → InBudget h (id u)) := by
  refine ⟨[Binder.index (.univ 0)],?_,?_⟩
  · intro i
    have : i = ⟨0,by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    intro c
    match c with | 0 | 1 => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · intro safe
    have bad := safe (delta 0) (fun i => i.elim0) ⟨0,by decide⟩ 0
    exact (by decide : ¬ 1 ≤ 0) bad.2
end
#check Yuta.Metatheory.Usage.fits
#check Yuta.Metatheory.Usage.Upper
#check Yuta.Typing.Budget.upper
#check Yuta.Typing.Budget.within

section
variable (g : Yuta.Term.Ctx) (u : Yuta.Term.Uses)
#synth Decidable (Yuta.Typing.Budget g u)

-- 検査結果を有限添字で読む。実装が変わっても両向きに一致する。
example : decide (Yuta.Typing.Budget g u) = true ↔
    ∀ i : Fin g.length, YutaUsage.Fits (g.get i).mode (u i.val) :=
  decide_eq_true_iff.trans Yuta.Typing.Budget.iff_fin
end

-- 線形変数を一度も使わないと上限には収まるが下限に届かない。
example : let g : Yuta.Term.Ctx := [⟨.linear, .univ 0⟩]
    Yuta.Metatheory.Usage.Upper g Yuta.Metatheory.zero ∧ ¬ Yuta.Typing.Budget g Yuta.Metatheory.zero := by
  intro g
  refine ⟨fun _ _ _ => Nat.zero_le _, ?_⟩
  exact fun h => (by decide : ¬ YutaUsage.Fits (.linear) 0) (h 0 _ rfl)

/-! ## 4. 保存則からの特殊化

Admit.preservation は移送・コピーの証拠・使用量の上界を同時に与える。
Built.safe は宣言列が与える代入と予算を使って簡約後の項に適用する。
-/
#check Yuta.Admission.Admit.preservation
#check Yuta.Admission.Admit.move
#check Yuta.Admission.Admit.shown
#check Yuta.Admission.Admit.pays
#check Yuta.Admission.Judgment.place
#check Yuta.Admission.Built.bounds
#check Yuta.Admission.Built.safe
#check Yuta.Admission.TermOK.fill

/-! ## 5. 実行可能な判断

Via は表現と規則の双方向の対応。Real は恒等写像による特殊化。
再帰結果の一意性と、二つの検査の一致に必要な前提を区別する。
-/
#check Yuta.Decision.Total.Via
#check Yuta.Decision.Total.Real
#check Yuta.Decision.Total.Via.nonempty_iff
#check Yuta.Decision.Total.Real.nonempty_iff
#check Yuta.Decision.Total.Via.none_iff
#check Yuta.Admission.WalkWith.descend.derives_iff
#check Yuta.Admission.WalkWith.descend.correct
#check Yuta.Typing.Column.derives_iff
#check Yuta.Typing.derivedTypes_eq
#check Yuta.Admission.WalkWith.graph_iff
#check Yuta.Admission.WalkWith.derivedJudgment_iff
#check Yuta.Typing.Accounting.joint
#check Yuta.Typing.Column.demand_run
#check Yuta.Admission.WalkWith.descend.unique
#check Yuta.Typing.Column.check_unique
#check Yuta.Admission.Walk.exact_iff
#check Yuta.Admission.WalkWith.projectDemand_inferType
#check Yuta.Admission.WalkWith.Checked.realizes
#check Yuta.Admission.sharedWalk_eq

/-! ## 6. 消去と実行需要

配置や引数の評価判定が変わる境界は Tests/OneContext/ErasureBoundary.lean で検査する。
-/
#check Surface.Machine.SameRuntime.generated
#check Surface.Machine.Emits.layout_iff
#check Surface.Machine.Stable.checked
#check Surface.Machine.needsOperand_iff
#check Surface.Machine.Execution.betaWithBill_sound

-- 所在は Lean の環境から読み取る。未証明の補題への間接依存も検出する。
open Lean in
run_cmd do
  let env ← getEnv
  for n in [``Yuta.Metatheory.ImageAt.bind, ``Yuta.Metatheory.Ren.images,
            ``Yuta.Typing.TypesWith.iff_shape, ``Yuta.Metatheory.ContextMap.expose,
            ``Yuta.Metatheory.exposePair_run, ``Yuta.Decision.Total.exactJoin,
            ``Yuta.Metatheory.BranchPrefix.more, ``Yuta.Metatheory.BranchPrefix.ihType,
            ``Yuta.Metatheory.caseOfArm, ``Yuta.Metatheory.Policy.next,
            ``Yuta.Metatheory.Policy.insertion, ``Yuta.Metatheory.Policy.replace,
            ``Yuta.Typing.Moves.fam, ``Yuta.Typing.Carries.spends, ``Yuta.Typing.spendSub,
            ``Yuta.Typing.actsOn, ``Yuta.Typing.transport,
            ``Yuta.Typing.substitutionOn, ``Yuta.Typing.weaken, ``Yuta.Typing.dependencies_union,
            ``Yuta.Typing.shrink_ren, ``Yuta.Typing.strengthen, ``Yuta.Minimality.context,
            ``Yuta.Typing.projection_eq, ``Yuta.Typing.substitution, ``Yuta.Typing.shrink_min, ``Yuta.Admission.CheckedTerm.strengthen,
            ``Yuta.Admission.CheckedTerm.required_iff, ``Yuta.Admission.CheckedTerm.projectCtx_ok,
            ``Surface.Machine.Stable.checked, ``Surface.Machine.Execution.betaWithBill_sound,
            ``Yuta.Admission.Admit.preservation,
            ``Yuta.Metatheory.Additive.budget_iff, ``Yuta.Typing.Budget.within, ``Yuta.Admission.Built.safe, ``Yuta.Admission.TermOK.fill,
            ``Yuta.Admission.WalkWith.projectDemand_inferType, ``Yuta.Admission.WalkWith.Checked.realizes] do
    let some i := env.getModuleIdxFor? n | throwError "missing module for {n}"
    let axioms ← collectAxioms n
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    logInfo m!"{n}  ←  {env.header.moduleNames[i.toNat]!}"
