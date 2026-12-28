import Yuta.Kernel.Memory.Connect
import Yuta.Kernel.Memory.Checked

namespace Yuta.Memory
open UK2 UK3 Model OneContext

theorem runDone (n : Nat) (h : Heap) (v : Value) : run n (.done h v) = .done h v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem single {p : Program} {op k o} (share : Nat → Prop)
    (entry : p.entry = [op]) (build : Build op k []) (shape : Shape p o k)
    (empty : o.slots = []) : Realizes share p [o] (.ptr 0) := by
  cases p with
  | mk ops bs =>
  change ops = _ at entry
  subst ops
  have link : Linked ⟨[op],bs⟩ [o] [some ⟨k,[],none⟩] := by
    intro i b e
    cases i <;> simp [cell] at e
    subst b
    exact ⟨o,rfl,shape,empty.symm⟩
  refine ⟨[(k,[])],.cons (.new (xs := []) (args := []) build rfl (by simp)) .nil,?_⟩
  intro n
  cases n with
  | zero =>
    change Linked _ _ [] ∧ Permitted _ (.active _)
    simp [Linked,cell,Permitted]
  | succ n =>
    have first : step (init ⟨[op],bs⟩) = .active {blocks := bs, code := [], heap := [some ⟨k,[],none⟩], stack := [⟨linear,.ptr 0⟩]} := by cases build <;> rfl
    simp only [run,first]
    cases n with
    | zero =>
      refine ⟨link,?_,?_⟩
      · simp [linear,reuse]
      · intro i b e
        cases i <;> simp [cell] at e
        subst b
        simp [vals]
    | succ n =>
      change Linked _ _ (heapOf (run n (.done [some ⟨k,[],none⟩] (.ptr 0)))) ∧
        Permitted _ (run n (.done [some ⟨k,[],none⟩] (.ptr 0)))
      rw [runDone]
      exact ⟨link,trivial⟩

theorem lambdaCode {k m A src body} (share : Nat → Prop) :
    Realizes share (Tree.fn k m A src body).lower.program [.fn k m A src body []] (.ptr 0) := by
  let out := (body.lower.code (Frag.extend [m] [])).run []
  apply single (op := .closure m out.2.length []) share rfl .closure _ rfl
  apply Shape.fn
  refine ⟨[],rfl,Nat.zero_le _,?_,?_⟩
  · intro j _ lt
    exact List.getElem?_append_left lt
  · change (out.2 ++ [out.1 ++ Frag.cleanup (0 + if m.live then 1 else 0)])[out.2.length]? = _
    simp [out]; rfl

theorem lambdaBack {k m A src body share w v}
    (ev : Eval share [] [] (.fn k m A src body) w [] v) :
    Realizes share (Tree.fn k m A src body).lower.program w v := by
  cases ev with
  | fn g => cases g; exact lambdaCode share

variable {D : Fams} {is : List Item} {t a : Expr} {u : Uses}

theorem checkedNormal (T : Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) (nf : Compute.settled ((scope is).at_ t) = true) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p ∧
      (∀ n e, run n (init p) ≠ .failed e) ∧
      (∀ n h v, run n (init p) = .done h v → ∀ i,
        (∃ box, cell h i = some box) ↔ Reach h [v] i) := by
  obtain ⟨p,gen⟩ := compiled T b full ok
  exact ⟨p,gen,checkedSafe T b full ok nf gen,fun _ _ _ => checkedNoLeaks T b full ok nf gen⟩

theorem singletonTyped {s o x A} (desc : Describes s (fun _ => x) o x)
    (j : Param.Types s [] x A) : TypedWorld s [o] (fun _ => x) (fun _ => A) := by
  intro i c e
  cases i <;> simp at e
  subst c
  exact ⟨desc,j⟩

theorem lambdaFront {s k m A src body T}
    (tree : TreeOf s (.lam k m A src) (.fn k m A src body))
    (j : Param.Types s [] (.lam k m A src) T) :
    Eval (shareAt s (fun _ => T)) [] [] (.fn k m A src body)
      [.fn k m A src body []] [] (.ptr 0) ∧
    TypedWorld s [.fn k m A src body []] (fun _ => .lam k m A src) (fun _ => T) := by
  refine ⟨.fn .nil (by simp [Grant,Object.slots]),singletonTyped ?_ j⟩
  have upId : UK3.up Expr.var = Expr.var := by funext i; cases i <;> simp [UK3.up,lift,mapVars,Nat.add_comm]
  have d := Describes.fn (terms := fun _ => Expr.lam k m A src)
    (caps := []) (σ := Expr.var) tree rfl (by simp) (by simp)
  simpa only [upId,idRun,id] using d

theorem checkedLambda (tab : Tabled D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) {k m A src}
    (form : (scope is).at_ t = .lam k m A src) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p ∧ Guarantees D.sig ((scope is).at_ t) p := by
  obtain ⟨r,tr⟩ := treeExists tab b full ok
  have j := (b.safe tab.table.2 ok .refl).1
  rw [wholeCtx full,form] at j
  rw [form] at tr
  unfold TreeOf at tr
  cases tr with
  | lam z =>
    obtain ⟨ev,tw⟩ := lambdaFront (.lam z) j
    exact certify (form.symm ▸ TreeAt.lam z) ev tw .address (form.symm ▸ Star.refl)
      (lambdaBack ev) tab b full ok

end Yuta.Memory
