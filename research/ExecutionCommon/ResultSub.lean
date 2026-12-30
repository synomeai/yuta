import DirectAfter

namespace ResultSub
open UK2 UK3 OneContext Yuta.Memory BindingFlow
open UK3.Usage (replaceTop replaceLinear)
open ReadSub (both)

-- Boolean support of the live component. All graded calculations below
-- are specifications only. We do not encode shell information in ghost uses.
def present : YutaUsage.Q → Bool
  | .none => false
  | _ => true

def supp (u : Uses) : ReadSub.Mask := fun i => present ((u i).get 1)
def unitUses (m : ReadSub.Mask) : Uses := fun i => if m i then 1 else 0

@[simp] theorem sectionSupp (m) : supp (unitUses m) = m := by
  funext i
  unfold supp unitUses
  cases m i <;> rfl

theorem add (u v : Uses) : supp (plus u v) = both (supp u) (supp v) := by
  funext i
  change present ((u i).get 1 + (v i).get 1) = (present ((u i).get 1) || present ((v i).get 1))
  cases (u i).get 1 <;> cases (v i).get 1 <;> rfl

theorem push (x : YutaUsage.D) (u : Uses) :
    supp (UK3.push x u) = underResult (present (x.get 1)) (supp u) := by
  funext i
  cases i <;> rfl

theorem subst (w u : Uses) : supp (replaceTop w u) =
    fun i => (supp u 0 && supp w i) || supp u (i+1) := by
  funext i
  change present ((u 0).get 1 * (w i).get 1 + (u (i+1)).get 1) =
    ((present ((u 0).get 1) && present ((w i).get 1)) || present ((u (i+1)).get 1))
  cases (u 0).get 1 <;> cases (w i).get 1 <;> cases (u (i+1)).get 1 <;> rfl

-- Any graded representative gives the same substitution, even after reuse.
theorem specialize {T} (q : Returned T) (w u : Uses) (h : supp u = q.support true) :
    supp (replaceTop w u) = fun i => (q.fresh && supp w i) || q.ask true i := by
  rw [subst,h]

theorem merge (w u v : Uses) :
    supp (replaceTop w (plus u v)) = both (supp (replaceTop w v)) (supp (replaceTop w u)) := by
  rw [(replaceLinear w).add,add]
  funext i
  exact Bool.or_comm _ _

theorem reuse (w u : Uses) :
    supp (replaceTop w (plus u u)) = supp (replaceTop w u) := by
  rw [merge]
  funext i
  exact Bool.or_self _

theorem put {D : Fams} {S : Scope} {F : Uses → Uses} {b : Binder} {x w}
    (ok : Param.Ready D.sig) (p : OneContext.Pays D S F)
    (ty : Param.Types D.sig S.ctx x b.ty)
    (paid : b.mode.consumes = true → Param.Spends (Param.flat D.sig) S.ctx x w)
    (hi : Usage.Upper (Param.frame D.sig S.ctx) (times b.mode.weight w)) :
    OneContext.Pays D (S.put b.mode x) (replaceTop w ∘ extend F) ∧
    (∀ t, UK2.subst [x] (UK3.run (up S.sub) t) = UK3.run (S.put b.mode x).sub t) ∧
    ∀ {T} (q : Returned T), supp ((replaceTop w ∘ extend F) (unitUses (q.support true))) =
      fun i => (q.fresh && supp w i) || supp (F (unitUses (q.ask true))) i := by
  refine ⟨p.put ok ty paid hi,UK3.Compute.beta S.sub x,?_⟩
  intro T q
  rw [Function.comp_apply,subst]
  have h := congrFun (sectionSupp (q.support true)) 0
  change (fun i => (supp (unitUses (q.support true)) 0 && supp w i) ||
    supp (F (unitUses (q.ask true))) i) = _
  rw [h]

-- Each result dependency is paid for by an actual input read.
private def bounded (n : ReadSub.Need) :=
  ∀ b i, n.ask b i = true → n.use i = true

private theorem union {a b c d : ReadSub.Mask}
    (l : ∀ i, a i = true → b i = true) (r : ∀ i, c i = true → d i = true) :
    ∀ i, both a c i = true → both b d i = true := by
  intro i
  simp only [both,Bool.or_eq_true]
  exact Or.imp (l i) (r i)

open ReadSub (need args)
theorem reads (t : Tree) : bounded (need t) := by
  induction t using Tree.rec
    (motive_2 := fun xs => bounded (args xs))
    (motive_3 := fun _ => True) with
  | var => intro b i h; exact (Bool.and_eq_true _ _ |>.mp h).2
  | imm | nil | fn => exact fun _ _ h => h
  | pair _ _ _ ih | node _ _ _ _ ih => exact fun _ => ih true
  | cons _ _ l r => exact fun _ => union (l true) (r true)
  | call _ _ l r => exact fun _ => union (l false) (r true)
  | split _ _ _ t l r =>
    exact fun _ => union (l false) (c := ReadSub.bind ((need t).ask true) 2)
      (d := ReadSub.bind (need t).use 2) (fun i => r true (i+2))
  | dispatch _ _ bs l _ =>
    exact fun _ => union (l false)
      (c := ReadSub.arms bs) (d := ReadSub.arms bs) (fun _ h => h)
  | _ => intros; trivial

theorem paid {s g t tr u} (c : UnifiedRelease.Source s g t)
    (p : Yuta.Memory.Paid (Param.flat s) g t tr u) (b : Bool) (i : Nat)
    (h : (UnifiedRelease.emit c).ask b i = true) : (u i).get 1 ≠ 0 := by
  change (UnifiedRelease.emit c).rights.ask b i = true at h
  rw [(UnifiedRelease.outputs c p).1] at h
  have r := reads tr b i h
  rw [ReadSub.usage] at r
  intro e
  exact Bool.noConfusion (r.symm.trans ((p.tracks i).1 e))

-- Replace the head variable by the producer's row. Reserve position 0
-- in the remaining context for its shell, so older aliases cannot collide.
theorem retained (x q : Produced) :
    supp (replaceTop (unitUses (x.support true))
      (extend UK3.insert (unitUses (q.ask true)))) 0 =
      (q.ask true 0 && x.fresh) := by
  rw [subst]
  change ((supp (unitUses (q.ask true)) 0 && supp (unitUses (x.support true)) 0) || false) = _
  simp only [sectionSupp,Bool.or_false]

theorem after (g : Ctx) (x q : Produced) (xs : BindingRelease.ScopeCode) :
    DirectAfter.after g q (x :: xs) =
      if g[0]?.map Binder.mode == some linear && x.fresh &&
        !(supp (replaceTop (unitUses (x.support true))
          (extend UK3.insert (unitUses (q.ask true)))) 0)
      then PaidCode.After.freeTop else .keep := by
  rw [retained]
  unfold DirectAfter.after
  cases e : x.fresh <;> simp [e]

-- Reuse the actual grades at the inputs selected by the result.
-- In particular a many grade is never silently converted to once.
theorem graded {s g t tr u} (c : UnifiedRelease.Source s g t)
    (p : Yuta.Memory.Paid (Param.flat s) g t tr u) (full : Bool) :
    let q := UnifiedRelease.emit c
    q.support full = supp (UK3.push (if q.support full 0 then 1 else 0)
      (fun i => if q.ask full i then u i else 0)) := by
  intro q
  rw [push]
  funext i
  cases i with
  | zero => cases e : q.support full 0 <;> rfl
  | succ i =>
    change q.ask full i = present ((if q.ask full i then u i else (0 : YutaUsage.D)).get 1)
    cases e : q.ask full i with
    | false => rfl
    | true =>
      have ne := paid c p full i e
      change true = present ((u i).get 1)
      cases z : (u i).get 1
      · exact (ne z).elim
      · rfl
      · rfl

-- Before substitution one rule reads a variable and the other constructs
-- a node. Afterwards the kernel terms coincide.
theorem termAlone :
    ¬ ∃ f : Expr → Bool, ∀ σ : UK3.Sub,
      f (UK3.run σ (.var 0)) = (binding.var 0 : Produced).fresh ∧
      f (UK3.run σ (.intro "Bit" 0 [])) =
        (binding.node "Bit" 0 [] binding.nil : Produced).fresh := by
  rintro ⟨f,h⟩
  obtain ⟨a,b⟩ := h (fun _ => .intro "Bit" 0 [])
  rw [UK3.runVar] at a
  simp only [UK3.runIntro,List.map_nil] at b
  change f (.intro "Bit" 0 []) = true at b
  change f (.intro "Bit" 0 []) = false at a
  exact Bool.noConfusion (a.symm.trans b)
end ResultSub

#print axioms ResultSub.put
#print axioms ResultSub.graded
#print axioms ResultSub.after
#print axioms ResultSub.reuse
#print axioms ResultSub.merge
#print axioms ResultSub.termAlone
