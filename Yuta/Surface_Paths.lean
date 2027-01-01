import Yuta.Surface_Meets

/-! The observable part of the state
for shapes consists of the families, the next field and the equations.
The branch relation below is independent of the examined program and of
the interpretation used to select a branch. -/
namespace Surface.Reread.Derivation
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared)
open Yuta.Admission.Moves (El)


structure ContextOfSplit where
  families : Yuta.Typing.Ordered.Entries
  parts : Nat
  facts : Equations
  equations : Equations

def atSplit (c : Case) : ContextOfSplit := ⟨c.env.families,c.parts,c.facts,c.equations⟩

variable {α β : Type} {v : View} {c d : Case} {t a : Expr}

/-- Transport successes and stops in either direction. -/
private def Uniform (x : R α) : Prop :=
  ∀ v c d, atSplit c = atSplit d →
    (∀ r e, x v c = .ok (r,e) → ∃ f, x v d = .ok (r,f) ∧ atSplit e = atSplit f) ∧
    ∀ z, x v c = .error z → x v d = .error z

private theorem Uniform.pure (a : α) : Uniform (pure a) := by
  intro v c d e
  exact ⟨fun _ _ q => by cases q; exact ⟨_,rfl,e⟩, fun _ q => by cases q⟩

private theorem Uniform.stop {z} : Uniform (α := α) (throw z) := by
  intro v c d e
  exact ⟨fun _ _ q => (by cases q),fun _ q => q⟩

private theorem Uniform.bind {x : R α} {k : α → R β} (h : Uniform x)
    (next : ∀ i, Uniform (k i)) : Uniform (x >>= k) := by
  intro v c d eq
  constructor
  · intro r e q
    obtain ⟨i,mid,left,right⟩ := runBind.mp q
    obtain ⟨f,step,same⟩ := (h v c d eq).1 _ _ left
    obtain ⟨g,last,obs⟩ := (next i v mid f same).1 _ _ right
    exact ⟨g,runBind.mpr ⟨i,f,step,last⟩,obs⟩
  · intro z q
    change Except.bind (x v d) (fun p => k p.1 v p.2) = _
    rcases runError q with err | ⟨i,mid,left,right⟩
    · rw [(h v c d eq).2 _ err]; rfl
    obtain ⟨f,step,same⟩ := (h v c d eq).1 _ _ left
    rw [step]
    exact (next i v mid f same).2 _ right

private theorem Uniform.settle (t) : Uniform (settle t) := by
  intro v c d eq
  have facts : c.facts = d.facts := congrArg ContextOfSplit.facts eq
  have showRun (e : Case) : Reread.settle t v e = ofE (settleIn v.w.defs e.facts t) v e := rfl
  rw [showRun,showRun,facts]
  cases settleIn v.w.defs d.facts t with
  | ok x => exact Uniform.pure x v c d eq
  | error msg => exact Uniform.stop (z := .wrong msg) v c d eq

private theorem Uniform.learn (a b) : Uniform (learn a b) := by
  intro v c d eq
  simp only [atSplit,ContextOfSplit.mk.injEq] at eq
  unfold Reread.learn
  dsimp only
  rw [eq.2.2.2]
  split
  · exact ⟨fun _ _ q => (by cases q),fun _ q => q⟩
  · refine ⟨fun r e q => ?_,fun _ q => by cases q⟩
    cases q
    exact ⟨_,rfl,by simp [atSplit,eq.1,eq.2.1]⟩

private theorem Uniform.part (a) : Uniform (part a) := by
  intro v c d eq
  simp only [atSplit,ContextOfSplit.mk.injEq] at eq
  refine ⟨fun r e q => ?_,fun _ q => by cases q⟩
  cases q
  rw [eq.2.1]
  exact ⟨_,rfl,by simp [atSplit,eq.1,eq.2.2.1,eq.2.2.2]⟩

private theorem Uniform.allM {f : α → R Bool} (h : ∀ x, Uniform (f x)) :
    ∀ xs : List α, Uniform (xs.allM f)
  | [] => .pure _
  | x::xs => by
    rw [List.allM]
    exact (h x).bind fun b => by cases b; exact .pure _; exact Uniform.allM h xs

private theorem Uniform.agree : ∀ n a b, Uniform (agree n a b)
  | 0,_,_ => .stop
  | n+1,a,b => by
    unfold Reread.agree
    refine (Uniform.settle _).bind fun a => (Uniform.settle _).bind fun b => ?_
    split
    · exact .pure _
    · split
      · split
        · exact .pure _
        · exact .allM (fun x => Uniform.agree n _ _) _
      · exact Uniform.bind (.learn _ _) fun _ => .pure _
      · exact Uniform.bind (.learn _ _) fun _ => .pure _

private theorem Uniform.partsOf (k) : ∀ fs seen, Uniform (partsOf k fs seen)
  | [],_ => .pure _
  | _::fs,_ => (Uniform.part _).bind fun _ => Uniform.partsOf k fs _

private theorem Uniform.shapeOf (t k ix row j) : Uniform (shapeOf t k ix row j) :=
  (Uniform.partsOf _ _ _).bind fun _ =>
    (Uniform.allM (fun _ => .agree _ _ _) _).bind fun b => by
      split
      · exact (Uniform.settle _).bind fun _ => .learn _ _
      · exact .stop

private theorem uniformShapes {r} (q : shapes t a v c = .ok r) :
    ∀ x ∈ r.1, Uniform x :=
  shapesSatisfy (P := Uniform)
    (fun _ _ _ _ => (Uniform.part _).bind fun _ => (Uniform.part _).bind fun _ => .learn _ _)
    (fun _ _ _ _ => .shapeOf _ _ _ _ _) q

theorem shapesAtSplit {ss e} (eq : atSplit c = atSplit d) (q : shapes t a v c = .ok (ss,e)) :
    shapes t a v d = .ok (ss,d) := by
  have fam : c.env.families = d.env.families := congrArg ContextOfSplit.families eq
  unfold shapes at q ⊢
  split at q
  · cases q; rfl
  · rename_i k ix
    have same : family c.env k = family d.env k := by unfold family; rw [fam]
    obtain ⟨_,_,p,q₁⟩ := runBind.mp q; cases p
    obtain ⟨f,_,p,q₂⟩ := runBind.mp q₁
    obtain ⟨found,rfl⟩ := runOfE p
    refine runBind.mpr ⟨_,_,rfl,runBind.mpr ⟨f,d,?_,?_⟩⟩
    · change ofE (family d.env k) v d = _
      rw [← same,found]; rfl
    · split at q₂ <;> rename_i eqk
      · rw [ite_eq_left eqk]; cases q₂; rfl
      rw [ite_eq_right eqk]
      obtain ⟨_,_,p,q₃⟩ := runBind.mp q₂; cases p
      refine runBind.mpr ⟨_,_,rfl,?_⟩
      cases hi : v.w.instOf k ix with
      | none => rw [show (World.instOf v.w k ix) = none from hi] at q₃; cases q₃
      | some i =>
        rw [show (World.instOf v.w k ix) = some i from hi] at q₃
        dsimp only at q₃ ⊢
        split at q₃
        · cases q₃
        · rename_i op
          rw [ite_eq_right op]
          cases q₃; rfl
  · cases q

/-- A complete family of extensions of the equations. -/
def Plan (v : View) (b : ContextOfSplit) (t a : Expr) (next : ContextOfSplit → Prop) :=
  ∀ c, atSplit c = b → ∃ ss, shapes t a v c = .ok (ss,c) ∧
    (∀ y ∈ ss, y v c = .error .impossible ∨ ∃ e, y v c = .ok ((),e)) ∧
    ∀ y ∈ ss, ∀ e, y v c = .ok ((),e) → next (atSplit e)

def Children (v : View) (c : Case) (ss : List (R Unit)) (b : ContextOfSplit) :=
  ∃ y ∈ ss, ∃ e, y v c = .ok ((),e) ∧ atSplit e = b

theorem planOfShapes {ss} (q : shapes t a v c = .ok (ss,d))
    (ok : ∀ y ∈ ss, y v c = .error .impossible ∨ ∃ e, y v c = .ok ((),e)) :
    Plan v (atSplit c) t a (Children v c ss) := by
  intro e eq
  refine ⟨ss,shapesAtSplit eq.symm q,?_,?_⟩
  · intro y i
    have h := uniformShapes q y i v c e eq.symm
    rcases ok y i with bad | ⟨u,run⟩
    · exact .inl (h.2 _ bad)
    obtain ⟨f,j,_⟩ := h.1 _ _ run
    exact .inr ⟨_,j⟩
  · intro y i f run
    obtain ⟨g,j,same⟩ := (uniformShapes q y i v e c eq).1 _ _ run
    exact ⟨y,i,g,j,same.symm⟩

#print axioms planOfShapes
end Surface.Reread.Derivation
