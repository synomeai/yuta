import research.IS1
import research.K76Data

namespace Research.K77.Linear
open K76 Yuta.K7
variable {I : Type} {J : Interface I} {i : I} {n m : Nat}

-- Impure requests are fixed. Only the return terms use ambient K7 variables.
abbrev Job (J : Interface I) (n : Nat) := Comp J (fun _ => Term n)
def allExits (P : I → Term n → Prop) {j : I} : Job J n j → Prop
  | .ret t => P j t
  | .ask _ k => ∀ r, allExits P (k r)

def mapTerms (f : Term n → Term m) (p : Job J n i) : Job J m i :=
  K76.bind p (fun _ x => .ret (f x))

theorem mapped {P : I → Term n → Prop} {Q : I → Term m → Prop}
    (p : Job J n i) (h : allExits P p) (f : Term n → Term m)
    (ok : ∀ j x, P j x → Q j (f x)) : allExits Q (mapTerms f p) := by
  induction p with
  | ret => exact ok _ _ h
  | ask c k ih => exact fun r => ih r (h r)

-- A branch may capture the ambient frame exactly once on the chosen path.
-- A second invocation of the entire job needs a separate budget.
theorem selected {P : I → Term n → Prop} {S : I → Type}
    (p : Job J n i) (h : allExits P p)
    (b : Handler J S (fun _ => Term n) E (I × Term n))
    (returns : ∀ j (x : Term n) (s : S j), b.finish x s = (j,x))
    (s : S i) (e : K76.run b p s = some z) : P z.2.1 z.2.2 := by
  induction p generalizing z with
  | ret =>
    simp only [K76.run,returns,Option.some.injEq] at e
    subst z; exact h
  | ask c k ih =>
    simp only [K76.run] at e
    cases hs : b.step c s with
    | none => simp [hs] at e
    | some ans =>
      rw [hs] at e
      obtain ⟨r,d,t⟩ := ans
      cases a : K76.run b (k r) t with
      | none => simp [a] at e
      | some out =>
        simp [a] at e
        subst z
        have result := ih r (h r) t a; exact result

def splice (p : Job J n i) (k : (j : I) → Job J (n+1) j) : Job J n i :=
  K76.bind p (fun j x => mapTerms (fun t => inst t x) (k j))

theorem substituteBind (σ : Sub n m) (p : Job J n i) (k : (j : I) → Job J (n+1) j) :
    mapTerms (sub σ) (splice p k) =
      splice (mapTerms (sub σ) p) (fun j => mapTerms (sub (under σ)) (k j)) := by
  unfold splice mapTerms
  rw [bindAssoc,bindAssoc]
  apply congrArg (K76.bind p)
  funext j x
  simp only [K76.bind,bindAssoc,sub_inst]

-- Reply-specific type of the value; the continuation's result type is
-- fixed per exit and weakened under its input binder.
theorem spliceTyped {Γ : Ctx n} (p : Job J n i) (k : (j : I) → Job J (n+1) j)
    (A B : I → Term n) (u : Yuta.Mixed.Mode)
    (arg : allExits (fun j x => Conv.AtType Γ x (A j)) p)
    (body : ∀ j, allExits (fun l t => Conv.Typed (.bind Γ u (A j)) t (wk (B l))) (k j)) :
    allExits (fun l t => Conv.AtType Γ t (B l)) (splice p k) := by
  induction p with
  | ret x =>
    apply mapped _ (body _) (fun t => inst t x)
    intro j t h
    have y := h.substitute (Conv.oneMap arg)
    change Conv.AtType Γ _ (inst (wk (B j)) x) at y
    rwa [inst_wk] at y
  | ask c k ih => exact fun r => ih r (arg r)

open K70.Borrow
def one := Ctx.bind .nil .linear key
def keep : Term 1 := .lam .once .reuse key (.var 1)
def multi : Term 1 := .lam .many .reuse key (.var 1)
def either (t : Term 1) : Job Indexed.signature 1 .loan :=
  .ask (Indexed.Cmd.issue .close 3) (fun r => .ret (if (show Bool from r) then keep else t))
def ready (_ : K71.Phase) (t : Term 1) := (compile 12 one t).isSome = true
theorem bothOnce : allExits ready (either keep) := by
  intro r
  change Bool at r; cases r <;> rfl
theorem badCapture : ¬ allExits ready (either multi) := by
  intro ok
  have x : (compile 12 one multi).isSome = true := ok false
  contradiction

-- Type-correct substitution can still alias a linear resource.
def dup : Term 2 := .pack (pair key key) (.var 0) (.var 1)
def alias : Sub 2 1 := fun _ => .var 0
def two := Ctx.bind one .linear key
example : Conv.Maps two one alias := by
  intro i
  refine ⟨_,.var 0,?_⟩
  cases i using Fin.cases with
  | zero => exact Conv.Path.refl.join
  | succ j => have e : j = 0 := Subsingleton.elim _ _; subst j; exact Conv.Path.refl.join
example : (check 12 two dup).isSome ∧ (check 12 one (sub alias dup)).isNone := ⟨rfl,rfl⟩

end Research.K77.Linear

namespace Research.K77.Erasure
open K76.Data
-- A branch may use the live constructor but not distinguish hidden indices.
def WellDefined (view : A → B) (f : A → C) := ∀ x y, view x = view y → f x = f y
theorem factors (view : A → B) (f : A → C) (pick : B → A)
    (sectionLaw : ∀ b, view (pick b) = b) :
    WellDefined view f ↔ ∃ g : B → C, ∀ x, f x = g (view x) := by
  constructor
  · intro h
    exact ⟨f ∘ pick,fun x => h x _ (sectionLaw _).symm⟩
  · rintro ⟨g,h⟩ x y e
    rw [h x,h y,e]

-- A hidden Bool determines the index. Projecting the index back into
-- live computation is unsound even though the two packages have one tag.
def hidden : Decl := ⟨Bool,Unit,fun _ => .field .erased Bool (fun _ => .nil),fun _ xs => xs.1⟩
abbrev Box := Σ i, Val hidden i
def box (b : Bool) : Box := ⟨b,Val.make (D := hidden) () ⟨b,()⟩⟩
def leak (x : Box) : Bool := elim (D := hidden) (fun _ _ => Bool) (fun _ xs => xs.1) x.2
theorem reject : ¬ WellDefined (fun x : Box => tag x.2) leak := by
  intro h
  have e : true = false := h (box true) (box false) rfl
  contradiction

-- The corresponding K7 pack with a hidden variable: the hidden slot
-- may be returned only in a hidden field.
open Yuta.K7 K70.Borrow
def ctx := Ctx.bind (.bind .nil .linear key) .erased key
def out : Term 2 := .pack (.sigma .linear .erased key key) (.var 1) (.var 0)
def swap : Term 2 := .pack (.sigma .linear .erased key key) (.var 0) (.var 1)
example : (infer ctx swap).isSome ∧ (check 10 ctx swap).isNone := ⟨rfl,rfl⟩
example : compile 10 ctx out = some (.pack (some (.var 0)) none) := rfl
end Research.K77.Erasure
