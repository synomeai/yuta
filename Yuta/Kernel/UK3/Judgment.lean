import Yuta.Kernel.UK2.Normalization
import Yuta.Kernel.UK2.Check
import Yuta.Kernel.UK3.Action
namespace UK3
open UK2
-- Type layer relative to the declaration table. Usage is accounted separately.
-- Declarative conversion is stable under substitution even if a new
-- redex appears in a domain. No additional rule for typing terms.
inductive View : Expr → Expr → Prop where
  | joined : Join a b → View a b
  | refl : View a a
  | mapped : View a b → (s : Sub) → View (run s a) (run s b)

inductive Converts : Expr → Expr → Prop where
  | joined : Join a b → Converts a b
  | mapped : Converts a b → (s : Sub) → Converts (run s a) (run s b)
  | app : Converts f g → Converts a b → Converts (.app f a) (.app g b)
  | refl : Converts a a
abbrev Cases := List ((Row × Nat) × List Bool × Expr)
mutual
inductive Judges (d : Env) : Ctx → Expr → Expr → Prop where
  | var : g[i]? = some b → Judges d g (.var i) (lift (i+1) b.ty)
  | global : (e,i) ∈ d.globals.zipIdx → e.name = key → Judges d g (.global key) e.binding.ty
  | univ : Judges d g (.univ l) (.univ (l+1))
  | pi : Judges d g a (.univ l) → Judges d (⟨b,a⟩::g) e (.univ r) →
      Judges d g (.pi k b a e) (.univ (max l r))
  | sigma : Judges d g a (.univ l) → Judges d (⟨b,a⟩::g) e (.univ r) →
      Judges d g (.sigma b c a e) (.univ (max l r))
  | lam : Judges d g a (.univ l) → Judges d (⟨b,a⟩::g) e u →
      Judges d g (.lam k b a e) (.pi k b a u)
  | app : Judges d g f ty → View ty (.pi k b a e) →
      Inst d g [] [⟨b,a⟩] [x] → Judges d g (.app f x) (UK2.subst [x] e)
  | pack : Judges d g s (.univ l) → View s (.sigma b c a e) →
      Inst d g [] [⟨b,a⟩,⟨c,e⟩] [x,y] → Judges d g (.pack s x y) s
  | split : Judges d g x ty → View ty (.sigma b c a u) →
      Judges d (.index ty::g) m (.univ l) →
      Judges d (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m) →
      Judges d g (.split x m e) (UK2.subst [x] m)
  | fam : family d key = .ok f → Inst d g [] (f.indices.map Binder.index) xs →
      Judges d g (.fam key xs) (.univ 0)
  | intro : family d key = .ok f → f.rows[j]? = some row →
      Inst d g [] (row.fields.map (Field.binding key)) xs →
      Judges d g (.intro key j xs) (.fam key (row.result.map (UK2.subst xs.reverse)))
  | elim : family d key = .ok f → routes.length = f.rows.length → bs.length = f.rows.length →
      Judges d g m (motiveTy key f l) → Judges d g x ty → View ty (.fam key ix) →
      Methods d g key m (f.rows.zipIdx.zip (routes.zip bs)) →
      Judges d g (.elim key routes m bs x) (apps m (ix ++ [x]))
  | conv : Judges d g t a → Converts a b → Judges d g t b
inductive Inst (d : Env) : Ctx → List Expr → Ctx → List Expr → Prop where
  | nil : Inst d g seen [] []
  | cons : Judges d g x (UK2.subst seen b.ty) → Inst d g (x::seen) bs xs →
      Inst d g seen (b::bs) (x::xs)
inductive Methods (d : Env) : Ctx → String → Expr → Cases → Prop where
  | empty : Methods d g key m []
  | branch : branchScope key row bits m = .ok s → Judges d g arm (s.expected key j row m) →
      Methods d g key m rest → Methods d g key m (((row,j),bits,arm)::rest)
end

-- The checker compares with `compute`. The kernel's own steps reach its result.
theorem View.computed {a b} (h : compute a = .ok b) : View a b := .joined (Compute.star h).join
theorem Converts.computed {a b} (h : compute a = .ok b) : Converts a b := .joined (Compute.star h).join
theorem Converts.both {a b t} (l : compute a = .ok t) (r : compute b = .ok t) : Converts a b :=
  .joined ⟨t,Compute.star l,Compute.star r⟩

theorem bindOK {α β : Type} {u : E α} {f : α → E β} {b : β} :
    (u >>= f) = .ok b ↔ ∃ a, u = .ok a ∧ f a = .ok b := by
  cases u <;> simp [Bind.bind,Except.bind]

theorem pureOK {α : Type} {a b : α} : (pure a : E α) = .ok b ↔ a = b := Except.ok.injEq a b |>.to_iff

variable {d : Env} {n : Nat}
def Sound (d : Env) (n : Nat) := ∀ {live g t p}, infer d n live g t = .ok p → Judges d g t p.ty

theorem level {a l} (h : sortLevel a = .ok l) : Converts a (.univ l) := by
  unfold sortLevel at h
  rw [bindOK] at h
  obtain ⟨v,h,e⟩ := h
  split at e
  · cases e
    exact .computed h
  · contradiction

theorem discardOK {α : Type} {u : E α} {v : PUnit} :
    discard u = .ok v ↔ ∃ a, u = .ok a := by
  cases v
  cases u <;> simp <;> first | rfl | exact fun h => nomatch h

end UK3
