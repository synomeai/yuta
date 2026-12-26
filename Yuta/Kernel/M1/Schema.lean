import Yuta.Kernel.M1.Validity
import Yuta.Kernel.M1.Conversion
import Yuta.Kernel.UK3.Principal
namespace M1.Total
open UK2 UK3

-- Formation of declaration-generated types. No assumption that a proposed
-- argument or method already meets its goal.
def Telescope (d : Env) (g : Ctx) : List Expr → Ctx → Prop
  | _,[] => True
  | seen,b::bs => TypeOf d g (UK2.subst seen b.ty) ∧
      ∀ x, Judges d g x (UK2.subst seen b.ty) → Telescope d g (x::seen) bs

structure Schema (d : Env) : Prop where
  globalType : ∀ g, Formed d g → ∀ e ∈ d.globals, TypeOf d g e.binding.ty
  indices : ∀ g, Formed d g → ∀ k f, family d k = .ok f →
    Telescope d g [] (f.indices.map Binder.index)
  fields : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ r ∈ f.rows,
    Telescope d g [] (r.fields.map (Field.binding k))
  result : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ r ∈ f.rows,
    ∀ xs, Inst d g [] (r.fields.map (Field.binding k)) xs →
    TypeOf d g (.fam k (r.result.map (UK2.subst xs.reverse)))
  motive : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ l,
    TypeOf d g (motiveTy k f l)
  arm : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ m l, Judges d g m (motiveTy k f l) →
    ∀ r i, f.rows[i]? = some r → ∀ bits s, branchScope k r bits m = .ok s →
    TypeOf d g (s.expected k i r m)
  target : ∀ g, Formed d g → ∀ k f, family d k = .ok f → ∀ m l, Judges d g m (motiveTy k f l) →
    ∀ x ix, TypeOf d g (.fam k ix) → Judges d g x (.fam k ix) → TypeOf d g (apps m (ix ++ [x]))

theorem emptySchema : Schema {} := by
  constructor
  · intro _ _ e h; contradiction
  all_goals intro _ _ k f h; simp [family,throw,throwThe] at h

/-- One result for each element. Children are visited once, and what was found
there is read by position. -/
inductive Each {α : Type} (P : α → Type) : List α → Type where
  | nil : Each P []
  | cons : P x → Each P xs → Each P (x::xs)

namespace Each
variable {α β : Type} {P Q : α → Type}

def build : (xs : List α) → (∀ x ∈ xs, P x) → Each P xs
  | [],_ => .nil
  | x::xs,f => .cons (f x (by simp)) (build xs fun y h => f y (List.mem_cons_of_mem x h))

def map (f : ∀ x, P x → Q x) : {xs : List α} → Each P xs → Each Q xs
  | _,.nil => .nil
  | _,.cons p ps => .cons (f _ p) (ps.map f)

/-- The results for arms, next to their rows and routes. -/
def arms : (rs : List β) → (p : List γ) → {xs : List α} → Each P xs →
    Each (fun z : β × γ × α => P z.2.2) (rs.zip (p.zip xs))
  | [],_,_,_ => .nil
  | _::_,[],_,_ => .nil
  | _::_,_::_,_,.nil => .nil
  | _::rs,_::p,_,.cons x xs => .cons x (arms rs p xs)
end Each

variable {d : Env} {g : Ctx}

end M1.Total

namespace M1.Total
open UK2 UK3

def DeclNeeds (d : Env) (g : Ctx) : Expr → Prop
  | .global key => ∃ e ∈ d.globals.zipIdx, e.1.name = key
  | .fam k xs => ∃ f, family d k = .ok f ∧ Inst d g [] (f.indices.map Binder.index) xs
  | .intro k i xs => ∃ f r, family d k = .ok f ∧ f.rows[i]? = some r ∧
      Inst d g [] (r.fields.map (Field.binding k)) xs
  | .elim k p m bs x => ∃ f ix l, family d k = .ok f ∧ p.length = f.rows.length ∧
      bs.length = f.rows.length ∧ Judges d g m (motiveTy k f l) ∧ Judges d g x (.fam k ix) ∧
      Methods d g k m (f.rows.zipIdx.zip (p.zip bs))
  | _ => True

variable {d : Env} {g : Ctx}

end M1.Total

namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx}

-- The universe a motive lands in is read off its normal type: every reduct
-- of the required type ends in the same universe.
def Lands (l : Nat) : Expr → Prop
  | .univ k => k = l
  | .pi _ _ _ e => Lands l e
  | _ => False

theorem Lands.level : ∀ {t}, Lands l t → motiveLevel t = l
  | .univ _,h => h
  | .pi _ _ _ e,h => Lands.level (t := e) h

theorem Lands.step {t u} (p : Par t u) : Lands l t → Lands l u := by
  induction p using Par.rec (motive_2 := fun _ _ _ => True) with
  | univ => exact id
  | pi _ _ _ r => exact r
  | nil | cons => trivial
  | _ => intro h; exact h.elim

theorem Lands.star {t u} (p : Star t u) (h : Lands l t) : Lands l u := by
  induction p with
  | refl => exact h
  | cons q _ ih => exact ih (Lands.step q h)

theorem motiveLands (k f l) : Lands l (motiveTy k f l) := by
  have fold : ∀ (xs : List Expr) a,
      Lands l (xs.foldr (Expr.pi .many .index) (.pi .many .index a (.univ l))) := by
    intro xs a
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact fold _ _

inductive MotiveAnswer (d : Env) (g : Ctx) (k : String) (f : Family) (m : Expr) where
  | none (h : ¬ ∃ l, Judges d g m (motiveTy k f l))
  | some (l : Nat) (h : Judges d g m (motiveTy k f l))

end M1.Total
