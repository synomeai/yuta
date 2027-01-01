import Yuta.Kernel.Registered
import Yuta.Kernel.CanonicalHeads
import Yuta.Kernel.ComputeEnds
import Yuta.Kernel.Spending

namespace Yuta.Metatheory
open Yuta.Term

/-- Every binder inside a term has its evidence. -/
inductive Evident (P : Binder → Prop) : Expr → Prop where
  | univ : Evident P (.univ l)
  | var : Evident P (.var i)
  | global : Evident P (.global k)
  | pi : P ⟨b,a⟩ → Evident P a → Evident P t → Evident P (.pi k b a t)
  | lam : P ⟨b,a⟩ → Evident P a → Evident P t → Evident P (.lam k b a t)
  | sigma : P ⟨b,a⟩ → P ⟨c,t⟩ → Evident P a → Evident P t →
      Evident P (.sigma b c a t)
  | app : Evident P f → Evident P x → Evident P (.app f x)
  | pack : Evident P s → Evident P x → Evident P y → Evident P (.pack s x y)
  | split : Evident P x → Evident P m → Evident P t → Evident P (.split x m t)
  | fam : (∀ x ∈ xs, Evident P x) → Evident P (.fam k xs)
  | intro : (∀ x ∈ xs, Evident P x) → Evident P (.intro k j xs)
  | elim : Evident P m → (∀ x ∈ bs, Evident P x) → Evident P x → Evident P (.elim k p m bs x)

end Yuta.Metatheory

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

-- Star is reflexive. A normal form has no distinct reduct.
def StableForm (t : Expr) := ∀ {u}, Star t u → t = u

def Shareable (data : List String) : Expr → Prop
  | .univ _ | .pi .many .. => True
  | .fam key _ => key ∈ data
  | .sigma b c a e =>
    (b = .index ∨ Shareable data a) ∧ (c = .index ∨ Shareable data e)
  | _ => False

-- A transparent family can store paid fields only over older data.
inductive Registry : List (String × Bool × Family) → List String → Prop where
  | empty : Registry [] []
  | opaque : Registry fs ds → Registry ((key,false,f)::fs) ds
  | data {f : Family} : Registry fs ds →
      (∀ b : Binder, Field.stored b ∈ f.rows.flatMap Row.fields → b.mode ≠ .index →
        ∃ a, Star b.ty a ∧ StableForm a ∧ Shareable ds a) →
      Registry ((key,true,f)::fs) (key::ds)

def SharingEvidence (copy : Expr → Prop) (b : Binder) :=
  b.mode.logical = .many →
    ∃ a, Star b.ty a ∧ StableForm a ∧ copy a

-- A definition may leave a linear global unused. Each captured global
-- must admit contraction and cover both components of its cost.
def CapturesOnlyReusable (es : List Entry) (u : Uses) :=
  ∀ i : Fin es.length, (u i.val).get 0 ≠ 0 →
    (es.get i).binding.mode.weight.get 0 = .many ∧
    YutaUsage.Fits (es.get i).binding.mode (u i.val)

theorem CapturesOnlyReusable.iff_zipIdx {es : List Entry} {u : Uses} :
    CapturesOnlyReusable es u ↔ ∀ z ∈ es.zipIdx, (u z.2).get 0 ≠ 0 →
      z.1.binding.mode.weight.get 0 = .many ∧ YutaUsage.Fits z.1.binding.mode (u z.2) := by
  constructor
  · rintro cap ⟨b,i⟩ mem
    have eq : es[i]? = some b := List.mem_zipIdx_iff_getElem?.mp mem
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp eq
    exact cap ⟨i,hi⟩
  · intro cap i
    exact cap (es.get i,i.val) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt))

def Fixed (n : Nat) (a : Expr) := mapVars (restrictVars n) 0 a = a

def LocalTel : Nat → Ctx → Prop
  | _, [] => True
  | n, b::bs => Fixed n b.ty ∧ LocalTel (n+1) bs

def LocalDeclarations (d : Env) :=
  (∀ e ∈ d.globals, Fixed 0 e.binding.ty) ∧
  ∀ z ∈ d.families, (Fixed 0 (motiveTy z.1 z.2.2) ∧
    LocalTel 0 (z.2.2.indices.map Binder.index)) ∧
    ∀ r ∈ z.2.2.rows, (∀ t ∈ r.result, Fixed r.fields.length t) ∧
      LocalTel 0 (r.fields.map (Field.binding z.1))

theorem stableOfSettled {n} (h : Compute.settled n = true) : StableForm n :=
  fun r => Compute.starSettled r h

theorem stableUnique {a b} (j : Join a b) (l : StableForm a) (r : StableForm b) : a = b := by
  obtain ⟨_,p,q⟩ := j
  exact (l p).trans (r q).symm

theorem shareShape_iff (ds : List String) (t : Expr) :
    shareShape ds t = true ↔ Shareable ds t := by
  cases t with
  | pi k => rcases k.eq_once_or_many with rfl | rfl <;> simp [Shareable,shareShape]
  | sigma b c a e => simp [Shareable,shareShape,shareShape_iff ds a,shareShape_iff ds e]
  | _ => simp [Shareable,shareShape]
termination_by sizeOf t

end Yuta.Decision.Total
