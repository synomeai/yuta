import Yuta.Kernel.UK3.Normalization
import Yuta.Kernel.UK3.Spending

namespace M1.Total
open UK2 UK3

def TypeOf (d : Env) (g : Ctx) (a : Expr) := ∃ l, Judges d g a (.univ l)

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

def SharingEvidence (ds : List String) (b : Binder) :=
  b.mode = .pass .reuse ∨ b.mode = .pass .ghostReuse →
    ∃ a, Star b.ty a ∧ StableForm a ∧ Shareable ds a

def CapturesOnlyReusable (es : List Entry) (u : Uses) :=
  ∀ z ∈ es.zipIdx, (u z.2).get 0 ≠ 0 →
    z.1.binding.mode.weight.get 0 = .many ∧ YutaUsage.Fits z.1.binding.mode (u z.2)

inductive Definitions (base : Env) : List Entry → Prop where
  | empty : Definitions base []
  | define {es : List Entry} {e : Entry} {body : Expr} :
      Definitions base es → Delta.Fresh es e.name → e.source = .definition body →
      TypeOf {base with globals := es} [] e.binding.ty →
      Judges {base with globals := es} [] body e.binding.ty →
      SharingEvidence base.data e.binding →
      (∃ u, Spends {base with globals := es} [] body u ∧ CapturesOnlyReusable es u) →
      Definitions base (e::es)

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

structure ValidEnv (d : Env) : Prop where
  scope : LocalDeclarations d
  families : Registered d.families
  registry : Registry d.families d.data
  globals : Definitions {d with globals := []} d.globals

theorem emptyValid : ValidEnv {} := ⟨by simp [LocalDeclarations],trivial,.empty,.empty⟩
theorem stableOfSettled {n} (h : Compute.settled n = true) : StableForm n :=
  fun r => Compute.starSettled r h

theorem stableUnique {a b} (j : Join a b) (l : StableForm a) (r : StableForm b) : a = b := by
  obtain ⟨_,p,q⟩ := j
  exact (l p).trans (r q).symm

theorem shareShape_iff (ds : List String) (t : Expr) :
    shareShape ds t = true ↔ Shareable ds t := by
  cases t with
  | pi k => cases k <;> simp [Shareable,shareShape]
  | sigma b c a e => simp [Shareable,shareShape,shareShape_iff ds a,shareShape_iff ds e]
  | _ => simp [Shareable,shareShape]
termination_by sizeOf t

end M1.Total
