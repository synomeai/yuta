import Yuta.Surface.Inputs
import Tests.SourceProof.Values

namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Many (erase)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Spec} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}

/-! ### Names and their values -/

inductive Env (s : Sig) (M : Marks) (all : List Spec) (K : Nat) (θ : SigMap) : List (String × Meaning.Val) → List (String × Expr × Expr) → Prop
  | nil : Env s M all K θ [] []
  | cons : At s M all K w (θ.act t) (θ.act a) → Env s M all K θ ρ vars → Env s M all K θ ((x,w)::ρ) ((x,t,a)::vars)
theorem Env.down {J K ρ vars} (le : J ≤ K) (h : Env s M all K θ ρ vars) : Env s M all J θ ρ vars := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (a.down le) ih
theorem Env.append {K ρ ρ' vars vars'} (h : Env s M all K θ ρ vars) (k : Env s M all K θ ρ' vars') : Env s M all K θ (ρ++ρ') (vars++vars') := by
  induction h with | nil => exact k | cons a _ ih => exact .cons a ih
theorem Env.on {K ρ vars} (e : Ext L θ θ') (h : Env s M all K θ ρ vars) : (∀ x ∈ vars, In L 0 x.2.1 ∧ In L 0 x.2.2) → Env s M all K θ' ρ vars := by
  induction h with
  | nil => exact fun _ => .nil
  | cons a _ ih => exact fun k => .cons (by rw [e.act (k _ (.head _)).1,e.act (k _ (.head _)).2]; exact a) (ih fun x i => k x (.tail _ i))
theorem Env.found {K ρ vars x} (h : Env s M all K θ ρ vars) : (ρ.lookup x = none ∧ vars.lookup x = none) ∨
    ∃ w t a, ρ.lookup x = some w ∧ vars.lookup x = some (t,a) ∧ At s M all K w (θ.act t) (θ.act a) := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons _ _ _ _ _ y a _ ih =>
    rw [List.lookup_cons,List.lookup_cons]
    cases x == y with
    | true => exact .inr ⟨_,_,_,rfl,rfl,a⟩
    | false => exact ih

/-- What is known of the functions: for less than `K`, each is what the source says. -/
def Knows (s : Sig) (M : Marks) (all : List Spec) (home : String) (K : Nat) (θ : SigMap) (v : View) : Prop :=
  ∀ x f, Names v x f → (x == "refl") = false ∧ ∀ p ts N J w, J+cost N ≤ K → evalAt all N home [] (.name p x ts) = some w → At s M all J w (θ.act (.global f.key)) (θ.act f.ty)
/-- What the names of the source mean, for less than `K`. -/
structure Sees (s : Sig) (M : Marks) (all : List Spec) (home : String) (K : Nat) (θ : SigMap) (v : View) (ρ : List (String × Meaning.Val)) : Prop where
  env : Env s M all K θ ρ v.vars
  knows : Knows s M all home K θ v

theorem Knows.down {J K} (le : J ≤ K) (h : Knows s M all home K θ v) : Knows s M all home J θ v := fun x f n => ⟨(h x f n).1,fun p ts N I w l => (h x f n).2 p ts N I w (by omega)⟩
theorem Sees.down {J K ρ} (le : J ≤ K) (h : Sees s M all home K θ v ρ) : Sees s M all home J θ v ρ := ⟨h.env.down le,h.knows.down le⟩
theorem Sees.within {K ρ ρ' vars} (h : Sees s M all home K θ v ρ) (k : Env s M all K θ ρ' vars) : Sees s M all home K θ {v with vars := vars ++ v.vars} (ρ'++ρ) :=
  ⟨k.append h.env,h.knows⟩

/-- A completed comparison below the parameters. The source computation
and the result of the original kernel term are the only endpoints. -/
def BodyRule (s : Sig) (M : Marks) (all : List Spec)
    (fragment : View → Syn → Expr → Prop) : Prop :=
  ∀ {H v c L θ p name e a t y home K N ρ w}, Here s M L θ v c →
    IsTy s (One θ) L a → In L 0 t →
    everywhere 256 (sameBody H p name e a t) v c = .ok y → fragment v e a →
    Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ e = some w →
    At s M all K w (θ.act t) (θ.act a)

theorem Knows.on {K} (H : Here s M L θ v c) (e : Ext L θ θ') (h : Knows s M all home K θ v) : Knows s M all home K θ' v := fun x f n => ⟨(h x f n).1,fun p ts N J w l q => by
  obtain ⟨_,_,key,en,_,mi,st,_⟩ := id n
  obtain ⟨a,b⟩ := H.made.known.fns key en f mi st
  rw [e.act (show In L 0 (.global f.key) from H.made.plain _ a),e.act (b.mono H.made.plain)]
  exact (h x f n).2 p ts N J w l q⟩
theorem Sees.on {K ρ} (H : Here s M L θ v c) (e : Ext L θ θ') (h : Sees s M all home K θ v ρ) : Sees s M all home K θ' v ρ := ⟨h.env.on e H.made.vars,h.knows.on H e⟩

end Surface.Reread
