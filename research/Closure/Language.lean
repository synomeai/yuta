import research.Closure.Principle
import research.ExpressionSlot
import Yuta.Kernel.Terms

namespace Yuta.Closure
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Grant)

open Yuta.Term.Expr

/-- An arm receives its fields in source order. Its free variables remain free. -/
def openArm (b : Expr) (n : Nat) :=
  apps (lift n b) ((List.range n).reverse.map Expr.var)

/-- Declarations of the three introduction/elimination interfaces.
No rule here specifies the value after substitution. -/
inductive Connect : Expr → Expr → List Expr → Prop where
  | fn : Connect (.app (.lam k m a body) x) body [x]
  | pair : Connect (.split (.pack s x y) motive body) body [x,y]
  | family : bs[j]? = some b → p[j]? = some bits → bits.length = xs.length →
      Connect (.elim key p m bs (.intro key j xs))
        (openArm b (inputs key p m bs xs bits).length) (inputs key p m bs xs bits)

def splice (body : Expr) (fields : List Expr) := Yuta.Term.subst fields.reverse body

inductive Fact where
  | step : Expr → Expr → Fact
  | path : Expr → Expr → Fact
  | meet : Expr → Expr → Fact
  | ty : Yuta.Typing.Sig → Ctx → Expr → Expr → Fact
  | args : Yuta.Typing.Sig → Ctx → List Expr → Ctx → List Expr → Fact
  | casesOK : Yuta.Typing.Sig → Ctx → Nat → List Expr → String → List Expr → Expr → Cases → Fact
  | use : Fams → Scope → Bool → Expr → Uses → Fact
  | pass : Fams → Scope → Bool → List Grant → List Expr → Uses → Fact
  | bills : Fams → Scope → Bool → Nat → String → Cases → Bills → Fact
  | ok : Fams → Scope → Expr → Expr → Uses → Fact

abbrev Family := Fact → Prop
variable (P : Family) (d : Yuta.Typing.Sig) (g : Ctx)
def Kind (a : Expr) := ∃ l, P (.ty d g a (.univ l))
def Copy (a : Expr) := ∃ n, P (.path a n) ∧ copies d (marks g) n = true
def Ask (b : Binder) :=
  (b.mode.logical == .many) = true → Copy P d g b.ty
def Give (m : Grant) (x : Expr) := m = .copied → Copy P d g x
def Fill (need : List Nat) (xs : List Expr) :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → Copy P d g x

/-- A constant sequence gives ordinary inclusion. For increasing approximations
this records a common bound beyond which a premise remains valid. -/
def Eventually (Q : Nat → Family) (R : Family → Prop) := ∃ n, ∀ m ≥ n, R (Q m)

variable {P : Family} {Q : Nat → Family}
/-- A finite collection of eventual premises has a common stage. -/
theorem together {R S : Family → Prop} (a : Eventually Q R) (b : Eventually Q S) :
    Eventually Q (fun p => R p ∧ S p) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,k⟩ := b
  exact ⟨max i j, fun n le => ⟨h n (Nat.le_trans (Nat.le_max_left ..) le),
    k n (Nat.le_trans (Nat.le_max_right ..) le)⟩⟩

theorem Eventually.map {R S : Family → Prop} (h : Eventually Q R)
    (f : ∀ p, R p → S p) : Eventually Q S := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,fun m le => f _ (e m le)⟩

variable (later : ∀ x, P x → Eventually Q (fun p => p x))
include later
theorem laterKind {d g a} (h : Kind P d g a) :
    Eventually Q (fun p => Kind p d g a) := by
  obtain ⟨l,q⟩ := h
  obtain ⟨n,e⟩ := later _ q
  exact ⟨n,fun _ k => ⟨l,e _ k⟩⟩

private theorem laterCopy {d g a} (h : Copy P d g a) :
    Eventually Q (fun p => Copy p d g a) := by
  obtain ⟨x,q,r⟩ := h
  obtain ⟨n,e⟩ := later _ q
  exact ⟨n,fun _ k => ⟨x,e _ k,r⟩⟩

private theorem guardCopy {c : Prop} {d g a} (h : c → Copy P d g a) :
    Eventually Q (fun p => c → Copy p d g a) := by
  by_cases k : c
  · obtain ⟨n,e⟩ := laterCopy later (h k)
    exact ⟨n,fun _ l _ => e _ l⟩
  · exact ⟨0,fun _ _ hc => False.elim (k hc)⟩

theorem laterAsk {d g b} (h : Ask P d g b) :
    Eventually Q (fun p => Ask p d g b) := guardCopy later h

theorem laterGive {d g b x} (h : Give P d g b x) :
    Eventually Q (fun p => Give p d g b x) := guardCopy later h

theorem laterFill {d g ns xs} (h : Fill P d g ns xs) :
    Eventually Q (fun p => Fill p d g ns xs) := by
  induction ns with
  | nil => exact ⟨0,fun _ _ _ e => by cases e⟩
  | cons i ns ih =>
    have tail := ih fun j mem => h j (List.mem_cons_of_mem _ mem)
    have head : Eventually Q (fun p => ∀ x, xs[i]? = some x → Copy p d g x) := by
      cases e : xs[i]? with
      | none => exact ⟨0,fun _ _ _ t => by cases t⟩
      | some x =>
        obtain ⟨k,s⟩ := laterCopy later (h i (by simp) x e)
        exact ⟨k,fun _ t _ eq => Option.some.inj eq ▸ s _ t⟩
    refine (together head tail).map fun p both j mem => ?_
    rcases List.mem_cons.mp mem with rfl|m
    · exact both.1
    · exact both.2 _ m
end Yuta.Closure
