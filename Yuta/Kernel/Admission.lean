import Yuta.Kernel.Validity

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Grant Fits)
-- A rule relates its inputs to an output. No decision procedure in this layer.
abbrev Rule (α : Type) := α → Prop
def yields {α : Type} (x : α) : Rule α := fun y => x = y
def reject {α : Type} : Rule α := fun _ => False
def thenR {α β : Type} (p : Rule α) (q : α → Rule β) : Rule β :=
  fun y => ∃ x, p x ∧ q x y
def require {α : Type} (p : Prop) (q : Rule α) : Rule α := fun x => p ∧ q x
def found {α : Type} (a : Option α) : Rule α := fun x => a = some x
infixr:55 " >>>= " => thenR

abbrev ChildRules (xs : List Expr) := ∀ x, x ∈ xs → Bool → Rule Uses

def actual (live : Bool) : List Grant → (xs : List Expr) → ChildRules xs → Rule Uses
  | [], [], _ => yields Yuta.Metatheory.zero
  | b::bs,x::xs,go =>
    go x (by simp) (live && b.consumes) >>>= fun u =>
    actual live bs xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun v =>
    yields (plus (times b.weight u) v)
  | _,_,_ => reject

/-- Fold an accepted argument list into any usage judgement. A consumed
argument needs a live derivation, while an erased one contributes only its weight. -/
theorem actual.fold {go : Expr → Bool → Rule Uses} {bs xs v}
    (p : actual true bs xs (fun x _ => go x) v)
    (paid : Expr → Uses → Prop) (args : List Grant → List Expr → Uses → Prop)
    (nil : args [] [] zero)
    (cons : ∀ {b : Grant} {x u ms ys w}, (b.consumes = true → paid x u) → args ms ys w →
      args (b::ms) (x::ys) (plus (times b.weight u) w))
    (ih : ∀ x ∈ xs, ∀ u, go x true u → paid x u) : args bs xs v := by
  induction bs generalizing xs v with
  | nil =>
    cases xs with
    | nil => change zero = v at p; exact p ▸ nil
    | cons => exact False.elim p
  | cons b bs rec =>
    cases xs with
    | nil => exact False.elim p
    | cons x xs =>
      obtain ⟨u,h,w,t,e⟩ := p
      unfold yields at e; subst v
      exact cons (fun c => ih _ (.head _) _ (by simpa [c] using h))
        (rec t fun y hy => ih y (.tail _ hy))

theorem actual.each {l ms xs u} {go : ChildRules xs} (p : actual l ms xs go u) :
    ∀ x, ∀ h : x ∈ xs, ∃ live v, go x h live v := by
  induction ms generalizing xs u with
  | nil => cases xs with | nil => simp | cons => exact False.elim p
  | cons b ms ih =>
    cases xs with
    | nil => exact False.elim p
    | cons x xs =>
      obtain ⟨_,h,_,t,_⟩ := p
      intro y mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨_,_,h⟩
      · exact ih t y mem

def arms (k : String) (m : Expr) (live : Bool) :
    List (Row × Nat) → Routes → (xs : List Expr) → ChildRules xs → Rule BranchPlans
  | [],[],[],_ => yields []
  | (r,_)::rs,bits::p,x::xs,go =>
    found (branchScope k r bits m).toOption >>>= fun s =>
    go x (by simp) live >>>= fun u =>
    arms k m live rs p xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun rest =>
    yields ((s.recursive,⟨.univ 0,u⟩)::rest)
  | _,_,_,_ => reject

def viaPi (p : Rule Expr) (q : Grant → Rule Uses) : Rule Uses :=
  p >>>= fun | .pi _ b _ _ => q b | _ => reject
def viaPair (p : Rule Expr) (q : Grant → Grant → Expr → Expr → Rule Uses) : Rule Uses :=
  p >>>= fun | .sigma b c a e => q b c a e | _ => reject

variable {d : Env} {g : Ctx}

theorem fromSome {α : Type} {a : E α} {x} (e : found a.toOption x) : a = .ok x := by
  cases a with
  | error => contradiction
  | ok => exact congrArg Except.ok (Option.some.inj e)

theorem _root_.Yuta.Metatheory.Capture.iff_fin {frame : Ctx} {u : Uses} :
    Capture frame u ↔ ∀ i : Fin frame.length,
      (frame.get i).mode.weight.get 0 = .many ∨ (u i.val).get 0 = 0 := by
  constructor
  · exact fun h i => (Usage.absorb_iff ..).mp (h _ _ (List.getElem?_eq_getElem i.isLt))
  · intro h i b e
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact (Usage.absorb_iff ..).mpr (h ⟨i,hi⟩)

theorem viaPi_inv {p q v} (h : viaPi p q v) :
    ∃ k b a e, p (.pi k b a e) ∧ q b v := by
  obtain ⟨t,j,r⟩ := h
  cases t <;> first | contradiction | exact ⟨_,_,_,_,j,r⟩

theorem viaPair_inv {p q v} (h : viaPair p q v) :
    ∃ b c a e, p (.sigma b c a e) ∧ q b c a e v := by
  obtain ⟨t,j,r⟩ := h
  cases t <;> first | contradiction | exact ⟨_,_,_,_,j,r⟩

end Yuta.Decision.Total
