import Yuta.Kernel.M1.Validity

namespace M1.Total
open UK2 UK3
open YutaUsage (Mode Fits)
-- A rule relates its inputs to an output. No decision procedure in this layer.
abbrev Rule (α : Type) := α → Prop
def yields {α : Type} (x : α) : Rule α := fun y => x = y
def reject {α : Type} : Rule α := fun _ => False
def thenR {α β : Type} (p : Rule α) (q : α → Rule β) : Rule β :=
  fun y => ∃ x, p x ∧ q x y
def require {α : Type} (p : Prop) (q : Rule α) : Rule α := fun x => p ∧ q x
def found {α : Type} (a : Option α) : Rule α := fun x => a = some x
infixr:55 " >>>= " => thenR

def Normal (d : Env) (g : Ctx) (a : Expr) : Rule Expr := fun n =>
  Formed d g ∧ TypeOf d g a ∧ Star a n ∧ StableForm n
def Head (d : Env) (g : Ctx) (t : Expr) : Rule Expr := fun n =>
  Formed d g ∧ Judges d g t n ∧ StableForm n

def MayShare (d : Env) (g : Ctx) (b : Binder) : Prop :=
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    ∃ n, Normal d g b.ty n ∧ Shareable d.data n
  else True

def FreeCapture (frame : Ctx) (u : Uses) :=
  ∀ i : Fin frame.length, (frame.get i).mode.weight.get 0 = .many ∨ (u i.val).get 0 = 0

abbrev Plans := List (List Mode × Info)
abbrev ChildRules (xs : List Expr) := ∀ x, x ∈ xs → Bool → Rule Uses

def actual (live : Bool) : List Mode → (xs : List Expr) → ChildRules xs → Rule Uses
  | [], [], _ => yields UK3.zero
  | b::bs,x::xs,go =>
    go x (by simp) (live && b.consumes) >>>= fun u =>
    actual live bs xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun v =>
    yields (plus (times b.weight u) v)
  | _,_,_ => reject

def arms (k : String) (m : Expr) (live : Bool) :
    List (Row × Nat) → Routes → (xs : List Expr) → ChildRules xs → Rule Plans
  | [],[],[],_ => yields []
  | (r,_)::rs,bits::p,x::xs,go =>
    found (branchScope k r bits m).toOption >>>= fun s =>
    go x (by simp) live >>>= fun u =>
    arms k m live rs p xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun rest =>
    yields ((s.recursive,⟨.univ 0,u⟩)::rest)
  | _,_,_,_ => reject

def viaPi (p : Rule Expr) (q : Mode → Rule Uses) : Rule Uses :=
  p >>>= fun | .pi _ b _ _ => q b | _ => reject
def viaPair (p : Rule Expr) (q : Mode → Mode → Expr → Expr → Rule Uses) : Rule Uses :=
  p >>>= fun | .sigma b c a e => q b c a e | _ => reject

variable {d : Env} {g : Ctx}

theorem fromSome {α : Type} {a : E α} {x} (e : found a.toOption x) : a = .ok x := by
  cases a with
  | error => contradiction
  | ok => exact congrArg Except.ok (Option.some.inj e)

theorem captureOf {frame u} (h : FreeCapture frame u) : Capture frame u := by
  intro i b e
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp e
  exact h ⟨i,hi⟩

theorem viaPi_inv {p q v} (h : viaPi p q v) :
    ∃ k b a e, p (.pi k b a e) ∧ q b v := by
  obtain ⟨t,j,r⟩ := h
  cases t <;> first | contradiction | exact ⟨_,_,_,_,j,r⟩

theorem viaPair_inv {p q v} (h : viaPair p q v) :
    ∃ b c a e, p (.sigma b c a e) ∧ q b c a e v := by
  obtain ⟨t,j,r⟩ := h
  cases t <;> first | contradiction | exact ⟨_,_,_,_,j,r⟩

end M1.Total

namespace M1.Total
open UK2 UK3

theorem opaqueDenied :
    ¬ MayShare {} [Binder.index (.univ 0)] ⟨.pass .reuse,.var 0⟩ := by
  intro h
  simp only [MayShare] at h
  split at h
  · obtain ⟨n,⟨_,_,r,_⟩,shape⟩ := h
    have e := Star.stable (allowGlobals := true) r (by rw [UK2.normal])
    subst n; simp [Shareable] at shape
  · rename_i ne
    exact ne (by decide)

#print axioms opaqueDenied
end M1.Total
