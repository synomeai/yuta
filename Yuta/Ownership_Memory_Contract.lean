import Yuta.Ownership_Memory_Eval
import Yuta.Ownership_Memory_Trace
import Yuta.Ownership_Memory_Exclusive
import Yuta.Kernel_Copied

namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission Model

abbrev Names := Nat → Expr
def shareAt (s : Yuta.Typing.Sig) (ty : Names) (i : Nat) :=
  Copyable s (marks []) (ty i)

inductive Says (terms : Names) : Value → Expr → Prop where
  | address : Says terms (.ptr i) (terms i)
  | univ : Says terms .unit (.univ l)
  | pi : Says terms .unit (.pi k m A B)
  | sigma : Says terms .unit (.sigma b c A B)
  | fam : Says terms .unit (.fam k xs)

/-- A live field occupies one slot with its declared mode. Erased fields
still consume a source term, but no slot. -/
inductive FieldsFor (R : Value → Expr → Prop) : List YutaUsage.Grant → List Slot → List Expr → Prop where
  | nil : FieldsFor R [] [] []
  | skip : m.live = false → FieldsFor R ms fs xs → FieldsFor R (m::ms) fs (x::xs)
  | keep : m.live = true → R v x → FieldsFor R ms fs xs →
      FieldsFor R (m::ms) (⟨m,v⟩::fs) (x::xs)

theorem FieldsFor.mono {R S : Value → Expr → Prop} {ms fs xs}
    (q : FieldsFor R ms fs xs) (step : ∀ {v x}, R v x → S v x) : FieldsFor S ms fs xs := by
  induction q with
  | nil => exact .nil
  | skip off _ ih => exact .skip off ih
  | keep on p _ ih => exact .keep on (step p) ih

abbrev Contents (terms : Names) := FieldsFor (Says terms)

-- Names include erased variables. Only the retained positions have a
-- corresponding physical slot. The substitution closes the source body.
inductive Describes (s : Yuta.Typing.Sig) (terms : Names) : Object → Expr → Prop where
  | fn {σ : Sub} {caps : Rho} {g : Ctx} :
      TreeAt (Yuta.Typing.flat s) g (.lam k m A t) (.fn k m A t body) →
      caps.length = g.length →
      (∀ i x, caps[i]? = some (some x) → Says terms x.val (σ i)) →
      (∀ i, i < g.length → body.reads (i+1) = true → ∃ x, caps[i]? = some (some x)) →
      Describes s terms (.fn k m A t body caps) (.lam k m (Yuta.Metatheory.run σ A) (Yuta.Metatheory.run (up σ) t))
  | pair : Join S (.sigma b c A B) → Contents terms [b,c] fs [x,y] →
      Describes s terms (.pair b c fs) (.pack S x y)
  | node : s.find k = some f → f.shape.rows[j]? = some row →
      Contents terms ((row.fields.map (Field.binding k)).map Binder.mode) fs xs →
      Describes s terms (.node k j ((row.fields.map (Field.binding k)).map Binder.mode) fs)
        (.intro k j xs)

def TypedWorld (s : Yuta.Typing.Sig) (w : World) (terms ty : Names) :=
  ∀ (i : Nat) (o : Object), w[i]? = some o →
    Describes s terms o (terms i) ∧ Yuta.Typing.Types s [] (terms i) (ty i)

-- The compiler may subsequently append blocks and fill earlier reservations.
-- The code of this closure and every block it emitted must be present.
def closureCode (p : Program) (idx : Nat) (m : YutaUsage.Grant) (t : Tree) (caps : Rho) :=
  let cs := caps.filterMap id
  let env := caps.zipIdx.map fun (x,i) =>
    x.map (fun y => ((caps.take i).filterMap id |>.length,y.mode))
  ∃ before : Blocks,
    let (body,after) := (t.lower.code (Frag.extend [m] env)).run before
    idx = after.length ∧ before.length ≤ idx ∧
    (∀ j, before.length ≤ j → j < idx → p.blocks[j]? = after[j]?) ∧
    p.blocks[idx]? = some (body ++ Frag.cleanup (cs.length + if m.live then 1 else 0))

inductive Shape (p : Program) : Object → Kind → Prop where
  | fn : closureCode p idx m t caps → Shape p (.fn k m A src t caps) (.fn m idx)
  | pair : Shape p (.pair b c fs) .pair
  | node : Shape p (.node k j ms fs) (.node k j)

def Linked (p : Program) (w : World) (h : Heap) :=
  ∀ i b, cell h i = some b → ∃ o, w[i]? = some o ∧ Shape p o b.kind ∧ b.fields = o.slots

def HeapTyped (s : Yuta.Typing.Sig) (p : Program) (h : Heap) (terms ty : Names) :=
  ∃ w, TypedWorld s w terms ty ∧ Linked p w h

def Represents (s : Yuta.Typing.Sig) (p : Program) (h : Heap) (v : Value) (x : Expr) :=
  ∃ terms ty, HeapTyped s p h terms ty ∧ Says terms v x ∧
    ∀ i, Value.ptr i ∈ [v] ++ edges h → ∃ b, cell h i = some b

theorem HeapTyped.type {s p h terms ty i b} (q : HeapTyped s p h terms ty)
    (live : cell h i = some b) : Yuta.Typing.Types s [] (terms i) (ty i) := by
  obtain ⟨_,world,link⟩ := q
  obtain ⟨_,atBox,_⟩ := link i b live
  exact (world i _ atBox).2

theorem HeapTyped.uniqueType {s p h terms ty i b A} (q : HeapTyped s p h terms ty)
    (live : cell h i = some b) (other : Yuta.Typing.Types s [] (terms i) A) : Join (ty i) A :=
  Yuta.Typing.typeUnique (q.type live) other

-- These are proof goals, not assumptions of erasure or evaluation.
def Realizes (share : Nat → Prop) (p : Program) (a : World) (v : Value) :=
  ∃ hist, Finishes p hist v ∧
    ∀ n, Linked p a (heapOf (run n (init p))) ∧ Permitted share (run n (init p))

def BackEnd : Prop :=
  ∀ {r : Tree} {a : World} {v : Value} {share : Nat → Prop},
    Eval share [] [] r a [] v → Realizes share r.lower.program a v

def FrontEnd : Prop :=
  ∀ {D : Fams} {is : List Item} {t a u}, Tabled D → Built D is → Whole is →
    TermOK D (scope is) t a u →
    ∃ r world v terms τ w, TreeOf D.sig ((scope is).at_ t) r ∧
      Eval (shareAt D.sig τ) [] [] r world [] v ∧
      TypedWorld D.sig world terms τ ∧ Says terms v w ∧ Star ((scope is).at_ t) w

def Origin (s : Yuta.Typing.Sig) (t : Expr) (p : Program) (terms τ : Names) :=
  ∃ r world v, TreeOf s t r ∧ r.lower.program = p ∧
    Eval (shareAt s τ) [] [] r world [] v ∧ TypedWorld s world terms τ ∧
    ∀ n, Linked p world (heapOf (run n (init p)))

def Owned (s : Yuta.Typing.Sig) (t : Expr) (p : Program) :=
  ∃ terms τ, Origin s t p terms τ ∧ ∀ n,
    let state := run n (init p)
    HeapTyped s p (heapOf state) terms τ ∧ Permitted (shareAt s τ) state ∧
      ∀ i b, cell (heapOf state) i = some b → ¬ shareAt s τ i →
        b.refs = none ∧ incoming (heapOf state) (roots state) i = 1

def Guarantees (s : Yuta.Typing.Sig) (t : Expr) (p : Program) :=
  (∀ n e, run n (init p) ≠ .failed e) ∧
  (∀ n h v, run n (init p) = .done h v → ∀ i, (∃ b, cell h i = some b) ↔ Reach h [v] i) ∧
  (∃ n h v w nf, run n (init p) = .done h v ∧ Represents s p h v w ∧ Star t w ∧
    Star w nf ∧ (∃ k, ∀ m ≥ k, computeAt m t = .ok nf)) ∧ Scheduled p ∧ Owned s t p

end Yuta.Memory
