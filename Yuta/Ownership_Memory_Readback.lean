import Yuta.Ownership_Memory_Contract

/-! Read back the full first-order data tree. Annotations and erased
fields are not observable. The heap relation does not mention types. -/
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Model

inductive Data where
  | pair (xs : List Data)
  | node (k : String) (j : Nat) (xs : List Data)
  deriving Repr

mutual
inductive View (s : Yuta.Typing.Sig) : Expr → Data → Prop where
  | pair : Join S (.sigma b c A B) → ViewArgs s [b,c] [x,y] ds →
      View s (.pack S x y) (.pair ds)
  | node : s.find k = some f → f.shape.rows[j]? = some row →
      ViewArgs s ((row.fields.map (Field.binding k)).map Binder.mode) xs ds →
      View s (.intro k j xs) (.node k j ds)
inductive ViewArgs (s : Yuta.Typing.Sig) : List YutaUsage.Grant → List Expr → List Data → Prop where
  | nil : ViewArgs s [] [] []
  | skip : m.live = false → ViewArgs s ms xs ds → ViewArgs s (m::ms) (x::xs) ds
  | keep : m.live = true → View s x d → ViewArgs s ms xs ds →
      ViewArgs s (m::ms) (x::xs) (d::ds)
end

inductive Reads (h : Heap) : Value → Data → Prop where
  | pair : cell h i = some b → b.kind = .pair → Paired (fun s : Slot => Reads h s.val) b.fields ds →
      Reads h (.ptr i) (.pair ds)
  | node : cell h i = some b → b.kind = .node k j → Paired (fun s : Slot => Reads h s.val) b.fields ds →
      Reads h (.ptr i) (.node k j ds)

abbrev ReadFields (h : Heap) := Paired (fun s : Slot => Reads h s.val)

theorem Reads.unique {h v d} (p : Reads h v d) : ∀ {e}, Reads h v e → d = e := by
  induction p using Reads.rec
    (motive_2 := fun xs ds _ => ∀ {es}, ReadFields h xs es → ds = es) with
  | pair f k _ ih | node f k _ ih =>
    intro _ q
    cases q with
    | pair g l r | node g l r =>
      cases f.symm.trans g
      cases k.symm.trans l
      all_goals rw [ih r]
  | nil => rename_i q; cases q; rfl
  | cons _ _ l r =>
    rename_i q
    cases q with
    | cons x y => rw [l x,r y]

/-- Readback only follows pointers covered by the invariant.  Unreachable
cells may differ between the heaps. -/
theorem Reads.preserve {src dst : Heap} {P : Nat → Prop} {v d}
    (read : Reads src v d)
    (link : ∀ i b, P i → cell src i = some b →
      cell dst i = some b ∧ ∀ j, Value.ptr j ∈ vals b.fields → P j)
    (root : ∀ i, v = .ptr i → P i) : Reads dst v d := by
  induction read using Reads.rec
    (motive_2 := fun xs ds _ => (∀ j, Value.ptr j ∈ vals xs → P j) → ReadFields dst xs ds) with
  | pair hit k _ ih =>
    obtain ⟨z,h⟩ := link _ _ (root _ rfl) hit
    exact .pair z k (ih h)
  | node hit k _ ih =>
    obtain ⟨z,h⟩ := link _ _ (root _ rfl) hit
    exact .node z k (ih h)
  | nil => exact .nil
  | cons _ _ l r =>
    rename_i owns
    exact .cons (l fun i e => owns i (by simp [vals,e])) (r fun i m => owns i (.tail _ m))

theorem Shape.pairKind {p b c fs k} (q : Shape p (.pair b c fs) k) : k = .pair := by
  cases q; rfl

theorem Shape.nodeKind {p a j ms fs k} (q : Shape p (.node a j ms fs) k) : k = .node a j := by
  cases q; rfl

theorem View.read {s t d} (v : View s t d) {h : Heap} {p terms ty}
    (typed : HeapTyped s p h terms ty)
    (children : ∀ i, Value.ptr i ∈ edges h → ∃ b, cell h i = some b) :
    ∀ {x}, Says terms x t → (∀ i, x = .ptr i → ∃ b, cell h i = some b) → Reads h x d := by
  obtain ⟨w,tw,link⟩ := typed
  induction v using View.rec
    (motive_2 := fun ms xs ds _ => ∀ {fs}, Contents terms ms fs xs →
      (∀ y ∈ vals fs, y ∈ edges h) → ReadFields h fs ds) with
  | pair j _ ih =>
    intro x says live
    generalize eq : Expr.pack _ _ _ = t at says
    cases says with
    | @address i =>
      obtain ⟨b,e⟩ := live i rfl
      obtain ⟨o,m,k,f⟩ := link _ _ e
      have desc := (tw _ _ m).1
      rw [← eq] at desc
      cases desc with
      | pair j' fs =>
        obtain ⟨rfl,rfl,_⟩ := (j.symm.trans j').sigma
        refine .pair e k.pairKind (ih (by rw [f]; exact fs) (fun _ => fieldEdge e))
    | _ => contradiction
  | node key row _ ih =>
    intro x says live
    generalize eq : Expr.intro _ _ _ = t at says
    cases says with
    | @address i =>
      obtain ⟨b,e⟩ := live i rfl
      obtain ⟨o,m,k,f⟩ := link _ _ e
      have desc := (tw _ _ m).1
      rw [← eq] at desc
      cases desc with
      | node key' row' fs =>
        cases key.symm.trans key'
        cases row.symm.trans row'
        refine .node e k.nodeKind (ih (by rw [f]; exact fs) (fun _ => fieldEdge e))
    | _ => contradiction
  | nil => rename_i q _; cases q; exact .nil
  | skip off _ ih =>
    rename_i q sub
    cases q with
    | skip _ r => exact ih r sub
    | keep yes => simp [yes] at off
  | keep yes _ _ l r =>
    rename_i q sub
    cases q with
    | skip off => simp [yes] at off
    | keep _ z rest =>
      exact .cons (l z (fun i e => children i (sub _ (by rw [← e]; exact .head _))))
        (r rest (fun y m => sub y (.tail _ m)))

theorem Represents.read {s p h v t d} (r : Represents s p h v t) (view : View s t d) :
    Reads h v d := by
  obtain ⟨_,_,typed,says,live⟩ := r
  exact view.read typed (fun i m => live i (.tail _ m)) says (fun i z => live i (by simp [z]))

theorem Represents.unique {s p h v t d u e} (r : Represents s p h v t) (x : View s t d)
    (q : Represents s p h v u) (y : View s u e) : d = e :=
  (r.read x).unique (q.read y)

end Yuta.Memory
