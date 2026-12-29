import Yuta.Surface.WasmMemory.BorrowEntry
import Yuta.Surface.WasmMemory.BorrowReturn

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}

-- Reattach the caller's ghost flags. No address, epoch or word changes.
def restoreFlag (ns : Bank) (x : Cell) : Cell :=
  {x with privateCell := ns.any fun y => y.ptr == x.ptr && y.privateCell}

theorem flag_old {x : Cell} (back : Backed h ns) (m : x ∈ ns) :
    restoreFlag ns (publish x) = x := by
  have flag : (ns.any fun y => y.ptr == x.ptr && y.privateCell) = x.privateCell := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨y,my,e,p⟩; rwa [bank_unique back.unique m my e.symm]
    · exact fun p => ⟨x,m,rfl,p⟩
  simp [restoreFlag,publish,flag]

theorem restore {k : IR.Kind} {base n} (g : Graph D base bs k n) :
    Graph D base (bs.map (restoreFlag ns)) k n := by
  induction g with
  | num => exact .num
  | byte => exact .byte
  | imm a b c => exact .imm a b c
  | @node k x j ws row m data head size _ ih =>
    exact .node (x := restoreFlag ns x) (List.mem_map_of_mem m) data head size ih

theorem unpublish (back : Backed h ns) (ans : Borrow.Answer D h (ns.map publish) ks out) :
    Borrow.Answer D h ns ks out := by
  cases out with
  | error => exact ans
  | ok pair =>
    obtain ⟨t,ys⟩ := pair
    obtain ⟨bs,g,vals⟩ := ans
    refine ⟨bs.map (restoreFlag ns),⟨⟨g.good,⟨?_,?_⟩⟩,g.frame,g.start,g.sizes,?_⟩,?_⟩
    · rw [List.map_map]; exact g.back.unique
    · intro x m
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      have live := g.back.valid y my
      refine ⟨live.live,live.gen,?_,live.words⟩
      intro priv ge
      obtain ⟨z,mz,ok⟩ := List.any_eq_true.mp priv
      obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp ok
      have e : z.ptr = y.ptr := beq_iff_eq.mp eq
      change t.outside y.ptr = false
      change t.entry ≤ y.ptr at ge
      rw [g.frame.entry,← e] at ge
      rw [g.frame.ext,← e]; exact (back.valid _ mz).internal yes ge
    · intro x m
      exact List.mem_map.mpr ⟨_,g.sub (List.mem_map_of_mem m),flag_old back m⟩
    · induction vals with
      | nil => exact .nil
      | cons hd _ ih =>
        refine .cons ⟨restore hd.1,hd.2.1,?_⟩ ih
        intro x m
        obtain ⟨y,mx,rfl⟩ := List.mem_map.mp m
        exact hd.2.2 y mx

-- No private cell can be reached by both ledgers.
theorem disjoint {xs ss : Bank} (back : Backed h ns) (internal : Internal xs)
    (sub : xs ⊆ ns) (inc : ss ⊆ ns) (pub : ∀ x ∈ ss, x.privateCell = false) :
    ∀ x ∈ xs, ∀ y ∈ ss, x.ptr ≠ y.ptr := by
  intro x m y n eq
  have e := internal x m
  rw [bank_unique back.unique (sub m) (inc n) eq,pub y n] at e
  contradiction

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
