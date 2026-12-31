import Arena

/-! Structural weakening can precede an introduction whose operands
occupy a disjoint prefix. This is a local law, not a code scanning pass. -/
namespace Arena.EarlyDrop
open Yuta.Memory Yuta.Memory.Model

def two {S : Type} (st : Storage S) (bs : Blocks) (a : S) (xs : Stack) (ops : List Op) :=
  (dispatch st bs ⟨a,xs,ops⟩).bind (dispatch st bs)

open scoped CommonStep.Machine.Rules in
theorem before {S : Type} (st : Storage S) (bs : Blocks) (a : S)
    {op kind ms} (builds : Build op kind ms) (args left right : Stack)
    (x : Slot) (ops : List Op)
    (len : args.length = (ms.filter YutaUsage.Grant.live).length) :
    two st bs a (args ++ (left ++ x::right)) (op :: .drop (1+left.length) :: ops) =
    two st bs a (args ++ (left ++ x::right))
      (.drop (args.length + left.length) :: op :: ops) := by
  have erase : (args ++ (left ++ x::right)).eraseIdx (args.length + left.length) =
      args ++ (left ++ right) := by
    rw [← List.append_assoc,← List.length_append,List.eraseIdx_append]
    simp
  cases builds <;>
    simp [two,dispatch,build,erase,← len,paint_append len,List.eraseIdx_append,Nat.add_comm 1]

-- Preserve the typed path, including the identical continuation and history.
-- Drop weakens the context. It does not by itself free a borrowed pointer.
theorem path {share : Nat → Prop} {bs : Blocks} {a : History} {e : Config}
    {op kind ms mode v} (builds : Build op kind ms) (args left right : Stack)
    (ops : List Op) (len : args.length = (ms.filter YutaUsage.Grant.live).length)
    (live : ∀ x ∈ args, x.mode.live = true)
    (weak : mode = reuse ∨ mode = .index)
    (slots : SlotsOK share (args ++ (left ++ ⟨mode,v⟩::right)))
    (after : SlotsOK share (⟨linear,.ptr a.length⟩::(left ++ right)))
    (rest : Path share bs ⟨a ++ [(kind,paint (ms.filter YutaUsage.Grant.live) args)],
      ⟨linear,.ptr a.length⟩::(left ++ right),ops⟩ e) :
    Path share bs ⟨a,args ++ (left ++ ⟨mode,v⟩::right),
      .drop (args.length + left.length) :: op :: ops⟩ e := by
  have kept : SlotsOK share (args ++ (left ++ right)) := by
    intro y mem
    apply slots y
    simp only [List.mem_append,List.mem_cons] at mem ⊢
    grind
  refine .cons (d := ⟨a,args ++ (left ++ right),op :: ops⟩) ?_ kept
    (.cons (.new builds len live) after rest)
  rw [← List.append_assoc,← List.append_assoc,← List.length_append]
  exact .drop weak

#print axioms before
#print axioms path
end Arena.EarlyDrop
