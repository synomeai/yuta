import Yuta.Surface.Approval
import Yuta.Surface.Feed

/-! Programs in which nothing is open, for what applies their functions to
values from outside (`Surface.Approval`). -/
namespace Surface

/-- A checked program in which nothing is open. -/
structure Closed (prepare : Builder) (all : List Module) extends CheckedWorld prepare all where
  whole : OneContext.Whole world.env.kernel.module.items

def CheckedWorld.close {prepare : Builder} {all : List Module} (c : CheckedWorld prepare all) : Err (Closed prepare all) :=
  if whole : c.world.env.kernel.module.items.all (·.body.isSome) = true then .ok {c with whole := List.all_eq_true.mp whole}
  else .error (match openHoles all with | h::_ => s!"nothing fills {h.2}" | [] => "a hole is open")

/-- A closed term as a value of the machine. The kernel checks it, here and nowhere else. -/
def Closed.load {prepare : Builder} {all : List Module} (c : Closed prepare all) (t ty : UK2.Expr) : Err (Fed c.world.env.kernel) :=
  Fed.load _ c.whole t ty

/-- A function of the program as a value of the machine. -/
def Closed.fn {prepare : Builder} {all : List Module} (c : Closed prepare all) (key : String) : Err (Fed c.world.env.kernel) := do
  let some e := c.world.fns.lookup key | throw s!"no function {key}"
  let .done f := e.state | throw s!"{key} is not finished"
  c.load (.global f.key) f.ty

/-- The completion check on the execution path supplies the last
condition of acceptedWith, for any builder that passed approval. -/
theorem Closed.preserves {prepare : Builder} {all : List Module} (c : Closed prepare all) :
    ∃ b ms, prepare all = .ok b ∧ b.world = c.world ∧
      c.world.written all = .ok ms ∧ Reread.Preserves ms b := by
  obtain ⟨b,⟨made,_,read⟩,eq⟩ := c.valid
  have whole : Reread.Whole b.world := by
    rw [eq]
    exact List.all_eq_true.mpr c.whole
  unfold Reread.everything at read
  cases written : b.world.written all with
  | error e =>
    unfold Reread.everythingWith at read
    rw [written] at read
    obtain ⟨_,_,read⟩ := Reread.passed read
    cases read
  | ok ms =>
    exact ⟨b,ms,made,eq,by rw [← eq]; exact written,Reread.acceptedWith _ written read whole⟩

#print axioms Closed.preserves
end Surface
