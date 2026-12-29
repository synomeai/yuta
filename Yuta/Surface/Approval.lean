import Yuta.Surface.Reread

/-! Evidence for the operational boundary. What a program still needs is its
context `Γ`: the holes that its authors owe, and those that a Spec leaves to
others. Three types say how much of `Γ` is left, and each is made from the one
before by one check:

- `Readable`: `prepare` reads it, and anything may be open. What compares Specs
  takes this.
- `CheckedWorld`: its authors owe nothing, and it was read again. A hole of a
  Spec may still be open. What runs or compiles single functions takes this.
- `Closed` (Yuta/Surface/Closed.lean): `Γ = ·`. What applies the functions to values from outside takes this.

A builder determines which assumptions may remain open. -/
namespace Surface
abbrev Builder := List Module → Err Built

/-- Modules that `prepare` can read. -/
structure Readable (prepare : Builder) where
  modules : List Module
  reads : ∃ b, prepare modules = .ok b

def readable (prepare : Builder) (all : List Module) : Err (Readable prepare) :=
  match made : prepare all with
  | .error e => .error e
  | .ok b => .ok ⟨all,b,made⟩

def Approved (prepare : Builder) (all : List Module) (b : Built) :=
  prepare all = .ok b ∧ b.owed = [] ∧ Reread.everything all b = .ok ()

/-- Only the world is relevant after checking. Trial worlds and the proof
that each was read are not carried into execution. -/
structure CheckedWorld (prepare : Builder) (all : List Module) where
  world : World
  valid : ∃ b, Approved prepare all b ∧ b.world = world

def CheckedWorld.readable {prepare : Builder} {all : List Module} (c : CheckedWorld prepare all) : Readable prepare :=
  ⟨all,c.valid.imp fun _ h => h.1.1⟩

/-- A hole that is still open stops the calls that need it, and no others. -/
def CheckedWorld.run {prepare : Builder} {all : List Module} (c : CheckedWorld prepare all) (key : String) (inputs : List String) : Err String :=
  c.world.run key inputs

def release {prepare : Builder} {all : List Module}
    (b : {b // Approved prepare all b}) : CheckedWorld prepare all :=
  ⟨b.val.world,b.val,b.property,rfl⟩

def finishBy (reader : List Module → Built → Bool → Err Unit) (eq : reader = @Reread.everything)
    (prepare : Builder) (all : List Module) (b : Built) (made : prepare all = .ok b) :
    Err {out // Approved prepare all out} :=
  match pending : b.owed with
  | h::_ => .error s!"unfinished\n{h.show}"
  | [] => match read : reader all b true with
    | .error e => .error e
    | .ok () => .ok ⟨b,made,pending,by rw [eq] at read; exact read⟩

def finishBuild := finishBy (@Reread.everything) rfl

def certify (prepare : Builder) (all : List Module) : Err {b // Approved prepare all b} :=
  match made : prepare all with
  | .error e => .error e
  | .ok b => finishBuild prepare all b made

theorem certify_iff (prepare : Builder) (all : List Module) (b : Built) :
    (∃ r, certify prepare all = .ok r ∧ r.val = b) ↔ Approved prepare all b := by
  constructor
  · rintro ⟨r,_,rfl⟩; exact r.property
  · rintro ⟨made,pending,read⟩
    unfold certify
    split
    · rename_i h; simp [made] at h
    · rename_i out h
      have eq := Except.ok.inj (h.symm.trans made)
      subst out
      unfold finishBuild finishBy
      split
      · rename_i h; simp [pending] at h
      · split
        · rename_i h; simp [read] at h
        · exact ⟨_,rfl,rfl⟩

/-- Backwards-compatible API for clients inspecting the full build. -/
def accept (all : List Module) : Err Built := Except.map Subtype.val (certify build all)

end Surface
