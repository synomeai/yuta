import Yuta.Surface_Reread

/-! Evidence for the operational boundary. What a program still needs is its
context `Γ`: the holes that its authors owe, and those that a Spec leaves to
others. Three types say how much of `Γ` is left, and each is made from the one
before by one check:

- `Readable`: `prepare` reads it, and anything may be open. What compares Specs
  takes this.
- `CheckedWorld`: its authors owe nothing, and it was read again. A hole of a
  Spec may still be open. What runs or compiles single functions takes this.
- `Closed` (Yuta/Surface_Closed.lean): `Γ = ·`. What applies the functions to values from outside takes this.

A builder determines which assumptions may remain open. -/
namespace Surface
abbrev Builder := List Spec → Err World

/-- Modules that `prepare` can read. -/
structure Readable (prepare : Builder) where
  modules : List Spec
  reads : ∃ b, prepare modules = .ok b

def readable (prepare : Builder) (all : List Spec) : Err (Readable prepare) :=
  match made : prepare all with
  | .error e => .error e
  | .ok b => .ok ⟨all,b,made⟩

def Approved (prepare : Builder) (all : List Spec) (b : World) :=
  prepare all = .ok b ∧ b.holes = [] ∧ Reread.everything all b = .ok ()

/-- Every successful reread supplies the full source, even for open Specs. -/
theorem Approved.written {prepare all b} (ok : Approved prepare all b) :
    ∃ ms, b.core.written all = .ok ms :=
  (Reread.readResult ok.2.2).1

/-- A standalone reread can also validate a joint world. Approval for
a particular builder pins down every step, even when no step is stored. -/
theorem Approved.history_unique {prepare all a b}
    (ha : Approved prepare all a) (hb : Approved prepare all b) : a.history = b.history :=
  congrArg World.history (Except.ok.inj (ha.1.symm.trans hb.1))

/-- Only the world is relevant after checking. Trial worlds and the proof
that each was read are not carried into execution. -/
structure CheckedWorld (prepare : Builder) (all : List Spec) where
  world : World
  valid : ∃ b, Approved prepare all b ∧ b.core = world

def CheckedWorld.readable {prepare : Builder} {all : List Spec} (c : CheckedWorld prepare all) : Readable prepare :=
  ⟨all,c.valid.imp fun _ h => h.1.1⟩

/-- A hole that is still open stops the calls that need it, and no others. -/
def CheckedWorld.run {prepare : Builder} {all : List Spec} (c : CheckedWorld prepare all) (key : String) (inputs : List String) : Err String :=
  c.world.run key inputs

def CheckedWorld.runParsed {prepare : Builder} {all : List Spec}
    (c : CheckedWorld prepare all) (key : String) (inputs : List Syn) : Err String :=
  c.world.runWith key inputs .ok

def release {prepare : Builder} {all : List Spec}
    (b : {b // Approved prepare all b}) : CheckedWorld prepare all :=
  ⟨b.val.core,b.val,b.property,rfl⟩

def unfinished (lines : List String) : String := "unfinished\n" ++ "\n".intercalate lines

def finishBuild (prepare : Builder) (all : List Spec) (b : World) (made : prepare all = .ok b) :
    Err {out // Approved prepare all out} :=
  match pending : b.holes with
  | h::_ => .error (unfinished [h.show])
  | [] => match read : Reread.everything all b with
    | .error e => .error e
    | .ok () => .ok ⟨b,made,pending,read⟩

def certify (prepare : Builder) (all : List Spec) : Err {b // Approved prepare all b} :=
  match made : prepare all with
  | .error e => .error e
  | .ok b => finishBuild prepare all b made

theorem certify_error {prepare : Builder} {all : List Spec} {msg}
    (h : prepare all = .error msg) : certify prepare all = .error msg := by
  unfold certify
  split <;> rename_i eq <;> rw [h] at eq <;> cases eq
  rfl

theorem certify_ok {prepare : Builder} {all : List Spec} {b}
    (h : prepare all = .ok b) : certify prepare all = finishBuild prepare all b h := by
  unfold certify
  split <;> rename_i eq <;> rw [h] at eq <;> cases eq
  rfl

theorem certify_iff (prepare : Builder) (all : List Spec) (b : World) :
    (∃ r, certify prepare all = .ok r ∧ r.val = b) ↔ Approved prepare all b := by
  constructor
  · rintro ⟨r,_,rfl⟩; exact r.property
  · rintro ⟨made,pending,read⟩
    rw [certify_ok made]
    unfold finishBuild
    split
    · rename_i h; simp [pending] at h
    · split
      · rename_i h; simp [read] at h
      · exact ⟨_,rfl,rfl⟩

/-- Retain replay evidence for incremental checking. -/
def accept (all : List Spec) : Err World := Except.map Subtype.val (certify build all)

theorem accept_iff {ms b} : accept ms = .ok b ↔ Approved build ms b := by
  rw [← certify_iff]
  unfold accept
  cases certify build ms <;> simp [Except.map]

/-- Check the same public scopes in independently chosen blocks. -/
def acceptBy (p : Partition FillerScope) (all : List Spec) : Err World :=
  (certify (buildBy p) all).map Subtype.val

theorem accept_independent (p : Partition FillerScope) : acceptBy p = accept := by
  funext all
  rw [acceptBy,build_independent]
  rfl

end Surface
