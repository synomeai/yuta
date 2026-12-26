import Yuta.Surface.Reread

/-! Evidence for the operational boundary. A builder determines which
assumptions may remain open. Passing rereading does not by itself prove
the semantic statement Meaning.Target.Faithful. -/
namespace Surface
abbrev Builder := List Module → Err Built

def Approved (prepare : Builder) (all : List Module) (b : Built) :=
  prepare all = .ok b ∧ b.owed = [] ∧ Reread.everything all b = .ok ()

/-- Only the world is relevant after checking. Trial worlds and the proof
that each was read are not carried into execution. -/
structure CheckedWorld (prepare : Builder) (all : List Module) where
  world : World
  valid : ∃ b, Approved prepare all b ∧ b.world = world

def release {prepare : Builder} {all : List Module}
    (b : {b // Approved prepare all b}) : CheckedWorld prepare all :=
  ⟨b.val.world,b.val,b.property,rfl⟩

def finishBuild (prepare : Builder) (all : List Module) (b : Built) (made : prepare all = .ok b) :
    Err {out // Approved prepare all out} :=
  match pending : b.owed with
  | h::_ => .error s!"unfinished\n{h.show}"
  | [] => match read : Reread.everything all b with
    | .error e => .error e
    | .ok () => .ok ⟨b,made,pending,read⟩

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
      unfold finishBuild
      split
      · rename_i h; simp [pending] at h
      · split
        · rename_i h; simp [read] at h
        · exact ⟨_,rfl,rfl⟩

/-- Backwards-compatible API for clients inspecting the full build. -/
def accept (all : List Module) : Err Built := Except.map Subtype.val (certify build all)
end Surface
