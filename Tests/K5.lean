import research.K5

namespace Research.K5.Tests
open Ownership Linked Yuta.K2 Yuta.K2.Conv Yuta.K2.Conv.Strategy

theorem ready : Backed (ctx 0) K5.initial noneHeld := by
  refine ⟨.bind .nil (S := .univ 1) (Conv.sound (fuel := 8) rfl)
    (Path.refl (a := .univ 1)) ⟨_,.refl,rfl⟩,?_,fun i => by rw [show i = 0 by omega]; rfl,fun _ => rfl,?_,?_⟩
  · intro i
    by_cases h : i = 7
    · subst i; exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨by simp [K5.initial,ticket,put,noneHeld,h],
      by simp [K5.initial,active,write,empty,put,noneHeld,h]⟩
  · exact fun i j _ => by omega
  · intro p g h
    by_cases hp : p = 7
    · subst p
      change some 0 = some g at h
      cases h; exact ⟨0,rfl⟩
    · simp [K5.initial,ticket,put,noneHeld,hp] at h

def client := scratch (Arg.mk true true) 42
def issue (g : Goal) (w e t : Provider) :=
  match build g w e t .name client with
  | .error i => some i
  | .ok _ => none

example : issue .available .direct .direct .preflight = some .route := rfl
example : issue .available .direct .preflight .direct = some .evidence := rfl
example : issue .restore .redirect .redirect .redirect = some .location := rfl
example : issue .restore .unreliable .unreliable .unreliable = some .release := rfl
example : issue .available .refuse .refuse .refuse = some .availability := rfl
example : issue .restore .refuse .refuse .refuse = none := rfl

def checkTrace (g : Goal) (w : Provider) (s : Policy) (t : Program Arg 0) : Option (List Event × Handle × Nat) :=
  match build g w w w s t with
  | .error _ => none
  | .ok img => (img.run K5.initial).map fun o => (o.1,o.2.slots 0,(o.2.heap 5).gen)

example : checkTrace .available .direct .name client =
    some ([.alloc .direct 5 42 (some ⟨5,0⟩),.free .direct ⟨5,0⟩],⟨7,0⟩,1) := rfl
example : checkTrace .available .preflight .value (scratch ⟨true,false⟩ 42) =
    some ([.alloc .preflight 5 42 (some ⟨5,0⟩),.free .preflight ⟨5,0⟩],⟨7,0⟩,1) := rfl
example : checkTrace .available .preflight .value (scratch ⟨false,true⟩ 42) =
    some ([.alloc .preflight 7 42 none],⟨7,0⟩,0) := rfl
example : checkTrace .restore .refuse .name client =
    some ([.alloc .refuse 5 42 none],⟨7,0⟩,0) := rfl

-- Even a discarded result must leave both effects, in order.
def twice : Program Arg 0 :=
  .alloc ⟨true,false⟩ 9 (.free client) .ret
example : checkTrace .available .direct .value twice =
    some ([.alloc .direct 5 9 (some ⟨5,0⟩),.free .direct ⟨5,0⟩,
      .alloc .direct 5 42 (some ⟨5,1⟩),.free .direct ⟨5,1⟩],⟨7,0⟩,2) := rfl

def granted : Packet 2 :=
  ⟨write K5.initial.heap 5 42,put K5.initial.localRights 5 (some 0),
    Fin.cases ⟨5,0⟩ K5.initial.slots⟩
example : request .direct K5.initial 5 42 = .granted granted := rfl
example : dropHead .direct granted ⟨7,0⟩ = none := rfl
example : dropHead .direct granted ⟨5,1⟩ = none := rfl
example : dropHead .direct (pop granted) ⟨5,0⟩ = none := rfl
example : dropHead .direct {granted with heap := (pop granted).heap} ⟨5,0⟩ = none := rfl
example : exec .unreliable address client K5.initial = none := rfl

example : ¬ Laws .restore .unreliable := by
  intro law
  have post := grantOK ready (A := slotTy) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) 5 42
  rw [show grant K5.initial 5 42 = .granted granted from rfl] at post
  have h := law.release post.1
  change (none : Option (Packet 1)) = some _ at h
  contradiction

example : ¬ Laws .available .refuse := by
  intro law
  have eq := (law.alloc K5.initial 5 42).resolve_right (by simp)
  change Reply.denied _ = Reply.granted _ at eq
  contradiction

def missing : Term 0 := .app (.lam .once .reuse (.univ 1) (wk (selector true))) (.univ 0)
#guard (Conv.check 10 .nil missing).isSome
example : project .name missing = none := rfl
example : project .value missing = none := rfl
example : emitProgram .name client ≠ some (scratch 7 42) := by
  rw [emits]
  intro h
  have bad : (5 : Nat) = 7 := (Program.alloc.inj (Option.some.inj h)).1
  contradiction

end Research.K5.Tests
