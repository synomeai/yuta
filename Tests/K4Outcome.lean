import Tests.K4Open
import research.LinkedAllocation

namespace Yuta.K2.Tests.Outcome
open Conv Resources Open Mixed K1

-- A linear result encoded by its eliminator, with a type-level answer R.
-- ∀ R. (New ⊸ Old ⊸ R) → (Old ⊸ R) → R
-- The two handlers are reusable; the result closes over linear slots.
def old := onceTy
def fresh := onceF
-- The inner closure captures New and must therefore be one-shot.
def okTy : Term 1 :=
  .pi .many .linear (wk fresh) (.pi .once .linear (wk (wk old)) (.var 2))
def badTy : Term 1 := .pi .many .linear (wk old) (.var 1)
def status : Term 0 := .pi .once .ghostReuse (.univ 1)
  (.pi .once .reuse okTy (.pi .once .reuse (wk badTy) (.var 2)))

def selectOK (body : Term 5) : Term 2 := .lam .once .ghostReuse (.univ 1)
  (.lam .once .reuse (ren (fun _ => 0) okTy)
    (.lam .once .reuse (wk (ren (fun _ => 0) badTy)) body))
def granted := selectOK (.app (.app (.var 1) (.var 3)) (.var 4))
def denied : Term 1 := .lam .once .ghostReuse (.univ 1)
  (.lam .once .reuse (ren (fun _ => 0) okTy)
    (.lam .once .reuse (wk (ren (fun _ => 0) badTy)) (.app (.var 0) (.var 3))))
def ok : Term 0 := .lam .many .linear fresh
  (.lam .once .linear (wk old) (.app (.var 1) (.var 0)))
def bad : Term 0 := .lam .many .linear old (.var 0)
def consume : Term 0 := .lam .once .linear status
  (.app (.app (.app (.var 0) (wk old)) (wk ok)) (wk bad))

#guard (Conv.verify 12 onceResult granted (wk (wk status))).isSome
#guard (Conv.verify 12 rest denied (wk status)).isSome
#guard (Conv.verify 12 .nil consume (.pi .once .linear status (wk old))).isSome
#guard (Conv.compile 12 onceResult (.app (wk (wk consume)) granted)).isSome
#guard (Conv.compile 12 rest (.app (wk consume) denied)).isSome
#guard (Conv.check 12 onceResult (selectOK (.app (.var 0) (.var 4)))).isNone
def duplicate := selectOK (.app (.app (.var 1) (.var 3)) (.app (.var 3) (.var 4)))
#guard (Conv.infer 12 onceResult duplicate).isSome
#guard (Conv.check 12 onceResult duplicate).isNone
#guard (Conv.formed 12 (.bind .nil .reuse status)) == false

-- Feed the eliminator closed lambda stand-ins. Real addresses remain
-- in the separate packet semantics.
def supply : Term 0 := .lam .once .linear old (.var 0)
def success := inst (inst granted (wk supply)) idOnce
def failure := inst denied idOnce
#guard [success,failure].all fun v =>
  (Conv.compile 12 .nil (.app consume v)).bind (Code.run 16) == some rid

open Research.Linked Research.Ownership

def client := Ctx.bind .nil .linear status
def invoke : Term 1 := .app (wk consume) (.var 0)

def Covered (Γ : Ctx n) (a : Packet n) (x : Term n) :=
  ∃ T d p, Summary Γ (sub (fun _ => x) invoke) T d p ∧
    ∀ addr g, a.localRights addr = some g →
      ∃ i, a.slots i = ⟨addr,g⟩ ∧ d i = 1 ∧ ∀ j, (a.slots j).addr = addr → j = i

theorem plugClient {Γ : Ctx n} {a : Packet n} {frame : Rights}
    (s : Backed Γ a frame) {x X : Term n} {q : Plan n}
    (img : Accepted Γ x X q) (eq : Yuta.K2.Join X (sub (fun _ => x) (lookup client 0))) :
    Covered Γ a x := by
  have src : ∃ p, Accepted client invoke (wk old) p := by
    have e : (Conv.check 12 client invoke).map Prod.fst = some (wk old) := by decide
    obtain ⟨⟨_,p⟩,h,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨p,checkSound h⟩
  obtain ⟨_,_,h⟩ := src.imp (fun _ a => summary_iff.mp a)
  obtain ⟨v,f,o⟩ := img.use
  let M : Mat D n 1 := fun i _ => v i
  have w : Transport client Γ (fun _ => x) M (fun _ => q) := by
    refine ⟨?_,fun _ => f,?_⟩
    · intro i
      have e : i = 0 := by omega
      subst i; exact ⟨_,img.typed,eq⟩
    · intro i impossible
      have e : i = 0 := by omega
      subst i; contradiction
  have whole : ∀ d : Demand 1, OK (modes client) d → OK (modes Γ) (act M d) := by
    intro d good
    have one : d 0 = 1 := Within.exact
      (fun c => ⟨good.1 0 c,good.2 0 c⟩) (.inl rfl)
    have e : d = basis 0 := by
      funext i
      have z : i = 0 := by omega
      subst i; simp [basis,one]
    rw [e,act_basis]; exact o
  obtain ⟨_,_,summary,cells⟩ := Research.Linked.link s h w (whole _ h.ok)
  exact ⟨_,_,_,summary,cells⟩

theorem deliver {a : Packet 1} {frame : Rights} (s : Backed rest a frame) (p v : Nat) :
    match grant a p v with
    | .denied oldPacket => oldPacket = a ∧ Covered rest oldPacket denied
    | .granted out => Covered onceResult out granted ∧ Backed rest (pop out) frame ∧
        (pop out).slots = a.slots ∧ (pop out).localRights p = none := by
  have post := grantOK s (A := wk fresh) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) p v
  cases e : grant a p v with
  | denied packet =>
    rw [e] at post
    obtain ⟨eq,backed,_⟩ := post
    have accepted : ∃ q, Accepted rest denied (wk status) q := by
      have h : (Conv.check 12 rest denied).map Prod.fst = some (wk status) := by decide
      obtain ⟨⟨_,q⟩,g,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨q,checkSound g⟩
    obtain ⟨_,img⟩ := accepted
    exact ⟨eq,plugClient backed img (.refl _)⟩
  | granted packet =>
    rw [e] at post
    obtain ⟨backed,head,tail,_⟩ := post
    have accepted : ∃ q, Accepted onceResult granted (wk (wk status)) q := by
      have h : (Conv.check 12 onceResult granted).map Prod.fst = some (wk (wk status)) := by decide
      obtain ⟨⟨_,q⟩,g,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨q,checkSound g⟩
    obtain ⟨_,img⟩ := accepted
    obtain ⟨safe,gone,_⟩ := popOK backed
    rw [head] at gone
    exact ⟨plugClient backed img (.refl _),safe,funext tail,gone⟩

-- Both branches are inhabited with the same incoming caller.
def start : Packet 1 := ⟨put empty 0 ⟨0,some 3⟩,ticket 0 0,fun _ => ⟨0,0⟩⟩
theorem startOK : Backed rest start noneHeld := by
  have e : alloc empty noneHeld 0 3 = some (start.heap,start.localRights) := rfl
  refine ⟨contextSound (fuel := 8) rfl,(allocValid initial e).1,?_,fun _ => rfl,
    fun i j _ => by omega,?_⟩
  · intro i; have : i = 0 := by omega
    subst i; rfl
  · intro p g h
    by_cases z : p = 0
    · subst p
      change some 0 = some g at h
      cases h; exact ⟨0,rfl⟩
    · simp [start,Research.Ownership.ticket,put,z,noneHeld] at h

example : grant start 0 7 = .denied start := rfl
example : ∃ out, grant start 1 7 = .granted out ∧
    (pop out).slots = start.slots ∧ ((pop out).heap 1).gen = 1 :=
  ⟨_,rfl,rfl,rfl⟩

-- Compare the actual projected client before closing the slots.
def newOld : Code 2 := .app (.var 0) (.var 1)
def justOld : Code 1 := .var 0
#guard (Conv.compile 12 onceResult (.app (wk (wk consume)) granted)).bind
  (Code.run 16) == some newOld
#guard (Conv.compile 12 rest (.app (wk consume) denied)).bind
  (Code.run 16) == some justOld


-- Tiny external ABI. The fresh slot is a one-shot release operation;
-- applying it to the original handle frees the head and returns the tail.
-- Unknown code shapes fail closed. No primitive is added to Code.step.
def runReply : Reply 1 → Option (Packet 1)
  | .denied a =>
    let out := (Conv.compile 12 rest (.app (wk consume) denied)).bind (Code.run 16)
    if out == some justOld then some a else none
  | .granted a =>
    let out := (Conv.compile 12 onceResult (.app (wk (wk consume)) granted)).bind (Code.run 16)
    if out == some newOld then some (pop a) else none

theorem returnOld {a : Packet 1} {frame : Rights} (s : Backed rest a frame) (p v : Nat) :
    ∃ ret, runReply (grant a p v) = some ret ∧ Backed rest ret frame ∧
      ret.slots = a.slots ∧ ret.localRights = a.localRights ∧
      (∀ i, i ≠ p → ret.heap i = a.heap i) ∧
      (if (a.heap p).value.isSome then ret = a else
        ret.heap p = ⟨(a.heap p).gen + 1,none⟩) := by
  have post := grantOK s (A := wk fresh) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) p v
  cases e : grant a p v with
  | denied packet =>
    rw [e] at post
    obtain ⟨rfl,_,busy⟩ := post
    exact ⟨_,rfl,s,rfl,rfl,fun _ _ => rfl,by simp [busy]⟩
  | granted packet =>
    rw [e] at post
    obtain ⟨backed,head,tail,_,untouched,_⟩ := post
    obtain ⟨safe,_,gen⟩ := popOK backed
    have sameSlots : (pop packet).slots = a.slots := funext tail
    have sameRights : (pop packet).localRights = a.localRights := by
      funext i
      cases h : a.localRights i with
      | some g =>
        obtain ⟨j,slot⟩ := s.complete _ _ h
        have rhs := safe.holds j
        rw [sameSlots,slot] at rhs
        exact rhs
      | none =>
        cases z : (pop packet).localRights i with
        | none => rfl
        | some g =>
          obtain ⟨j,slot⟩ := safe.complete _ _ z
          rw [sameSlots] at slot
          have rhs := s.holds j
          rw [slot] at rhs
          have bad : (none : Option Gen) = some g := h.symm.trans rhs
          contradiction
    have vacant : (a.heap p).value.isSome = false := by
      cases z : (a.heap p).value with
      | none => rfl
      | some val => simp [grant,alloc,z] at e
    refine ⟨pop packet,rfl,safe,sameSlots,sameRights,?_,?_⟩
    · intro i ne
      simp [pop,free,head,put,ne,untouched i ne]
    · rw [head] at gen
      simp only [vacant,Bool.false_eq_true,ite_false]
      have h : ((pop packet).heap p).gen = (a.heap p).gen + 1 := gen
      rw [← h]
      simp [pop,free,head,put]

end Yuta.K2.Tests.Outcome
