import Yuta.Kernel.Memory.Direct

/-! Remember reusable roots and follow their fields towards older boxes.
The decoder receives no type information or external address mask. -/
namespace Yuta.Memory
open Model

abbrev Tags := Nat → Bool

def spread (h : Heap) (seed : Tags) (i : Nat) : Bool :=
  seed i || (List.range h.length).any fun j =>
    if i < j ∧ j < h.length then
      (fields (cell h j)).contains (.ptr i) && spread h seed j
    else false
termination_by h.length - i
decreasing_by omega

def rootsAt (s : Frame) (i : Nat) :=
  s.stack.any fun x => x.mode == reuse && x.val == .ptr i

def updateTags (old : Tags) : State → Tags
  | .active s => spread s.heap (fun i => old i || rootsAt s i)
  | _ => old

def tagged (p : Program) : Nat → State × Tags
  | 0 => (init p,fun _ => false)
  | n+1 =>
    let (s,old) := tagged p n
    let tags := updateTags old s
    (fastStep (fun i => !tags i) s,tags)

variable {h : Heap} {seed : Tags} {i : Nat} {s : State} {share : Nat → Prop}

theorem spread.seeded (hit : seed i = true) : spread h seed i = true := by
  rw [spread,hit]; rfl

theorem spread.sound {i : Nat} (children : Children share h)
    (valid : ∀ i, seed i = true → share i) (hit : spread h seed i = true) : share i := by
  rw [spread,Bool.or_eq_true,List.any_eq_true] at hit
  rcases hit with yes | ⟨j,_,q⟩
  · exact valid i yes
  split at q
  · obtain ⟨mem,tag⟩ := Bool.and_eq_true _ _ |>.mp q
    have parent := spread.sound children valid tag
    cases e : cell h j with
    | none => simp [e,fields] at mem
    | some b =>
      apply children j b e parent i
      simpa [e,fields] using mem
  · contradiction
termination_by h.length - i
decreasing_by omega

theorem updateTags.sound (policy : Permitted share s)
    (prev : ∀ i, seed i = true → share i) : ∀ i, updateTags seed s i = true → share i := by
  cases s with
  | active f =>
    intro i tag
    refine spread.sound policy.2 ?_ tag
    intro j z
    simp only [Bool.or_eq_true,rootsAt,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at z
    rcases z with old | ⟨x,m,r,v⟩
    · exact prev _ old
    · exact policy.1 x m r j v
  | _ => exact prev

theorem updateTags.policy {a r} (ledger : Ledger a (heapOf s) r) (seed : Tags) :
    Permitted (fun i => updateTags seed s i = true) s := by
  cases s with
  | active f =>
    constructor
    · intro x m r i v
      apply spread.seeded
      simp only [Bool.or_eq_true,rootsAt,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
      exact .inr ⟨x,m,r,v⟩
    · intro j b e tag i mem
      have older := (ledger.matchBox j b e).2.2 i mem
      have lt := (List.getElem?_eq_some_iff.mp (getCell e)).choose
      rw [updateTags,spread,Bool.or_eq_true,List.any_eq_true]
      refine .inr ⟨j,List.mem_range.mpr lt,?_⟩
      rw [ite_eq_left ⟨older,lt⟩,Bool.and_eq_true]
      exact ⟨by simpa [e,fields] using mem,tag⟩
  | _ => trivial

theorem updateTags.widen (prev : Private (fun i => seed i = true) (heapOf s)) :
    Private (fun i => updateTags seed s i = true) (heapOf s) := by
  intro i b e no
  apply prev _ _ e
  intro tag
  apply no
  cases s with
  | active => exact spread.seeded (by simp [tag])
  | _ => exact tag

theorem taggedAgreement {p : Program} (plan : Scheduled p)
    (policy : ∀ n, Permitted share (run n (init p))) (n : Nat) :
    (tagged p n).1 = run n (init p) ∧
    Private (fun i => (tagged p n).2 i = true) (heapOf (run n (init p))) ∧
    ∀ i, (tagged p n).2 i = true → share i := by
  induction n with
  | zero =>
    refine ⟨rfl,?_,?_⟩
    · intro i b e; simp [run,heapOf,init,cell] at e
    · simp [tagged]
  | succ n ih =>
    obtain ⟨eq,priv,sub⟩ := ih
    obtain ⟨_,ledger⟩ := accounts plan n
    have pol := updateTags.policy ledger (tagged p n).2
    have widened := updateTags.widen priv
    rw [tagged,run_add]
    simp only [eq]
    exact ⟨fastStep_eq (fun i b e skip => widened _ _ e (by simpa using skip)),
      widened.step pol,updateTags.sound (policy n) sub⟩

theorem Guarantees.direct {p t sig} (g : Guarantees sig t p) :
    ∃ names ty, ∀ n, HeapTyped sig p (heapOf (run n (init p))) names ty ∧
      (tagged p n).1 = run n (init p) ∧
      ∀ i, ¬ shareAt sig ty i → updateTags (tagged p n).2 (tagged p n).1 i = false := by
  obtain ⟨_,_,_,plan,names,ty,_,own⟩ := g
  refine ⟨names,ty,fun n => ?_⟩
  obtain ⟨eq,_,sub⟩ := taggedAgreement plan (fun n => (own n).2.1) n
  refine ⟨(own n).1,eq,?_⟩
  rw [eq]
  intro i no
  exact Bool.eq_false_iff.mpr (fun h => no (updateTags.sound (own n).2.1 sub i h))

-- The function is released on call. The reusable root and its child
-- stay marked while the queued drops release both boxes.
private def consume : Program := ⟨[.closure .index 0 [],.app],[[.unit]]⟩
#guard match tagged consume 2 with
  | (.active f,tags) => f.heap == [none] && !tags 0
  | _ => false

private def captured : Program :=
  ⟨[.intro "Bit" 0 [],.closure .index 0 [linear],.bind reuse,.drop 0,.unit],[[]]⟩
#guard match tagged captured 8 with
  | (.done [none,none] .unit,tags) => tags 1 && tags 0
  | _ => false

end Yuta.Memory
