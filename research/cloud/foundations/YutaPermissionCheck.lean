import Init

/- A design experiment in ordinary dependent type theory.
   No linear primitives, opaque tokens or axioms about ownership.
   Sequential, flat, single-cell addresses. No allocation or concurrency.
   Run with Lean 4.36.0: lean YutaPermissionCheck.lean -/
namespace YutaPermissionCheck

abbrev Heap := Nat → Option Nat
abbrev Permissions := Nat → Bool
inductive Cmd where
  | write (p value : Nat)
  | free (p : Nat)

def addr : Cmd → Nat
  | .write p _ => p
  | .free p => p

def contents : Cmd → Option Nat
  | .write _ v => some v
  | .free _ => none

-- Machine: no permissions at run time. Accessing an absent cell fails.
def step (h : Heap) (c : Cmd) : Option Heap :=
  match h (addr c) with
  | none => none
  | some _ => some (fun q => if q = addr c then contents c else h q)

def run (h : Heap) : List Cmd → Option Heap
  | [] => some h
  | c :: cs => (step h c).bind (fun h' => run h' cs)

-- Checker: no concrete heap. A free removes the permission.
def after (d : Permissions) (c : Cmd) : Permissions :=
  fun q => if q = addr c then (contents c).isSome else d q

def check (d : Permissions) : List Cmd → Option Permissions
  | [] => some d
  | c :: cs =>
    if d (addr c) then check (after d c) cs else none

def Valid (d : Permissions) (h : Heap) : Prop :=
  ∀ q, d q = true → ∃ v, h q = some v

def Frame (d : Permissions) (h h' : Heap) : Prop :=
  ∀ q, d q = false → h' q = h q

theorem safeStep {d : Permissions} {h : Heap} (c : Cmd)
    (valid : Valid d h) (ok : d (addr c) = true) :
    ∃ h', step h c = some h' ∧ Valid (after d c) h' ∧
      Frame d h h' ∧ ∀ q, d q = false → after d c q = false := by
  obtain ⟨v, hv⟩ := valid _ ok
  refine ⟨fun q => if q = addr c then contents c else h q, ?_, ?_, ?_, ?_⟩
  · simp [step, hv]
  · intro q hq
    by_cases e : q = addr c
    · subst q
      cases hc : contents c with
      | none => simp [after, hc] at hq
      | some w => exact ⟨w, by simp⟩
    · simpa [e] using valid q (by simpa [after, e] using hq)
  · intro q hq
    have ne : q ≠ addr c := by intro eq; subst q; simp [ok] at hq
    simp [ne]
  · intro q hq
    have ne : q ≠ addr c := by intro eq; subst q; simp [ok] at hq
    simp [after, ne, hq]

theorem sound (cs : List Cmd) {d out : Permissions} {h : Heap}
    (valid : Valid d h) (accept : check d cs = some out) :
    ∃ h', run h cs = some h' ∧ Valid out h' ∧ Frame d h h' := by
  induction cs generalizing d h with
  | nil =>
    simp [check] at accept
    subst out
    exact ⟨h, rfl, valid, fun _ _ => rfl⟩
  | cons c cs ih =>
    cases ok : d (addr c) with
    | false => simp [check, ok] at accept
    | true =>
      have tail : check (after d c) cs = some out := by
        simpa [check, ok] using accept
      obtain ⟨m, sm, vm, fm, keep⟩ := safeStep c valid ok
      obtain ⟨z, sz, vz, fz⟩ := ih vm tail
      refine ⟨z, ?_, vz, ?_⟩
      · simp [run, sm, sz]
      · exact fun q hq => (fz q (keep q hq)).trans (fm q hq)

theorem rejectDoubleFree (d : Permissions) (p : Nat) (cs : List Cmd) :
    check d (.free p :: .free p :: cs) = none := by
  cases ok : d p <;> simp [check, addr, contents, after, ok]

-- Copying the *description* of a permission is harmless. Checking
-- the second fragment against stale input would be unsound.
def only (p : Nat) : Permissions := fun q => decide (q = p)
example : (check (only 0) [.write 0 7, .free 0]).isSome = true := by decide
example : (check (only 0) [.write 1 7]).isSome = false := by decide
example : (check (only 0) [.free 0, .write 0 9]).isSome = false := by decide
example : (check (only 0) [.free 0]).isSome = true := by decide
example : (check (only 0) [.free 0, .free 0]).isSome = false := by decide

#print axioms sound
#print axioms rejectDoubleFree
end YutaPermissionCheck
