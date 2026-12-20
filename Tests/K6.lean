import research.K6
import Tests.K5
namespace Research.K6.Tests
open Yuta.K2 Yuta.K2.Conv Yuta.Mixed Yuta.K1 Encoded
#guard (verify 12 (fields .linear) (pack .linear) (wk (wk (package .linear)))).isSome
#guard (verify 12 (fields .erased) (pack .erased) (wk (wk (package .erased)))).isSome
#guard (verify 12 (consumerCtx .linear) split (.var 1)).isSome
#guard (verify 12 (consumerCtx .erased) split (.var 1)).isSome
#guard (Conv.infer 12 family (package .linear)) == some (.univ 1)
#guard (Conv.infer 12 (hidden .linear) (repackAnswer .linear)).isNone
#guard (Conv.infer 12 (fields .linear) (pack .linear .many)).isSome
#guard (Conv.check 12 (fields .linear) (pack .linear .many)).isNone
#guard (Conv.check 12 (fields .linear) (.var 1)).isNone
#guard (Conv.check 12 (fields .erased) (.var 1)).isNone
#guard (Conv.check 12 (fields .erased) (pack .linear)).isNone
#guard (Conv.check 12 (fields .linear) (pack .erased)).isNone
#guard (Conv.compile 12 (fields .erased) (pack .erased)) == some (.lam (.app (.var 0) (.var 1)))
#guard (Conv.compile 12 (fields .linear) (pack .linear)) ==
  some (.lam (.app (.app (.var 0) (.var 2)) (.var 1)))

#guard (verify 12 (hidden .linear) (relay .linear) (wk (package .linear))).isSome
#guard (verify 12 (hidden .erased) (relay .erased) (wk (package .erased))).isSome
#guard (Conv.infer 12 (hidden .linear) (relay .linear .many)).isSome
#guard (Conv.check 12 (hidden .linear) (relay .linear .many)).isNone
#guard (Conv.infer 12 (consumerCtx .linear) (twice .linear)).isSome
#guard (Conv.check 12 (consumerCtx .linear) (twice .linear)).isNone
#guard (Conv.check 12 (hidden .linear) len).isNone
#guard (Conv.compile 12 (hidden .linear) (relay .linear)).isSome

-- Two independent handlers, both consuming their fields. Only p is duplicated.
def doubleCtx := Ctx.bind (.bind (consumerCtx .linear) .linear
    (lookup (consumerCtx .linear) 0)) .linear
    (.pi .once .linear (.var 2) (.pi .once .linear (.var 3) (.var 4)))
def both : Term 6 :=
  .app (.app (.var 0) (.app (.app (.var 4) (.var 3)) (.var 2)))
    (.app (.app (.var 4) (.var 3)) (.var 1))
#guard formed 12 doubleCtx
#guard (Conv.infer 12 doubleCtx both).isSome
#guard (Conv.scan 12 doubleCtx both).isSome
#guard (Conv.check 12 doubleCtx both).isNone

open Boundary
def shape (u : Mode) : Shape 1 :=
  ⟨family,.reuse,len,u,.app (.var 1) (.var 0)⟩

def repack (u : Mode) : Candidate (shape u) (fields u) :=
  ⟨components (fun _ => .var 2) (.var 1) (.var 0)⟩

#guard (repack .linear).accept 12
#guard (repack .erased).accept 12
example (t : Term 3) : sub (repack .linear).σ t = t := by
  have idEq : (repack .linear).σ = Term.var := by
    funext i
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> rfl
  rw [idEq,sub_id]

-- Producer has a second reusable length. Only one is the buffer's actual index.
def extended := Ctx.bind (fields .linear) .reuse len
def choose (i : Fin 4) : Candidate (shape .linear) extended :=
  ⟨components (fun _ => .var 3) (.var i) (.var 1)⟩
#guard (choose 2).accept 12
#guard !(choose 0).slot 12 0
#guard !(choose 0).accept 12

-- Shape-compatible substitutions can still lose or duplicate a right.
def two (u : Mode) : Shape 0 := ⟨.nil,u,len,u,len⟩
def one (u : Mode) := Ctx.bind .nil u len
def aliasPair (u : Mode) : Candidate (two u) (one u) :=
  ⟨components Fin.elim0 (.var 0) (.var 0)⟩
#guard (aliasPair .linear).slot 12 0 && (aliasPair .linear).slot 12 1
#guard !(aliasPair .linear).accept 12
#guard !(aliasPair .erased).accept 12
#guard (aliasPair .reuse).accept 12

def leak : Candidate (shape .linear) (fields .erased) := ⟨Term.var⟩
def lost : Candidate (shape .erased) (fields .linear) := ⟨Term.var⟩
#guard !leak.accept 12
#guard !lost.accept 12

def forgotten : Candidate (shape .linear) (.bind (fields .linear) .linear len) :=
  ⟨fun i => .var i.succ⟩
#guard !forgotten.accept 12

-- A length-only consumer cannot discard a linear second field.
#guard (Conv.infer 12 (shape .linear).ctx (.var 1)).isSome
#guard (Conv.check 12 (shape .linear).ctx (.var 1)).isNone
#guard (Conv.check 12 (shape .linear).ctx (.var 0)).isSome

-- Beta-convertible lengths remain accepted.
def viaId : Candidate (shape .linear) extended :=
  ⟨components (fun _ => .var 3) (.app (.lam .once .reuse len (.var 0)) (.var 2)) (.var 1)⟩
#guard viaId.accept 12

-- A field's type may expose the private index. It is not a uniform public result.
example : sub (choose 2).σ (lookup (shape .linear).ctx 0) ≠
    sub (choose 0).σ (lookup (shape .linear).ctx 0) := by
  change Term.app (.var (3 : Fin 4)) (.var 2) ≠ .app (.var 3) (.var 0)
  decide

-- A repeated length is fine. A length obtained by spending a linear slot is not.
def costly := Ctx.bind (.bind family .linear len) .linear (.app (.var 1) (.var 0))
def scale : Candidate (shape .linear) costly := ⟨Term.var⟩
#guard !scale.accept 12
#guard (Conv.infer 12 costly (pack .linear)).isSome
#guard (Conv.check 12 costly (pack .linear)).isNone

-- The saved plan for the erased second component projects only its length.
#guard width (shape .erased).ctx == 1
#guard width (shape .linear).ctx == 2
example : Projects (layout (shape .erased).ctx) (layout (fields .erased))
    ((repack .erased).plans 12) Code.var := by
  intro i j
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl|rfl|rfl
  · intro h; contradiction
  · intro h
    change some (0 : Fin 1) = some j at h
    cases h; rfl
  · intro h; contradiction

open Linked K5
theorem directLaw : Laws .available .direct :=
  ⟨fun _ _ _ => .inl rfl,reliable (by decide)⟩

example {n : Nat} (bytes : Vector UInt8 n) :
    Buffer.Delivered (b := .direct) (a := K5.initial) (p := 5) bytes
      (request .direct K5.initial 5 n) :=
  Buffer.deliver directLaw K5.Tests.ready 5 bytes

-- Even a zero-length buffer receives a head, while a busy request cannot issue one.
example : ∀ a : Packet 1, request .direct a 7 0 = .denied a →
    ¬ ∃ out, request .direct a 7 0 = .granted out := by
  rintro a h ⟨out,g⟩
  rw [h] at g; contradiction
example : request .direct K5.initial 7 0 = .denied K5.initial := rfl
example : (match request .direct K5.initial 5 0 with
    | .denied _ => false
    | .granted a => (a.heap 5).value == some 0) = true := rfl

end Research.K6.Tests
