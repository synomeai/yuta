import K2

/-! K4.6a. A migration client with no provider imports.
K2 checks the open program. Lean interprets its emitted first-order fragment. -/
namespace Yuta.K2.Conv.ContractClient
open Mixed

-- A, Wire, old : A → Wire, next : A → Wire, read : Wire → A.
-- The two type variables are abstract. Each call moves its argument.
def types := Ctx.bind (.bind .nil .ghostReuse (.univ 0)) .ghostReuse (.univ 0)
def writer : Term 2 := .pi .many .linear (.var 1) (.var 1)
def writers := Ctx.bind (.bind types .reuse writer) .reuse (wk writer)
def reader (k : Calls) : Term 4 := .pi k .linear (.var 2) (.var 4)
def api := Ctx.bind writers .reuse (reader .many)
def expected : Term 5 := .pi .many .linear (.var 4) (.var 5)

-- read (next (read (old x)))
def migrate : Term 5 := .lam .many .linear (.var 4)
  (.app (.var 1) (.app (.var 2) (.app (.var 1) (.app (.var 3) (.var 0)))))

def body : Code 4 := .app (.var 1) (.app (.var 2) (.app (.var 1) (.app (.var 3) (.var 0))))
def program : Code 3 := .lam body

theorem checked : ∃ p, Accepted api migrate expected p :=
  ⟨.bind true (.app (.var 1) (.app (.var 2) (.app (.var 1) (.app (.var 3) (.var 0))))),
    checkSound (fuel := 8) rfl⟩

theorem emitted : compile 8 api migrate = some program := by rfl

-- Slot 0 is x, 1 is read, 2 is next, 3 is old.
-- A partial interpretation of the first-order fragment, rejecting wrong sorts.
structure Ops (A W : Type) where
  old : A → W
  next : A → W
  read : W → A

variable {A W : Type}

def RoundTrip (write : A → W) (read : W → A) := ∀ x, read (write x) = x

def call (write : A → W) (read : W → A) (old : Option (A → W)) :
    Nat → Sum A W → Option (Sum A W)
  | 1, .inr w => some (.inl (read w))
  | 2, .inl a => some (.inr (write a))
  | 3, .inl a => old.map (fun f => .inr (f a))
  | _, _ => none

def eval {n : Nat} (write : A → W) (read : W → A) (old : Option (A → W))
    (x : Sum A W) : Code n → Option (Sum A W)
  | .var i => if i.val == 0 then some x else none
  | .app (.var i) t => (eval write read old x t).bind (call write read old i.val)
  | _ => none

def observe (o : Ops A W) (x : A) : Option (Code 3) → Option (Sum A W)
  | some (.lam t) => eval o.next o.read (some o.old) (.inl x) t
  | _ => none

theorem behavior (o : Ops A W) (x : A) :
    observe o x (compile 8 api migrate) =
      some (.inl (o.read (o.next (o.read (o.old x))))) := by
  rw [emitted]
  rfl

theorem restores (o : Ops A W)
    (oldLaw : RoundTrip o.old o.read) (nextLaw : RoundTrip o.next o.read) (x : A) :
    observe o x (compile 8 api migrate) = some (.inl x) := by
  rw [behavior, nextLaw, oldLaw]

-- A deployed rewriter receives existing bytes. It does not even import
-- the old writer. Its contract is preservation of what the reader sees.
def rewriteApi := Ctx.bind (.bind types .reuse writer) .reuse
  (.pi .many .linear (.var 1) (.var 3))
def rewriteTy : Term 4 := .pi .many .linear (.var 2) (.var 3)
def rewriteBytes : Term 4 := .lam .many .linear (.var 2)
  (.app (.var 2) (.app (.var 1) (.var 0)))
def rewriteCode : Code 2 := .lam (.app (.var 2) (.app (.var 1) (.var 0)))

theorem rewriteChecked : ∃ p, Accepted rewriteApi rewriteBytes rewriteTy p :=
  ⟨.bind true (.app (.var 2) (.app (.var 1) (.var 0))), checkSound (fuel := 8) rfl⟩

theorem rewriteEmitted : compile 8 rewriteApi rewriteBytes = some rewriteCode := by rfl

-- Interpret the smaller interface directly, with no slot for old.
def rewriteResult (write : A → W) (read : W → A) (w : W) : Option W := do
  let .lam t ← compile 8 rewriteApi rewriteBytes | none
  let .inr z ← eval write read none (.inr w) t | none
  return z

theorem rewriteBehavior (write : A → W) (read : W → A) (w : W) :
    rewriteResult write read w = some (write (read w)) := by
  simp [rewriteResult,rewriteEmitted,rewriteCode,eval,call,Option.bind]

theorem preservesRead (write : A → W) (read : W → A) (law : RoundTrip write read) (w : W) :
    (rewriteResult write read w).map read = some (read w) := by
  rw [rewriteBehavior,Option.map_some,law]

theorem recoversOriginal (o : Ops A W) (oldLaw : RoundTrip o.old o.read)
    (nextLaw : RoundTrip o.next o.read) (x : A) :
    (rewriteResult o.next o.read (o.old x)).map o.read = some x := by
  rw [preservesRead _ _ nextLaw,oldLaw]

end Yuta.K2.Conv.ContractClient
