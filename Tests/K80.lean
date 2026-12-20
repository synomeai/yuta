import research.K80

namespace Research.K80.Tests
open K76 OpenBoundary K77.Linear Yuta.K1 Yuta.K7 Yuta.Mixed K70.Borrow

-- A reply actually changes the output index. The lower protocol may
-- perform a private probe before it answers the public operation.
def pub : Interface Bool := ⟨fun _ => Unit,fun _ => Bool,fun _ b => b⟩
inductive Op (i : Bool) where
  | probe
  | finish
def low : Interface Bool where
  Cmd := Op
  Reply _ := Bool
  next
    | .probe,_ => _root_.Bool.false
    | .finish,b => b

def splitOp : Expansion pub low := fun {i} c =>
  .ask .probe fun _ => .ask .finish fun r => .ret (@Answer.done Bool pub i c r)
def direct : Expansion pub low := fun {i} c => .ask .finish fun r => .ret (@Answer.done Bool pub i c r)
def skip : Expansion pub low := fun {i} c => .ret (@Answer.done Bool pub i c i)
def retry : Expansion pub low := fun {i} c => .ask .finish fun r =>
  if (show Bool from r) then .ret (@Answer.done Bool pub i c r)
  else .ask .finish fun t => .ret (@Answer.done Bool pub i c t)

def charge (v : Demand n) : Cost pub n := fun _ _ => v
def fees (probe finish : Demand n) : Cost low n :=
  fun op _ => match op with | .probe => probe | .finish => finish

theorem splitOK (G : Env n) (v : Demand n) :
    Match (Ref G) (charge v) (fees nilD v) splitOp := by
  intro i c
  refine ⟨⟨true⟩,fun _ => ⟨⟨true⟩,fun _ => ?_⟩⟩
  change Ref G v (plus nilD (plus v nilD))
  rw [rightId,leftId]
  exact refl _ _

def live : Demand 1 := fun _ => 1
def ghost : Demand 1 := fun _ => hi .erased
def lin : Env 1 := fun _ => .linear
def erased : Env 1 := fun _ => .erased

-- A single linear token is reserved for the actual continuation.
def closureJob (bad : Bool) : Job pub 1 true := .ask () fun r =>
  .ret (if (show Bool from r) || !bad then keep else multi)
def typ (_ : Bool) : Term 1 := .pi .once .reuse key key
theorem closureOK :
    Every (charge nilD) (fun j => Exit 12 one (typ j)) (closureJob false) := by
  refine ⟨⟨true⟩,fun r => ?_⟩
  change Bool at r
  cases r <;> exact (compileExact ..).mpr ⟨_,rfl⟩

example : Every (fees nilD nilD) (fun j => Exit 12 one (typ j))
    (expand splitOp (closureJob false)) :=
  checked _ _ _ (splitOK _ _) _ closureOK

-- Both lower commands consume the same token. Ordinary typing of the
-- returned closure cannot detect hidden use by the operation.
theorem twiceFails : ¬ Match (Ref lin) (charge live) (fees live live) splitOp := by
  intro h
  have bad : Ref lin live (plus live (plus live nilD)) :=
    ((h false ()).2 false).2 true
  have ok := bad nilD (by unfold OK Below; decide)
  have absurd := ok.2 0 0
  contradiction

theorem leakFails : ¬ Match (Ref lin) (charge live) (fees nilD live) skip := by
  intro h
  have bad : Ref lin live nilD := h false ()
  have ok := bad nilD (by unfold OK Below; decide)
  have absurd := ok.1 0 0
  contradiction

-- A failed attempt which consumes a token cannot retry with the same token.
theorem retryFails : ¬ Match (Ref lin) (charge live) (fees nilD live) retry := by
  intro h
  have bad : Ref lin live (plus live (plus live nilD)) := ((h false ()).2 false).2 true
  have ok := bad nilD (by unfold OK Below; decide)
  have absurd := ok.2 0 0
  contradiction

-- A refusal that consumed nothing leaves the one successful use available.
def onGrant : Cost pub 1 := fun _ r => if (show Bool from r) then live else nilD
def onCommit : Cost low 1 := fun _ r => if (show Bool from r) then live else nilD
theorem retryOK : Match (Ref lin) onGrant onCommit retry := by
  intro i c
  refine ⟨⟨true⟩,fun r => ?_⟩
  change Bool at r
  cases r with
  | true =>
    change Ref lin live (plus live nilD)
    rw [rightId]; exact refl _ _
  | false =>
    refine ⟨⟨true⟩,fun t => ?_⟩
    change Bool at t
    cases t <;> apply compareSound <;> intro j c <;> exact Or.inr rfl

-- A branch removed by expansion can hide an invalid original client.
theorem unsafeBefore : ¬ Every (charge nilD) (fun j => Exit 12 one (typ j)) (closureJob true) := by
  intro h
  have e : Exit 12 one (typ false) multi (plus nilD nilD) := h.2 false
  obtain ⟨_,bad⟩ := (compileExact ..).mp e
  contradiction
example : Every (fees nilD nilD) (fun j => Exit 12 one (typ j))
    (expand skip (closureJob true)) := (compileExact ..).mpr ⟨_,rfl⟩

-- The prefix uses one variable, the exit the other. Standalone K7
-- compilation of the exit would incorrectly reject this composition.
def first : Demand 2 := basis 1
example : scan (fun t => reduce 12 t) two (.var 1) = some (first,.var 1) := rfl
example : (compile 12 two (.var 0)).isNone := rfl
example : compileAt 12 two (.var 0) first = some (key,.var 0) := rfl
example : (compileAt 12 two (.var 0) (plus first first)).isNone := rfl
example : (compileAt 12 one keep live).isNone := rfl
example : (compileAt 12 one multi nilD).isNone := rfl
example : (compileAt 12 one (sub alias dup) nilD).isNone := rfl
end Research.K80.Tests

namespace Research.K80.Tests
open K76 OpenBoundary K77.Linear Yuta.K1 Yuta.K7 Yuta.Mixed K70.Borrow

-- A genuine change of output type: success consumes the capability and
-- returns an identity function. Refusal defers it in a one-shot closure.
def identityTerm : Term 1 := .lam .many .linear (.univ 0) (.var 0)
def resultType (b : Bool) : Term 1 := if b then key else typ false
def release : Job pub 1 false := .ask () fun r =>
  .ret (if (show Bool from r) then identityTerm else keep)

theorem releaseOK : Every onGrant (fun j => Exit 12 one (resultType j)) release := by
  refine ⟨⟨true⟩,fun r => ?_⟩
  change Bool at r
  cases r <;> exact (compileExact ..).mpr ⟨_,rfl⟩

theorem releaseRetry :
    Every onCommit (fun j => Exit 12 one (resultType j)) (expand retry release) :=
  by
    have eq : modes one = lin := by funext i; have e : i = 0 := (by omega); subst i; rfl
    exact checked one 12 resultType (f := retry) (a := onGrant) (b := onCommit) (by rw [eq]; exact retryOK) release releaseOK

-- Masking hidden uses by looking only at emitted code loses an obligation.
def spentGhost : Demand 2 := fun i => if i = 0 then hi .erased else 0
example : compileAt 12 K77.Erasure.ctx K77.Erasure.out nilD =
    some (.sigma .linear .erased key key,.pack (some (.var 0)) none) := rfl
example : (compileAt 12 K77.Erasure.ctx K77.Erasure.out spentGhost).isNone := rfl
example : (compileAt 12 K77.Erasure.ctx K77.Erasure.swap nilD).isNone := rfl
example : compareUse erased ghost (plus ghost ghost) = false := rfl
example : compareUse erased ghost nilD = false := rfl
example : compareUse lin live ghost = false := rfl
example : compareUse (fun _ => .reuse) nilD live = true := rfl
example : compareUse (fun _ => .ghostReuse) nilD ghost = true := rfl
example : compareUse (fun _ => .ghostReuse) nilD live = false := rfl

-- Zero reply types would make a plain universal test vacuous.
def halt : Interface Bool := ⟨fun _ => Unit,fun _ => Empty,fun {i} _ _ => i⟩
def dead : Job halt 1 false := .ask () fun r => Empty.elim r
example : allExits (fun _ _ => False) dead := fun r => Empty.elim r
example : ¬ Every (n := 1) (fun _ _ => nilD) (fun _ _ _ => True) dead :=
  fun h => h.1.elim (fun r => Empty.elim r)

-- Static response coverage never implies provider availability.
def stopped : Handler low (fun _ => Unit) (fun _ => Term 1) Bool Unit where
  step := fun _ _ => none
  finish := fun _ _ => ()
example : K76.run stopped (expand retry release) () = none := rfl

def machine (allow : Nat → Bool) :
    Handler low (fun _ => Nat) (fun _ => Term 1) Bool (Bool × Term 1) where
  step := fun _ n => some ⟨allow n,allow n,n+1⟩
  finish := fun {i} x _ => (i,x)

def transient : Nat → Bool := fun n => decide (n = 1)
example : K76.run (machine transient) (expand retry release) 0 =
    some ([false,true],true,identityTerm) := rfl
example : meter onCommit (machine transient) (expand retry release) 0 =
    some ([false,true],(true,identityTerm),live) := rfl
example : meter onCommit (machine (fun _ => false)) (expand retry release) 0 =
    some ([false,false],(false,keep),nilD) := rfl
example : meter (fees nilD live) (machine transient) (expand retry release) 0 =
    some ([false,true],(true,identityTerm),plus live live) := rfl

-- The same accepted target term from the successful path, using the
-- metered prefix and the actual K7 emitter/VM.
def finishVM (allow : Nat → Bool) := do
  let (_,(_,x),d) ← meter onCommit (machine allow) (expand retry release) 0
  let (_,code) ← compileAt 12 one x d
  Yuta.K7.run 12 [.closure (.var 0) []] code
example : finishVM transient = some (.closure (.var 0) [.closure (.var 0) []]) := rfl
example : finishVM (fun _ => false) = some (.closure (.var 1) [.closure (.var 0) []]) := rfl
end Research.K80.Tests

namespace Research.K80.Tests
open K76 OpenBoundary K77.Linear Yuta.K1 Yuta.K7 Yuta.Mixed K70.Borrow

def pr : Replies pub where
  values _ := [true,false]
  complete := by intro i c r; change Bool at r; change r ∈ [true,false]; cases r <;> simp
def lr : Replies low where
  values _ := [true,false]
  complete := by intro i c r; change Bool at r; change r ∈ [true,false]; cases r <;> simp

-- This proof does not inspect the expanded client.
theorem linked : testClient lr onCommit one 12 resultType (expand retry release) = true := by
  apply link pr lr onGrant onCommit retry one 12 resultType release
  · intro i c; cases i <;> rfl
  · rfl

example : testClient lr onCommit one 12 resultType (expand direct release) = true := rfl
example : testClient lr (fees nilD live) one 12 resultType (expand retry release) = false := rfl
example : testClient lr (fees nilD nilD) one 12 resultType (expand retry release) = false := rfl
example : testClient pr (charge nilD) one 12 typ (closureJob true) = false := rfl
example : testClient lr (fees nilD nilD) one 12 typ (expand skip (closureJob true)) = true := rfl
example : testOp lr lin (charge live) (fees live live) splitOp (i := true) () = false := rfl
example : testOp lr lin (charge live) (fees nilD live) skip (i := true) () = false := rfl
example : testOp lr erased (charge ghost) (fees ghost ghost) splitOp (i := true) () = false := rfl
example : testOp lr erased (charge ghost) (fees nilD ghost) splitOp (i := true) () = true := rfl
example : testOp lr (fun _ => .reuse) (charge nilD) (fees live live) splitOp (i := true) () = true := rfl
example : testOp lr lin (charge nilD) (fees live nilD) splitOp (i := true) () = false := rfl

-- Same successful trace, different resource interpretation. Resource
-- evidence must come from the implementation, not just from its replies.
example : testClient lr (fees nilD nilD) one 12 typ (expand splitOp (closureJob false)) = true ∧
    testClient lr (fees live nilD) one 12 typ (expand splitOp (closureJob false)) = false :=
  ⟨rfl,rfl⟩

-- The type-only alias of K77 maps both basis vectors onto one variable.
def merge : Mat D 1 2 := fun _ _ => 1
example : ¬ Yuta.Mixed.Maps (modes two) (modes one) merge := by
  intro h
  have ok := h (hi ∘ modes two) ⟨bounds _,fun _ _ => Nat.le_refl _⟩
  have bad := ok.2 0 0
  contradiction

-- A concrete dependent type in a K7 context: F : Key → Type and the
-- linear payload of type F k. The key occurs only inside the annotation.
def depCtx := Ctx.bind (.bind family .reuse key) .linear (.app (.var 1) (.var 0))
def depType (_ : Bool) : Term 3 := .app (.var 2) (.var 1)
def depJob : Job pub 3 true := .ask () (fun _ => .ret (.var 0))
example : testClient pr (charge nilD) depCtx 12 depType depJob = true := rfl
example : testClient lr (fees nilD nilD) depCtx 12 depType (expand splitOp depJob) = true := rfl
end Research.K80.Tests

namespace Research.K80.Tests
open K76 OpenBoundary OpenBoundary.Example Yuta.K1 Yuta.Mixed

-- The same expansion from OpenBoundary adds two correctly but may
-- double-spend a declared linear capture. Conversely zero use cannot
-- make two calls available under a one-call quota.
def fee (v : Demand 1) : Cost counter 1 := fun _ _ => v
example : Implements dataOnly addTwo inc twice ∧
    ¬ Match (Ref lin) (fee live) (fee live) twice := by
  refine ⟨twoSteps,fun h => ?_⟩
  have bad : Ref lin live (plus live (plus live nilD)) := ((h () ()).2 (1 : Nat)).2 (2 : Nat)
  have ok := bad nilD (by unfold OK Below; decide)
  have absurd := ok.2 0 0
  contradiction
example : Match (Ref lin) (fee nilD) (fee nilD) twice ∧
    ¬ Implements dataOnly addTwo limited twice := by
  refine ⟨?_,limitedFails⟩
  intro i c
  refine ⟨⟨(0 : Nat)⟩,fun _ => ⟨⟨(0 : Nat)⟩,fun _ => ?_⟩⟩
  change Ref lin nilD (plus nilD (plus nilD nilD))
  rw [leftId,leftId]; exact refl _ _

-- An impossible prefix satisfies the relational implication vacuously.
-- Executable comparison is deliberately conservative for such prefixes.
example : Ref lin (plus live live) nilD ∧
    compareUse lin (plus live live) nilD = false := by
  refine ⟨fun r ok => ?_,rfl⟩
  have h := ok.2 0 0
  change rank ((Q.many) + (r 0).get 0) ≤ 1 at h
  generalize (r 0).get 0 = a at h
  cases a <;> contradiction
end Research.K80.Tests
