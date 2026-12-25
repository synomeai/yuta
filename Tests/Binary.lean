import YutaRun.Binary
import Tests.Family

namespace Tests.Binary
open YutaCore YutaUsage YutaRun YutaRun.Binary
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

-- Two identical declarations in one checked table, deliberately different keys.
private def takeOk {α ε} (r : Except ε α) (ok : r.isOk = true) : α :=
  match r with
  | .ok a => a
  | .error _ => by contradiction

example : Tests.Family.resultD = declaration := rfl
def sig : Signature := takeOk (signature 32 2) rfl
def first : Ops 8 := sig.ops ⟨0,by decide +kernel⟩
def second : Ops 8 := sig.ops ⟨1,by decide +kernel⟩

def prod (a b : Term n) := Term.sigma lin lin a (wk b)

-- Result (Result A B) B → Result A B, using an ordinary Yuta function.
def flatten (o : Ops n) (a b : Term n) : Term n :=
  let r := o.ty a b
  .lam .many lin (o.ty r b)
    (o.up.cases (wk r) (wk b) (wk r)
      (.lam .many lin (wk r) (.var 0))
      (.lam .many lin (wk b) (o.up.up.inject true (wk (wk a)) (wk (wk b)) (.var 0)))
      (.var 0))

-- Both handlers consume their payload once. The exclusive state is passed
-- to the chosen result, never captured by either reusable handler.
def handler (o : Ops n) (a b state : Term n) (right : Bool) : Term n :=
  .lam .many lin (if right then b else a) (.lam .once lin (wk state)
    (.pack (wk (wk (prod (o.ty b a) state)))
      (o.up.up.inject (!right) (wk (wk b)) (wk (wk a)) (.var 1)) (.var 0)))

def swapTag (o : Ops n) (a b state : Term n) : Term n :=
  let out := prod (o.ty b a) state
  let k := Term.pi .once lin state (wk out)
  let choose := o.up.up.up.cases (wk (wk (wk a))) (wk (wk (wk b))) (wk (wk (wk k)))
    (wk (wk (wk (handler o a b state false)))) (wk (wk (wk (handler o a b state true))))
  .lam .many lin (prod (o.ty a b) state)
    (.split (.var 0) (wk (wk out))
      (.app (choose (.var 1)) (.var 0)))

-- Producer and consumer are separately certified against the same telescope.
def producer (right : Bool) : Term 8 :=
  let o := first.up.up.up
  let a : Term 11 := .var 2
  let b : Term 11 := .var 1
  .lam .many .index (.univ 0) (.lam .many .index (.univ 0)
    (.lam .many lin (if right then .var 0 else .var 1)
      (o.inject false (o.ty a b) b (o.inject right a b (.var 0)))))

def producerTy (o : Ops 8) (right : Bool) : Term 8 :=
  let t := o.up.up.up
  .pi .many .index (.univ 0) (.pi .many .index (.univ 0)
    (.pi .many lin (if right then .var 0 else .var 1)
      (t.ty (t.ty (.var 2) (.var 1)) (.var 1))))

def argTy (o : Ops n) (a b : Term n) := o.ty (o.ty a b) b

def consumer : Term 8 :=
  let o := first.up.up.up.up.up
  let a : Term 13 := .var 4
  let b : Term 13 := .var 3
  let state : Term 13 := .var 2
  let input := Term.pack (prod (o.ty a b) state) (.app (flatten o a b) (.var 1)) (.var 0)
  .lam .many .index (.univ 0) (.lam .many .index (.univ 0) (.lam .many .index (.univ 0)
    (.lam .many lin (argTy first.up.up.up (.var 2) (.var 1))
      (.lam .once lin (.var 1) (.app (swapTag o a b state) input)))))

def expected : Term 8 :=
  .pi .many .index (.univ 0) (.pi .many .index (.univ 0) (.pi .many .index (.univ 0)
    (.pi .many lin (argTy first.up.up.up (.var 2) (.var 1)) (.pi .once lin (.var 1)
      (prod (first.up.up.up.up.up.ty (.var 3) (.var 4)) (.var 2))))))

-- Also check the whole composition as a single ordinary core term.
def linked (right : Bool) : Term 8 :=
  let lift := fun x : Term 8 => wk (wk (wk (wk x)))
  let make := atType (lift (producer right)) (.var 3) (.var 2)
  let use := Term.app (atType (lift consumer) (.var 3) (.var 2)) (.var 1)
  .lam .many .index (.univ 0) (.lam .many .index (.univ 0) (.lam .many .index (.univ 0)
    (.lam .many lin (if right then .var 1 else .var 2) (.app use (.app make (.var 0))))))

def linkedTy (right : Bool) : Term 8 :=
  .pi .many .index (.univ 0) (.pi .many .index (.univ 0) (.pi .many .index (.univ 0)
    (.pi .many lin (if right then .var 1 else .var 2) (.pi .once lin (.var 1)
      (prod (first.up.up.up.up.up.ty (.var 3) (.var 4)) (.var 2))))))

def observe (right : Bool) : Value → Bool
  | .pair (.closure true (.lam true body) [.atom .left 42,.absent,.absent])
      (.atom .request 91) => body == selectBody (!right)
  | _ => false

def experiment : E Bool := do
  let p ← compile 128 sig consumer expected
  let f ← p.run 4
  for right in [false,true] do
    let make ← compile 128 sig (producer right) (producerTy first right)
    let inj ← make.run 4
    let outer ← eval 32 [inj,.atom .left 42] (injectCode (.slot 0) (.slot 1))
    let call := Code.app (.app (.app (.app (.app (.slot 0) .absent) .absent) .absent)
      (.slot 1)) (.slot 2)
    let v ← eval 64 [f,outer,.atom .request 91] call
    unless observe right v do throw "separate execution"
    let combined ← compile 128 sig (linked right) (linkedTy right)
    let fn ← combined.run 4
    let result ← eval 64 [fn,.atom .left 42,.atom .request 91] call
    unless observe right result do throw "combined execution"
  return true

#guard experiment.toOption == some true

def rejected (a : Term 8) : Option YutaCheck.Issue :=
  match YutaCheck.check 128 sig.ctx (producer false) a with
  | .error e => some e
  | _ => none
#guard rejected (producerTy second false) == some (.rejected .mismatch)
#guard rejected (producerTy first true) == some (.rejected .mismatch)

def sameTy : Term 9 := first.up.ty (.var 0) (.var 0)
def g := Ctx.bind sig.ctx .index (.univ 0)
def input := Ctx.bind g lin sameTy
def duplicated : Term 10 := .pack (prod (wk sameTy) (wk sameTy)) (.var 0) (.var 0)
def issue (t a : Term 10) :=
  match YutaCheck.check 64 input t a with
  | .error e => some e
  | _ => none
#guard issue duplicated (prod (wk sameTy) (wk sameTy)) == some (.rejected .budget)
#guard issue (.lam .many lin (.var 1)
    (.pack (prod (wk (wk sameTy)) (.var 2)) (.var 1) (.var 0)))
    (arrow lin (.var 1) (prod (wk sameTy) (.var 1))) == some (.rejected .capture)
#guard !(YutaCheck.context 64 (.bind g reuse sameTy)).isOk

-- No implicit weakening or duplication of the payload in a handler.
def idBranch : Term 10 := .lam .many lin (.var 1) (.var 0)
def choose (alt : Term 10) :=
  first.up.up.cases (.var 1) (.var 1) (.var 1) idBranch alt (.var 0)
#guard issue (choose idBranch) (.var 1) == none
#guard issue (choose (.lam .many lin (.var 1)
  (first.up.up.up.inject true (.var 2) (.var 2) (.var 0)))) (.var 1) ==
    some (.rejected .mismatch)
#guard !(YutaCheck.check 64 (.bind g (.pass .erased) sameTy) (choose idBranch) (.var 1)).isOk

end Tests.Binary
