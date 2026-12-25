import research.UK2.Embedding
import research.UK2.Bridge
import research.B61.Tests

namespace UK2.Tests
open Std.Internal.Parsec Std.Internal.Parsec.String
def samples : E (List Nat) := do
  let spec ← YutaLang.Laws.readSpec B61.spec
  let ring ← (YutaLang.Laws.implP spec <* eof).run B61.impl
  let ns ← [B61.natural,B61.lists,B61.trees].mapM fun src => do
    Bridge.recheck (← YutaLang.Rows.parseRows src)
  return ns ++ [← Bridge.recheck ring]

#eval samples
#guard samples.toOption == some [7,6,6,12]
end UK2.Tests

namespace UK2.Tests
open Expr
def N := fam "N" []
def z := intro "N" 0 []
def s (x : Expr) := intro "N" 1 [x]
def atN (x : Expr) := fam "At" [x]
def eqZ (x : Expr) := fam "EqZ" [x]
def base := intro "EqZ" 0 []
def nilV := intro "At" 0 []
def consV (x y : Expr) := intro "At" 1 [x,y]

def table : E Env := do
  let d ← declare {} "N" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← declare d "EqZ" ⟨[N],[⟨[],[z]⟩]⟩
  declare d "At" ⟨[N],[⟨[],[z]⟩,⟨[.stored ⟨lin,N⟩,.child lin [.var 0]],[s (.var 1)]⟩]⟩

-- x : At zero, i : N, p : EqZ i |- elim p (fun i _ => At i) x : At i
def transport :=
  lam .once lin (atN z) (lam .once .index N (lam .once lin (eqZ (.var 0))
    (elim "EqZ" [[]] (lam .many .index N (lam .many .index (eqZ (.var 0))
      (atN (.var 1)))) [.var 2] (.var 0))))

def rebuild (body : Expr) :=
  lam .once .index N (lam .once lin (atN (.var 0))
    (elim "At" [[],[false,true]]
      (lam .many .index N (lam .many .index (atN (.var 0)) (atN (.var 1))))
      [nilV,lam .once lin N (lam .once .index (atN (.var 0))
        (lam .once lin (atN (.var 1)) body))]
      (.var 0)))

def reject {α : Type} (r : E α) (why : String) : E Unit := do
  match r with
  | .ok _ => throw s!"accepted invalid term: {why}"
  | .error e => unless e.startsWith why do throw s!"expected {why}, got {e}"

def test : E Unit := do
  let d ← table
  let check := infer d 256 true []
  let p ← check transport
  same p.ty (.pi .once lin (atN z) (.pi .once .index N
    (.pi .once lin (eqZ (.var 0)) (atN (.var 1)))))
  let moved := apps transport [nilV,z,base]
  same (← check moved).ty (atN z)
  same moved nilV
  reject (check (apps transport [nilV,s z,base])) "type mismatch"
  let copy := rebuild (consV (.var 2) (.var 0))
  let value := consV (s z) (consV z nilV)
  let run := apps copy [s (s z),value]
  same (← check run).ty (atN (s (s z)))
  same run value
  reject (check (rebuild (consV (.var 2) (.var 1)))) "binder usage"
  reject (check (consV (s z) nilV)) "type mismatch"
  reject (check (intro "At" 2 [])) "invalid constructor"
  reject (check (intro "At" 1 [z])) "arity"
  reject (check (fam "EqZ" [nilV])) "type mismatch"
  reject (check (var 99)) "unbound index"
  let m := lam .many .index N N
  let successor := lam .once lin N (.var 0)
  let caseOf := fun bits arms => check (elim "N" bits m arms (s z))
  reject (caseOf [[],[false]] [z]) "coverage"
  reject (caseOf [[],[]] [z,successor]) "route length"
  reject (caseOf [[],[true]] [z,successor]) "type mismatch"
  reject (methodTy "K" 0 ⟨[.stored ⟨lin,N⟩],[]⟩ [true] m) "recursion on stored"
  reject (declare d "Bad" ⟨[],[⟨[.stored ⟨lin,.pi .once lin (.fam "Bad" []) N⟩],[]⟩]⟩)
    "unknown family"
  reject (declare d "Nested" ⟨[],[⟨[.stored ⟨lin,atN (.fam "Nested" [])⟩],[]⟩]⟩)
    "unknown family"
  reject (declare d "Broken" ⟨[N],[⟨[],[nilV]⟩]⟩) "type mismatch"
  reject (declare d "N" ⟨[],[]⟩) "duplicate family"
  reject (check (.lam .once (.pass .erased) N (.var 0))) "binder usage"
  reject (check (.lam .once lin N (.lam .many .index N (.var 1)))) "capture"
  reject (check (.lam .once lin N z)) "binder usage"
  reject (check (.lam .once lin N (.pack (.sigma lin lin N N) (.var 0) (.var 0)))) "binder usage"
  reject (norm 0 z) "conversion budget"
  -- Same method body, different recursion decision.
  let pred := elim "N" [[],[false]] m [z,successor] (s (s z))
  let zero := elim "N" [[],[true]] m [z,lam .once .index N successor] (s (s z))
  same (← check pred).ty N
  same (← check zero).ty N
  same pred (s z)
  same zero z
  -- Closed old terms covering all eight old forms.
  let id : YutaCore.Term 0 :=
    .lam .once .index (.univ 0) (.lam .once lin (.var 0) (.var 0))
  let pair : YutaCore.Term 0 :=
    .sigma lin lin (.pi .once .index (.univ 0) (.pi .once lin (.var 0) (.var 1)))
      (.pi .once .index (.univ 0) (.pi .once lin (.var 0) (.var 1)))
  let old : YutaCore.Term 0 :=
    .split (.pack pair id id)
      (.sigma lin lin (.pi .once .index (.univ 0) (.pi .once lin (.var 0) (.var 1)))
        (.pi .once .index (.univ 0) (.pi .once lin (.var 0) (.var 1))))
      (.pack (.sigma lin lin (.pi .once .index (.univ 0) (.pi .once lin (.var 0) (.var 1)))
        (.pi .once .index (.univ 0) (.pi .once lin (.var 0) (.var 1))))
        (.var 0) (.var 1))
  same (← check (embed old)).ty (embed pair)
  same (embed old) (embed (.pack pair id id))
  let applied : YutaCore.Term 0 := .app (.lam .once lin (.univ 1) (.var 0)) (.univ 0)
  same (← check (embed applied)).ty (.univ 1)
  same (embed applied) (.univ 0)
  reject (check (embed (.app id (.univ 0)))) "type mismatch"
#eval test
#guard test.isOk
end UK2.Tests

namespace UK2.Tests
def circular : E Nat := do
  let f ← YutaLang.Rows.parseRows (include_str "../../Examples/B63/Ring.yuta")
  Bridge.recheck f
#eval circular
#guard circular.toOption == some 32
end UK2.Tests
