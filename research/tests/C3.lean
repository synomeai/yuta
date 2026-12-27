import research.C3
import Tests.Certified
namespace Tests.C3
open Surface Tests.Certified Yuta.Computation.C3

def trial (s : String) (q : Call) (depth := 100) : Err Bool := do
  let a ← parse "C3" s
  let r ← Yuta.Computation.C3.check a q depth
  let b ← accept a
  let orig ← b.world.env.kernel.observe q.term
  return orig.val == r.val

def lambda := (waiting.dropEnd 1).toString ++ " fn one(): N { S(Z) } }"
def higher := (outside.dropEnd 1).toString ++ " fn two(): N { S(S(Z)) } }"
def number := "Library M { data N { 0; S(N) = 1; } fn main(): N { 1 } }"
def pairs := "Library M { data N { Z; S(N); } fn both(): (N, N) { (S(Z),Z) } }"
def cases3 : List (String × Call) :=
  [(lambda,⟨"M","use_",["one"]⟩),(injected,⟨"M","took",[]⟩),
   (small,⟨"M","add",["two","lengths"]⟩),(number,⟨"M","main",[]⟩),
   (higher,⟨"M","after",["two"]⟩),(pairs,⟨"M","both",[]⟩),
   (dependent,⟨"M","main",[]⟩)] ++ [byNumber,byLibrary,byItself].map (·,⟨"C","main",[]⟩)
#guard cases3.length == 10 && cases3.all fun (s,q) => (trial s q).toOption == some true
def higherArg := "Library M { data N { Z; S(N); }
 fn identity(x: N): N { x }
 fn force(f: (n: N) -> N): N { f(Z) }
 fn good(): N { force(identity) } }"

def negative : Err Bool := do
  let a ← parse "C3" higherArg
  let _ ← accept a
  let u ← loadAll a .parts
  let some ⟨p⟩ := u.certified? | throw "uncertified"
  return (obstruction u.kernel u.srcs u.pieces p).isSome
#guard negative.toOption == some true
#guard (trial higherArg ⟨"M","good",[]⟩).toOption == some true

def retained : Err Bool := do
  let a ← parse "C3" injected
  let b ← accept a
  let u ← loadAll a .parts
  let full ← b.world.written a
  return u.certified?.isSome && (erased? u.srcs).isNone &&
    (Meaning.evalAt u.srcs 50 "M" [] (.name {} "took" []) matches some (.con "Z" [])) &&
    (Meaning.evalAt full 50 "M" [] (.name {} "took" []) matches some (.con "Z" []))
#guard retained.toOption == some true
#guard (trial lambda ⟨"M","use_",[]⟩).isOk == false
#guard (trial lambda ⟨"M","use_",["one"]⟩ 0).isOk == false
#guard (trial small ⟨"M","absent",[]⟩).isOk == false
#guard (trial small ⟨"M","zero",["two"]⟩).isOk == false
#guard (trial "Library M { data N { Z; } fn bad(): N { missing } }" ⟨"M","bad",[]⟩).isOk == false

#eval show IO Unit from do
  let mut count := 0
  for ps in examples do
    let a := (← ps.mapM fun p => do IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta"))).flatten
    let b ← IO.ofExcept (accept a)
    for m in a do
      for i in m.items do
        let .fn f := i | continue
        unless !f.law && f.body.isSome && f.params.isEmpty && f.tparams.isEmpty do continue
        let q : Call := ⟨m.name,f.name,[]⟩
        let r ← IO.ofExcept (Yuta.Computation.C3.check a q 100)
        let answer ← IO.ofExcept (b.world.env.kernel.observe q.term)
        unless answer.val == r.val do throw (.userError f.name)
        count := count + 1
  unless count == 6 do throw (.userError s!"unexpected coverage: {count}")
  IO.println s!"{count} declarations across {examples.length} suites"

/-- Same family and accepted term. Mutate the constructor name or the
number of fields in the purported source value. -/
def altered : Err Bool := do
  let a ← parse "C3" injected
  let b ← accept a
  let q : Call := ⟨"M","one",[]⟩
  let some A := q.type? b.world | throw "type"
  let r ← b.world.env.kernel.answer q.term
  let agrees := fun v => (readData b.world v r (Yuta.Computation.placed (D b.world) A)).isSome
  return agrees (.con "S" [.con "Z" []]) && !agrees (.con "Z" [.con "Z" []]) &&
    !agrees (.con "S" []) && !agrees (.con "S" [.con "S" []])
#guard altered.toOption == some true

#print axioms Yuta.Computation.C3.written
#print axioms boundary
#print axioms Yuta.Computation.C3.check
#print axioms observed
#print axioms obstruction
#print axioms erased?
end Tests.C3
