import Yuta.Ownership_Memory_Marks

namespace Yuta.Memory
namespace Examples

-- A pair with an erased left field contains just the right-hand closure.
private def tiny : Program :=
  ⟨[.closure .index 0 [], .pack .index linear, .split .index linear, .app,
    .elim "Bit" [(1,0)]], [[.intro "Bit" 0 []], [.unit]]⟩

#guard match run 2 (init tiny) with
  | .active s => s.heap[1]? == some (some ⟨.pair,[⟨linear,.ptr 0⟩],none⟩)
  | _ => false
#guard match run 3 (init tiny) with
  | .active s => s.heap[1]? == some none && s.stack == [⟨linear,.ptr 0⟩]
  | _ => false
#guard match run 8 (init tiny) with
  | .done [none,none,none] .unit => true
  | _ => false

-- Logical repetition does not authorize a second runtime load.
private def mixedLoad : Program := ⟨[.unit, .bind .mixed, .load 0, .load 1], []⟩
#guard match run 3 (init mixedLoad) with
  | .active s => s.stack == [⟨linear,.unit⟩,⟨.index,.moved none⟩]
  | _ => false
#guard match run 4 (init mixedLoad) with
  | .failed .badMode => true
  | _ => false

-- A linear argument and its reusable source both point to the same box.
private def aliasing : Program :=
  ⟨[.closure .index 0 [], .bind reuse, .load 0, .closure linear 1 [], .app,
    .app, .drop 1], [[.unit], []]⟩
#guard match run 5 (init aliasing) with
  | .active s => s.stack == [⟨linear,.ptr 0⟩,⟨reuse,.ptr 0⟩] &&
      (s.heap[0]?.join.bind Box.refs) == some 2
  | _ => false
#guard match run 10 (init aliasing) with
  | .done [none,none] .unit => true
  | _ => false

-- Give two linear consumers the same exclusive slot without retaining it.
private def duplicated : Frame :=
  { blocks := [[]], code := [.app,.app], heap := [some ⟨.fn .index 0,[],none⟩],
    stack := [⟨linear,.ptr 0⟩,⟨linear,.ptr 0⟩] }
#guard match run 2 (.active duplicated) with
  | .failed (.freedRead 0) => true
  | _ => false
#guard match run 2 (.active { duplicated with pending := [.ptr 0,.ptr 0] }) with
  | .failed (.doubleFree 0) => true
  | _ => false
#guard match run 2 (init ⟨[.unit,.split linear linear],[]⟩) with
  | .failed .wrongKind => true
  | _ => false
#guard match run 2 (init ⟨[.pack .index .index,.split linear linear],[]⟩) with
  | .failed .bounds => true
  | _ => false

-- Dropping an unused reusable closure also releases its capture.
#guard match run 8 (init ⟨[.intro "Bit" 0 [], .closure .index 0 [reuse],
    .bind reuse, .drop 0, .unit], [[]]⟩) with
  | .done [none,none] .unit => true
  | _ => false

-- Exercise the actual kernel decision on well-typed lambda bodies.
open Yuta.Term Yuta.Admission
private def empty : Fams := { sig := {} }
private def accepts (m : Module empty) (t a : Expr) : Bool :=
  @decide _ (termR Yuta.Typing.Declared.nil.ready m.known t a)
private def identTy := Expr.pi .once linear (.univ 1) (.univ 1)
private def ident := Expr.lam .once linear (.univ 1) (.var 0)
private def twice (a : Expr) := Expr.sigma linear linear a a
private def dup (a : Expr) := Expr.pack (twice a) (.var 0) (.var 0)

#guard accepts .empty ident identTy
#guard !accepts .empty (.lam .once linear (.univ 1) (.univ 0)) identTy
#guard !accepts .empty (.lam .once linear (.univ 1) (dup (.univ 1)))
  (.pi .once linear (.univ 1) (twice (.univ 1)))
#guard accepts .empty (.lam .once reuse (.univ 1) (.univ 0))
  (.pi .once reuse (.univ 1) (.univ 1))
#guard accepts .empty (.lam .once reuse (.univ 1) (dup (.univ 1)))
  (.pi .once reuse (.univ 1) (twice (.univ 1)))

-- A definition is substituted at each use, even at a non-copyable type.
#guard match (Module.empty (D := empty)).push Yuta.Typing.Declared.nil.ready
    ⟨reuse,identTy,some ident⟩ with
  | some m => accepts m (dup identTy) (twice identTy)
  | none => false

end Examples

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
