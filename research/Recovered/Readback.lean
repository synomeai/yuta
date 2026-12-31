import Tests.RoundTrip
import Yuta.Surface.Approval

/-! Distinguish parser round trips, source-level acceptance and reconstruction
of a versioned document. These checks use today's Spec syntax. -/
namespace Research.Readback
open Surface

private def checked (s : String) : Bool :=
  match parse "input" s with
  | .error _ => false
  | .ok ms => (accept ms).isOk && (Tests.RoundTrip.wrong ms).isNone

-- Parentheses around a function type must survive in a match subject.
#guard checked "Spec L {
  data B { A; C; }
  fn f(x: B): B { match x { _ => A; C => match ((B,B) -> B) {}; } }
}"
-- Binding a nested call should not lose the resource-typed match.
#guard checked "Spec L {
  data B { A; C; }
  type R { R1; R2; }
  fn f(x: B): R { match x { A => R1; C => R2; } }
  fn g(x: B): B { match x { A => A; C => C; } }
  law test(x: B): x == x {
    match f(g(x)) as e { R1 => refl; R2 => refl; }
  }
}"
#guard checked "Spec M { data B { L; } fn f:B { match L { M.L => L; } } }"
#guard checked "Spec S { data T; data N { 0(T); } fn f:N; }"
#guard !(parse "input" "Spec s { data T; }").isOk
#guard !(parse "input" "Spec S@2 {}").isOk && (reparse "printed" "Spec S@2 {}").isOk

-- A unique tree does not imply unique spelling.
private def printed (t : String) := do
  let ms ← parse "input" s!"Spec S \{ data A; data B; fn f:{t}; }"
  pure (ms.map Spec.text)
#guard match printed "type A -> B", printed "type (_: A) -> B" with
  | .ok a, .ok b => a == b
  | _, _ => false

-- The current language excludes values inside type arguments. Rejecting
-- just the mismatched case would not test that restriction.
private def rejectsIndex (n : String) : Bool :=
  let src := "Spec M { data N { Z; S(N); } data Fin(n:N) {} data List[T] { Nil; }
    fn f: List[Fin(Z)] { Nil[Fin(" ++ n ++ ")] } }"
  match parse "input" src with
  | .error _ => false
  | .ok ms => match accept ms with
    | .error e => e.contains "a type argument must be a type without values"
    | .ok _ => false
#guard rejectsIndex "Z" && rejectsIndex "S(Z)"
end Research.Readback
