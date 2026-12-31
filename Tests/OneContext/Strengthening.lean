import Yuta.Surface.Incremental
import Yuta.Kernel.ScopeStrengthening

namespace Tests.Strengthening
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing

-- A : U, B : U, x : A, y : B. Only x is a root. Its binder keeps A.
private def g : Ctx := [.index (.var 1),.index (.var 1),.index (.univ 0),.index (.univ 0)]
private def x : Expr := .var 1
private def a : Expr := .var 3

#guard Id.run do
  let (h,s) := shrinkCtx g (footprint x)
  return h == [.index (.var 0),.index (.univ 0)] && run s x == .var 0 && run s a == .var 1

-- An out-of-range bit cannot introduce a new requirement.
#guard Id.run do
  let (ids,h,s) := projection g (footprint x ||| (1 <<< 12))
  return ids == [1,3] && h == [.index (.var 0),.index (.univ 0)] &&
    run s x == .var 0 && run s a == .var 1

-- The annotation of the middle binder itself needs the oldest binder.
#guard dependencies [.index (.var 0), .index (.var 0), .index (.univ 0)] 1 == [0,1,2]

example {m n : Nat} (i : Nat) : i ∈ dependencies g (m ||| n) ↔
    i ∈ dependencies g m ∨ i ∈ dependencies g n :=
  dependencies_union g m n _ (fun _ _ => by rw [Nat.testBit_or,Bool.or_eq_true]) i

-- Adding x alone to the empty cover breaks closure: its type needs A.
example : Covers g 0 (fun _ => False) ∧ ¬ Covers g 0 (fun i => i = 1) := by
  constructor
  · simp [Covers]
  · intro h
    have bad : 3 = 1 := h.2 1 (.index (.var 1)) rfl rfl 1 (by decide) (by decide)
    contradiction

#guard (shrinkCtx g 0).1.isEmpty
#guard (shrinkCtx g (footprint (.pack (.univ 0) (.var 0) x))).1.length == 4

-- Domains of immediate redexes still need checking. Bound positions disappear.
#guard footprint (.app (.lam .once .index (.var 2) (.var 0)) (.univ 0)) == 4
#guard footprint (.split (.var 0) (.var 1) (.pack (.var 0) (.var 1) (.var 4))) == 5
#guard footprint (.elim "F" [] (.univ 0) [.var 0,.var 3] (.var 1)) == 11

-- Only the expected type needs the last name. Its charge is zero.
private def scope4 : Scope := { names := [.index,.pass .linear,.pass .reuse,.index] }
#guard Id.run do
  let (s,r) := scope4.select (footprint x ||| footprint a)
  return s.names == [.pass .linear,.index] && run r.sub x == .var 0 && run r.sub a == .var 1 &&
    s.sub 0 == x && s.sub 1 == a && r.back 0 == some 1 && r.back 1 == some 3
#guard (scope4.select 0).1.names.isEmpty

example {D : Fams} {S : Scope} {t b : Expr} (k : Known D S) (j : CheckedTerm D S t b) :
    let (T,r) := S.select (footprint t ||| footprint b)
    Nonempty (Known D T) ∧ CheckedTerm D T (run r.sub t) (run r.sub b) :=
  ⟨⟨k.select _⟩,j.select⟩

#print axioms Yuta.Typing.strengthen
#print axioms Yuta.Typing.shrink_min
#print axioms Yuta.Admission.CheckedTerm.select
#print axioms Yuta.Admission.Known.select


private def accept {D : Fams} {S : Scope} (ok : Yuta.Typing.Ready D.sig) (k : Yuta.Admission.Known D S)
    (t ty : Expr) : Bool :=
  match termR ok k t ty with
  | .isTrue _ => true
  | .isFalse _ => false

-- Recheck the projected lazy cells with the ordinary checker. A is an
-- index, x is linear. In both scopes x must be spent.
#guard Id.run do
  let d := (default : Surface.Env).kernel
  let ok := d.log.tabled.table.2.ready
  let k := Yuta.Admission.Known.empty.bind ok (.index (.univ 0)) ⟨1,.univ⟩
  let k := k.bind ok (.index (.univ 0)) ⟨1,.univ⟩
  let k := k.bind ok ⟨.pass .linear,.var 1⟩ ⟨0,by
    rw [show Expr.univ 0 = lift (1+1) (.univ 0) from by simp [lift,mapVars]]
    exact .var (b := .index (.univ 0)) (i := 1) (by simp [lift,mapVars]; rfl)⟩
  let k := k.bind ok (.index (.univ 0)) ⟨1,.univ⟩
  let small := k.select (footprint x ||| footprint a)
  return accept ok k x a && accept ok small (.var 0) (.var 1) &&
    !(accept ok k (.univ 0) (.univ 1)) && !(accept ok small (.univ 0) (.univ 1))

end Tests.Strengthening
