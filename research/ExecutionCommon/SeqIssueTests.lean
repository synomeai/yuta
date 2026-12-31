import SeqIssue
namespace Yuta.Admission.SeqIssue.Tests
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine WalkWith Research.Ownership
open YutaUsage (Mode)
def D : Fams := {sig := {}}
theorem ready : Ready D.sig := Tabled.nil.table.2.ready
def lin := Mode.pass .linear
def loan := Mode.pass .reuse
def A := Expr.univ 1
def U := Expr.univ 0
def ty := Expr.sigma lin lin A A
def S := (({} : Scope).bind ⟨lin,A⟩).bind ⟨lin,A⟩
def n : Known D S :=
  ((Known.empty (D := D)).bind ready ⟨lin,A⟩ ⟨_,.univ⟩).bind ready ⟨lin,A⟩ ⟨_,.univ⟩

def out (i j : Nat) := Id.run do
  let .yes a := walkBoth ready n ty | return none
  let .yes l := walkBoth ready n (.var i) | return none
  let .yes r := walkBoth ready n (.var j) | return none
  let v := pack (fun _ => some 7) some ready n.formed
    (a := ty) (b := lin) (c := lin) (A := A) (B := A) (.refl _) a.good l r true
  let some p := (close _ _ v).run | return none
  return some (p.val.2.1.code [true,true],p.val.2.2.map fun z => (z 0,z 1))

#guard (out 0 1).any fun (c,rs) => match c with
  | .pair true true (.slot 0) (.slot 1) => rs == [(some 7,none),(none,some 7)]
  | _ => false
#guard (out 1 0).any fun (_,rs) => rs == [(none,some 7),(some 7,none)]
#guard (out 0 0).isNone

def fn := Expr.pi .once lin A A
def F := ({} : Scope).bind ⟨lin,fn⟩
def kn : Known D F := Known.empty.bind ready ⟨lin,fn⟩ ⟨_,.pi .univ .univ⟩

theorem fnTyped : Types D.sig F.ctx (F.at_ (.var 0)) fn := by
  have e : F.at_ (.var 0) = .var 0 := by rw [Scope.at_,place]; rfl
  rw [e]
  simpa [lift,fn,A,mapVars] using (Yuta.Typing.Derivation.var (g := F.ctx) (d := D.sig) (b := ⟨lin,fn⟩) (i := 0) rfl)

def callOK := Id.run do
  let .yes l := walkBoth ready kn (.var 0) | return false
  let .yes r := walkBoth ready kn U | return false
  let v := app (fun _ => some 3) some ready kn.formed (f := .var 0) rfl
    (k := .once) (b := lin) (A := A) (B := A) fnTyped l r true
  let some p := (close _ _ v).run | return false
  return match p.val.2.1.code [true] with
    | .call (.slot 0) .absent => p.val.2.2.map (· 0) == [some 3,none]
    | _ => false
#guard callOK

def tree := (default : Surface.Kernel).push (.data "N" false false
  ⟨[],[⟨[],[]⟩,⟨[.child lin [],.child lin [],.child lin []],[]⟩]⟩ none)
def z := Expr.intro "N" 0 []

def branch (d : Surface.Kernel) := Id.run do
  let ok := d.log.tabled.table.2.ready
  let k := d.module.known
  let .intro key _ _ := d.entry z | return false
  let leaf := Expr.intro key 0 []
  match h : d.fams.sig.find key with
  | none => return false
  | some f => match e : f.shape.rows[1]? with
    | none => return false
    | some _row =>
      let .yes x := walkBoth ok k leaf | return false
      let vs : Each (Visit d.fams d.module.scope) [leaf,leaf,leaf] := .cons x (.cons x (.cons x .nil))
      let ws := Each.cons x.good (.cons x.good (.cons x.good .nil))
      let v := node noneHeld (fun _ => none) ok k.formed h e vs true
        (filledAt ok k.formed (outsEq ws) (allHas ws) _)
      let some p := (close _ _ v).run | return false
      return match p.val.2.1.code [] with
        | .node _ 1 [_,_,_] => p.val.2.2.length == 3
        | _ => false

#guard tree.any branch

def reuseOK := Id.run do
  let k := (Known.empty (D := D)).bind ready ⟨loan,A⟩ ⟨_,.univ⟩
  let .yes a := walkBoth ready k ty | return false
  let .yes l := walkBoth ready k (.var 0) | return false
  let v := pack (fun _ => some 9) (fun _ => none) ready k.formed
    (a := ty) (b := lin) (c := lin) (A := A) (B := A) (.refl _) a.good l l true
  let some p := (close _ _ v).run | return false
  return p.val.2.2.map (· 0) == [none,none] && (p.val.1 0).get 1 == .many
#guard reuseOK

-- Ownership cannot be assigned from the total. Both allocations below
-- use the same linear name, cost and instruction shape.
theorem noSideFromTotal :
    ¬ ∃ choose : Uses → Bool, ∀ u v, (plus u v 0).get 1 = .once →
      (choose (plus u v) = true ↔ used u 0) := by
  rintro ⟨choose,spec⟩
  have l := (spec (delta 0) zero rfl).mpr (by unfold used; decide)
  have r := spec zero (delta 0) rfl
  rw [plusComm] at r
  exact (r.mp l) rfl

-- A suffix of Hands cannot be checked against the entire root budget.
def single : Scope := {names := [lin]}
theorem suffixCounterexample :
    Budget single.frame (plus (delta 0) zero) ∧ ¬ Budget single.frame zero := by
  constructor
  · intro j b h
    cases j with
    | zero => cases h; decide
    | succ => cases h
  · intro h
    have bad := (h 0 ⟨lin,U⟩ rfl).exact rfl
    have e := congrArg (fun d : Count => d.get 1) bad
    cases e

-- Both children could claim the same ticket before budget validation.
theorem premature :
    let p := IssuedOnly.Ledger.piece (ticket 0 4) some (delta 0)
    p 0 = some 4 ∧ ¬ Research.Ownership.Join p p (ticket 0 4) := by
  refine ⟨rfl,fun h => ?_⟩
  rcases h 0 with ⟨e,_⟩|⟨e,_⟩ <;> cases e

-- A universe at the wrong level still has zero usage.
def wrongType := Id.run do
  let .yes a := walkBoth ready Known.empty ty | return false
  let .yes l := walkBoth ready Known.empty A | return false
  let k := Known.empty (D := D)
  let make := fun (_ : Unit) => pack noneHeld (fun _ => none) ready k.formed
    (a := ty) (b := lin) (c := lin) (A := A) (B := A) (.refl _) a.good l l true
  let ans : Answer D.sig [] (({} : Scope).at_ (.pack ty A A)) := by
    rw [atPack]
    exact packChecked ready k.formed (.yes 2 (by simp only [Scope.at_,ty,A,place]; exact .sigma .univ .univ))
      (l.eq ▸ l.ans) (l.eq ▸ l.ans)
  return (close _ _ (make ())).run.isSome && !(checked _ _ ready k.formed
    (a := ty) ⟨_,.sigma .univ .univ⟩ ans make).run.isSome
#guard wrongType
#print axioms noSideFromTotal
#print axioms suffixCounterexample
#print axioms premature
end Yuta.Admission.SeqIssue.Tests
