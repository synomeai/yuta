import Yuta.Kernel_Copies

/-! Search raw terms for failure of preservation under one parallel step.
Run with `lake env lean --run Tests/OneContext/Copies.lean`. -/
namespace CopySearch
open Yuta.Term Yuta.Metatheory Expr Yuta.Admission
open Yuta.Typing (Sig Decl)

def d : Sig := { fams := [
  ⟨"F",2,some [1],⟨[.univ 0,.univ 0],[]⟩⟩,
  ⟨"G",2,some [0,1],⟨[],[]⟩⟩,⟨"H",0,some [],⟨[],[]⟩⟩] }

-- Admission propagates marks through applications and copied binders.
-- Normal forms consult the arity of an opaque constant instead.
#guard Id.run do
  let sig := { d with holes := [⟨"X",.index (.univ 0),some 1⟩] }
  let check := fun t mode => copies sig (fun _ => false) t mode
  let pair := sigma .copied .linear (univ 0) (var 0)
  let opaqueApp := app (global "X") (univ 0)
  let nested := fam "F" [var 0,univ 0]
  return check pair .admission && !check pair .normal &&
    !check opaqueApp .admission && check opaqueApp .normal &&
    !check (global "X") .normal && !check nested (.bounded 1) &&
    check nested (.bounded 2) && !check (fam "F" [univ 0]) .normal

/-- Negative control. Marking the lambda parameter lets β replace a marked
variable by an arbitrary argument. -/
def broken (d : Sig) (free : Nat → Bool) : Expr → Bool
  | .univ _ | .pi .many .. => true
  | .var i => free i
  | .app f _ => broken d free f
  | .lam _ _ _ t => broken d (under .copied free) t
  | .fam k xs => match (d.find k).bind Decl.share with
    | some ps => ps.all fun i => if h : i < xs.length then broken d free xs[i] else false
    | none => false
  | .sigma b c a e => (!b.consumes || broken d free a) && (!c.consumes || broken d (under b free) e)
  | _ => false
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.getElem_mem h); simp_wf; omega)

structure Trial where
  src : Expr
  dst : Expr
  step : Par src dst

def lam1 := Expr.lam .once .copied (.univ 0)
def beta (t x : Expr) : Trial := ⟨app (lam1 t) x,_,.beta (.same _) (.same _)⟩
def atoms : Array Expr := #[var 0,var 1,var 2,var 3,var 4,univ 0,.global "x",.fam "H" [],.fam "F" [],.fam "U" []]

def next (n : Nat) := (1664525*n+1013904223)%4294967296

def gen : Nat → Nat → Trial
  | 0,n => let x := atoms[n%atoms.size]!; ⟨x,x,.same _⟩
  | k+1,n =>
    let a := next n
    let b := next (n+314159)
    let ⟨x,y,p⟩ := gen k a
    let ⟨u,v,q⟩ := gen k b
    match (n/256)%15 with
    | 0 => ⟨_,_,.app p q⟩
    | 1 => ⟨lam1 u,_,.lam .univ q⟩
    | 2 => ⟨sigma .copied (.linear) x u,_,.sigma p q⟩
    | 3 => ⟨sigma (.reuse) (.linear) x u,_,.sigma p q⟩
    | 4 => ⟨fam "F" [x,u],_,.fam (.cons p (.cons q .nil))⟩
    | 5 => ⟨fam "G" [x,u],_,.fam (.cons p (.cons q .nil))⟩
    | 6 => ⟨fam "F" [u],_,.fam (.cons q .nil)⟩
    | 7 => ⟨app (var (a%5)) u,_,.app .var q⟩
    | 8 => ⟨pi .many .index x u,_,.pi p q⟩
    | 9 => ⟨split (pack x u x) x u,_,.pair q q p⟩
    | 10 => ⟨elim "F" [[false]] x [u] (.intro "F" 0 [x]),app v y,
        .iota (b' := v) (bits := [false]) p (.cons q .nil) (.cons p .nil) rfl rfl rfl⟩
    | _ => ⟨app (lam1 u) x,_,.beta q p⟩

structure Counts where
  total : Nat := 0
  changed : Nat := 0
  yes : Nat := 0
  bad : Nat := 0
  mutant : Nat := 0
  deriving Repr
def check (c : Counts) (mask : Nat) (p : Trial) : Counts :=
  let f := fun i => mask.testBit i
  let h := copies d f p.src
  { total := c.total+1, changed := c.changed+(p.src != p.dst).toNat, yes := c.yes+h.toNat,
    bad := c.bad+(h && !copies d f p.dst).toNat, mutant := c.mutant+(broken d f p.src && !broken d f p.dst).toNat }

def report (c : Counts) : IO Unit := do
  IO.println (repr c)
  unless c.bad == 0 && c.mutant > 0 do throw (IO.userError "unexpected preservation counts")

def test : IO Unit := do
  let mut c : Counts := {}
  for m in [:32] do
    for t in atoms do
      for x in atoms do
        let ⟨p,_,h⟩ := beta t x
        let trials : Array Trial := #[
          beta t x, beta (lam1 (app t (var 0))) x, ⟨app p x,_,.app h (.same _)⟩,
          beta (sigma .copied (.reuse) x (app t (var 1))) x,
          ⟨sigma .copied (.reuse) x p,_,.sigma (.same _) h⟩,
          ⟨fam "F" [x,p],_,.fam (.cons (.same _) (.cons h .nil))⟩,
          ⟨fam "F" [p],_,.fam (.cons h .nil)⟩,
          ⟨fam "G" [p,p],_,.fam (.cons h (.cons h .nil))⟩,
          ⟨app (var 0) p,_,.app .var h⟩, beta (app (var 1) t) x]
        for r in trials do c := check c m r
  report c
  c := {}
  let mut n := 20261227
  for _ in [:100000] do
    n := next n
    c := check c (n/65536) (gen (1+n%7) n)
  report c

end CopySearch

def main := CopySearch.test
