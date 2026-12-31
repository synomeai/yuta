import Tests.Witnesses
import Yuta.Kernel.Noninterference

namespace Tests.ErasureBoundary
open Yuta.Term Yuta.Admission Tests.ContextExchange Tests.Witnesses Surface.Machine

private def bit := tag "B" 0
private def identityAt (a : Expr) := Expr.lam .once (.pass .linear) a (.var 0)
private def ignoreBit := Expr.lam .once .index B bit
private def indirect := Expr.app (identityAt (.pi .once .index B B)) ignoreBit

private def compileCall (f x a : Expr) : Option Code := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok []
  let r ← Direct.checked ok c.known (.app f x) a
  return r.output.code []

private def observe (f x : Expr) (fuel : Nat) : Option Bool := do
  match evalAt fuel [] (← compileCall f x B) with
  | .ok (.node "B" 0 []) => some true
  | .error e => if e == tooDeep then some false else none
  | _ => none

private def deep := (List.range 6).foldl (fun x _ => .app (identityAt B) x) bit

-- Both callees ignore their index. Neither call evaluates it.
-- A rejected term gives none, so rejection cannot masquerade as a depth error.
#guard observe ignoreBit deep 4 == some true
#guard observe indirect bit 4 == some true
#guard observe indirect deep 4 == some true
#guard observe indirect deep 16 == some true

-- Force a logical use even when the argument has zero runtime weight.
private def passes (m : YutaUsage.Mode) (direct : Bool) : Option Bool := do
  let a := if m == .copied then Expr.univ 0 else B
  let arg := if m == .copied then Expr.app (identityAt a) B else deep
  let pair := Expr.sigma m (.pass .linear) a B
  let fn := Expr.lam .once m a (.pack pair (.var 0) bit)
  let f := if direct then fn else Expr.app (identityAt (.pi .once m a pair)) fn
  match ← compileCall f arg pair with
  | .call _ .absent => some false
  | .call _ _ => some true
  | _ => none

#guard [true,false].all fun direct =>
  [.index,.copied,.pass .erased,.pass .ghostReuse].all (fun m => passes m direct == some false) &&
  [.pass .linear,.pass .reuse].all (fun m => passes m direct == some true)
#guard (compileCall indirect (.univ 0) B).isNone
#guard observe (.app (identityAt (.pi .once (.pass .linear) B B)) (identityAt B)) deep 4 == some false

-- Changing an index can specialize the layout of a pair. Both calls
-- return the same bit, but only one evaluates the first field.
private def layout := Expr.lam .once .index (.univ 0)
  (.split (.pack (.var 0) deep bit) B (.var 0))
private def shape (m : YutaUsage.Mode) := Expr.sigma m (.pass .linear) B B
#guard observe layout (shape .index) 5 == some true
#guard observe layout (shape (.pass .reuse)) 5 == some false
#guard observe layout (shape (.pass .reuse)) 16 == some true

-- The parameter occurs in a logically consumed field, even though
-- changing the entire argument cannot affect any evaluator.
private def hidden (x : Expr) :=
  Expr.app (.lam .once (.pass .erased) B (.pack (shape (.pass .erased)) (.var 0) (.var 1))) x

example {d : Yuta.Typing.Sig} {s : Scope} {x y : Expr}
    {α : Type} {o : Native.Ops α} {l c c'}
    (a : Generates o d s l (hidden x) c) (b : Generates o d s l (hidden y) c') : c = c' := by
  have h : SameRuntime d s (hidden x) s (hidden y) := by
    apply SameRuntime.erasedBeta rfl rfl
    refine .pack (.refl _) (.refl _) rfl rfl (by intro; contradiction) ?_
    intro _
    exact .slot
  exact h.generated o a b

private def layoutBit : Code → Bool
  | .call (.fn (.split (.pair b _ _ _) _)) .absent => b
  | _ => false

private theorem bitOfLayout {d : Yuta.Typing.Sig} {s : Scope} {m l c}
    (h : Emits d s l (.app layout (shape m)) c) : layoutBit c = m.live := by
  unfold layout at h
  cases h with
  | app => contradiction
  | redex body _ =>
    cases body with | unpack _ pair _ =>
    cases pair with | pack eq _ _ =>
    have j : Yuta.Metatheory.Join (.sigma m (.pass .linear) B B) _ := eq
    obtain ⟨rfl,_,_⟩ := j.sigma
    rfl

theorem differentLayout {d : Yuta.Typing.Sig} {s : Scope} {l c c'}
    (a : Emits d s l (.app layout (shape .index)) c)
    (b : Emits d s l (.app layout (shape (.pass .reuse))) c') : c ≠ c' := by
  rintro rfl
  exact Bool.false_ne_true ((bitOfLayout a).symm.trans (bitOfLayout b))

-- A live outer binder still uses the raw occurrence test. The two
-- erased arguments to the inner call change that test.
private def outer (x : Expr) := Expr.lam .once (.pass .reuse) B (.app indirect x)
#guard observe (outer bit) deep 5 == some true
#guard observe (outer (.var 0)) deep 5 == some false
#guard observe (outer (.var 0)) deep 16 == some true


-- Open the exact same body under the visible substitution, obtaining
-- its checked bill before the binder disappears from the outer bill.
private def withBill (body : Expr) : Option (Bool × Bool × Bool) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let n ← checked ok []
  let arg ← Direct.checked ok n.known deep B
  let k := n.known.put (m := .pass .reuse) arg.typed arg.formed
  let q ← Direct.checked ok k body B
  let c := betaWithBill Native.instructions q.cost body (q.output.code [true])
    (Thunk.mk fun _ => arg.output.code [])
  let used := (q.cost.den 0).get 1 != 0
  let read := (free body).headD false
  match evalAt 5 [] c with
  | .ok (.node "B" 0 []) => some (used,read,true)
  | .error e => if e == tooDeep then some (used,read,false) else none
  | _ => none

-- A raw occurrence alone and a nonzero bill alone both overestimate.
#guard withBill (.app indirect bit) == some (false,false,true)
#guard withBill (.app indirect (.var 0)) == some (false,true,true)
#guard withBill (.app (.lam .once (.pass .reuse) B bit) (.var 0)) == some (true,false,true)
#guard withBill (.var 0) == some (true,true,false)

example : SameLayout (shape .index) (shape (.pass .ghostReuse)) := by
  unfold shape
  rw [SameLayout.iff_of_join (.refl _) (.refl _)]
  exact ⟨rfl,rfl⟩

example : ¬ SameLayout (shape .index) (shape (.pass .reuse)) := by
  unfold shape
  rw [SameLayout.iff_of_join (.refl _) (.refl _)]
  decide

example {D : Fams} {s : Scope} {x y : Expr} {u : Uses}
    (ok : Yuta.Typing.Tidy D.sig) (a : Admit D s true (hidden x) u) :
    SameRuntime D.sig s (hidden x) s (hidden y) := by
  apply Stable.beta _ ok rfl a
  simp only [Stable]
  exact ⟨.ofJoin (.refl _),trivial,trivial⟩
end Tests.ErasureBoundary
