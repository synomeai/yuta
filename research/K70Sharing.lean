import research.K70Borrow

namespace Research.K70.Sharing
open Yuta.K7 Borrow
def work : Nat → Term 1
  | 0 => .var 0
  | n+1 => .app (.lam .once .linear key (.var 0)) (work n)
def output : Term n := .sigma .reuse .reuse key key
def shared (n : Nat) : Term 1 :=
  .app (.lam .once .reuse key (.pack output (.var 0) (.var 0))) (work n)
def expanded (n : Nat) : Term 1 := .pack output (work n) (work n)
theorem inline (n : Nat) : Conv.Path (shared n) (expanded n) := .beta

def input := Ctx.bind .nil .reuse key
def single := Ctx.bind .nil .linear key
#guard (check 16 single (work 4)).isSome
#guard (check 16 single (shared 4)).isNone
#guard (check 16 single (expanded 4)).isNone

-- Big-step derivations for just the live fragment in this test.
inductive Cost : Nat → List Value → Code → Value → Nat → Prop
  | lookup : env[i]? = some v → Cost (f+1) env (.var i) v 0
  | fn : Cost (f+1) env (.lam t) (.closure t env) 0
  | app : Cost f env g (.closure body saved) a → Cost f env x v b →
      Cost f (v :: saved) body w c → Cost (f+1) env (.app g x) w (a+b+c+1)
  | pair : Cost f env x v a → Cost f env y w b →
      Cost (f+1) env (.pack (some x) (some y)) (.pair (some v) (some w)) (a+b)

theorem Cost.agrees (h : Cost f env t v n) : run f env t = some v := by
  induction h with
  | lookup e => exact e
  | fn => rfl
  | app _ _ _ a b c => simp [run,a,b,c]
  | pair _ _ a b => simp [run,a,b]

def chain : Nat → Code
  | 0 => .var 0
  | n+1 => .app (.lam (.var 0)) (chain n)
def dup (x : Code) := Code.pack (some x) (some x)
def bindOnce (n : Nat) := Code.app (.lam (dup (.var 0))) (chain n)
def result (v : Value) := Value.pair (some v) (some v)

theorem chainCost (v : Value) (n : Nat) : Cost (n+2) [v] (chain n) v n := by
  induction n with
  | zero => exact .lookup rfl
  | succ n ih =>
    have p := Cost.app (Cost.fn (f := n+1) (t := .var 0)) ih (Cost.lookup (i := 0) (f := n+1) (v := v) rfl)
    simpa [chain] using p

theorem costs (v : Value) (n : Nat) :
    Cost (n+3) [v] (bindOnce n) (result v) (n+1) ∧
    Cost (n+3) [v] (dup (chain n)) (result v) (n+n) := by
  constructor
  · have p := Cost.app (Cost.fn (f := n+1) (t := dup (.var 0))) (chainCost v n)
      (Cost.pair (Cost.lookup (i := 0) (f := n) (v := v) rfl)
        (Cost.lookup (i := 0) (f := n) (v := v) rfl))
    simpa [bindOnce,result] using p
  · exact .pair (chainCost v n) (chainCost v n)

example : compile 16 input (shared 4) = some (bindOnce 4) := rfl
example : compile 16 input (expanded 4) = some (dup (chain 4)) := rfl
end Research.K70.Sharing
