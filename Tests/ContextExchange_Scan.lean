import Yuta.Surface_ContextExchange_Finite
import Yuta.Surface_ContextExchange_Join

open Yuta.ContextExchange
open Yuta.ContextExchange.Join

inductive Atom where
  | left (x y : Bool)
  | right (x y : Bool)
  | mismatch
  deriving DecidableEq

def bits := [false,true]
def allAtoms := Atom.mismatch :: (bits.flatMap fun x =>
  bits.flatMap fun y => [Atom.left x y,Atom.right x y])

theorem full (x : Atom) : x ∈ allAtoms := by
  cases x with
  | mismatch => decide
  | left x y | right x y => cases x <;> cases y <;> decide

def program (t u : Join.Table) (f g : Bool → Bool) : Finite.Table Atom where
  facts := allAtoms
  full := full
  ok := fun x => x != .mismatch
  rules := (bits.flatMap fun x => [([],Atom.left x (f x)),([],Atom.right x (g x))]) ++
    (bits.flatMap fun x => bits.flatMap fun y => bits.flatMap fun a => bits.flatMap fun b =>
      if t x y == u a b then [] else [([Atom.left x a,.right y b],.mismatch)])

def tables : List Join.Table := bits.flatMap fun a => bits.flatMap fun b =>
  bits.flatMap fun c => bits.map fun d => fun x y =>
    if x then (if y then d else c) else (if y then b else a)

def main : IO Unit := do
  for t in tables do
    for u in tables do
      let direct := Join.check t u
      let mut found := false
      for f in choices do
        for g in choices do
          let ok := Finite.check (program t u f g)
          if ok != decide (∀ x y, t x y = u (f x) (g y)) then
            throw (IO.userError "local closure disagrees with fixed map test")
          found := found || ok
      if found != direct then throw (IO.userError "existence mismatch")
      IO.println (if found then "1" else "0")
