import K11.Interaction

namespace Yuta.K11.Guarantee
open K7 Interaction

@[match_pattern] def send : Code := .lam (.lam (.app (.var 1) (.var 0)))
@[match_pattern] def pair : Code := .lam (.lam (.lam (.app
  (.app (.var 3) (.var 1)) (.app (.app (.var 3) (.var 2)) (.var 0)))))
@[match_pattern] def direct : Code := .lam (.lam (.lam (.app (.var 1) (.app (.var 2) (.var 0)))))

def invoke (f : Code) (a b : Nat) (v : Value) :=
  do
    let op ← run 16 [] send
    let entry ← run 16 [op] f
    run 16 [entry,tag a,tag b,v] (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 3))

def mark (a : Nat) (v : Value) := Value.pair (some (.atom a)) (some v)
def Law (f : Code) := ∀ a b v, invoke f a b v = some (mark b (mark a v))

theorem viaSend : Law pair := by intro a b v; rfl
theorem viaDirect : Law direct := by intro a b v; rfl

def skip : Code := .lam (.lam (.lam (.var 0)))
theorem skipped : ¬ Law skip := by
  intro ok
  have h := ok 1 2 (.atom 0)
  change some (Value.atom 0) = some (mark 2 (mark 1 (.atom 0))) at h
  cases h

-- A small proof registry for exactly two compiled entry forms.


structure Certified (o : Object) where
  code : Code
  bound : o.codes = [code,send]
  evidence : Law code

def admit (o : Object) : Option (Certified o) :=
  match h : o.codes with
  | [.lam (.lam (.lam (.app (.app (.var 3) (.var 1))
       (.app (.app (.var 3) (.var 2)) (.var 0))))),
     .lam (.lam (.app (.var 1) (.var 0)))] => some ⟨pair,h,viaSend⟩
  | [.lam (.lam (.lam (.app (.var 1) (.app (.var 2) (.var 0))))),
     .lam (.lam (.app (.var 1) (.var 0)))] => some ⟨direct,h,viaDirect⟩
  | _ => none

theorem exchange {p q : Object} (l : Certified p) (r : Certified q) (a b : Nat) (v : Value) :
    invoke l.code a b v = invoke r.code a b v := (l.evidence a b v).trans (r.evidence a b v).symm

end Yuta.K11.Guarantee
