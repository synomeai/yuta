import K2.Erase

/-! A small reference evaluator for projected code. Weak head only. -/
namespace Yuta.K2.Conv.Code
variable {n m : Nat}

def rename {n m : Nat} (ρ : Ren n m) : Code n → Code m
  | .var i => .var (ρ i)
  | .lam b => .lam (rename (up ρ) b)
  | .app f x => .app (rename ρ f) (rename ρ x)

def replace {n m : Nat} (σ : Fin n → Code m) : Code n → Code m
  | .var i => σ i
  | .lam b => .lam (replace (Fin.cases (.var 0) (fun i => rename Fin.succ (σ i))) b)
  | .app f x => .app (replace σ f) (replace σ x)

def step : Code n → Option (Code n)
  | .app (.lam b) x => some (replace (Fin.cases x Code.var) b)
  | .app f x => (step f).map (fun g => .app g x)
  | _ => none

def run : Nat → Code n → Option (Code n)
  | 0, t => if (step t).isNone then some t else none
  | f+1, t => match step t with
    | none => some t
    | some s => run f s

end Yuta.K2.Conv.Code
