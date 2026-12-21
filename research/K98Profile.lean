import K98.Batch
open Yuta.K98 Yuta.K98.Batch Yuta.K7 Yuta.Mixed
namespace Profile
def carrier : Term n := .pi .many .linear (.univ 0) (.univ 0)
def ctx : (n : Nat) → Ctx n
  | 0 => .nil
  | n+1 => .bind (ctx n) .reuse carrier
@[noinline] def timed (s : String) (n : Nat) (f : Nat → Bool) : IO Unit := do
  let t ← IO.monoNanosNow
  let mut k := 0
  for i in [:n] do
    if f i then k := k + 1
  IO.println s!"{s},{n},{k},{(← IO.monoNanosNow) - t}"
def profile (n : Nat) (h : 0 < n) : IO Unit := do
  let g : PairGoal n := ⟨.linear,.linear,carrier,carrier⟩
  let Γ := ctx n
  let i := fun j : Nat => (⟨j % n,Nat.mod_lt _ h⟩ : Fin n)
  let t := fun j => Term.pack g.ty (.var (i j)) (.var (i j))
  let d := fun j => Summary.mk (Yuta.K1.basis (i j)) (.var (i j))
  IO.println s!"n={n}"
  timed "lookup" 32 fun j => lookup Γ (i j) == carrier
  timed "infer" 32 fun j => (infer Γ (t j)).isSome
  timed "scan" 32 fun j => (scan exactView Γ (t j)).isSome
  timed "layout" 32 fun j => (layout Γ (i j)).isSome
  timed "modes" 32 fun j => modes Γ (i j) == .reuse
  timed "fits" 32 fun j => fits Γ (d j) (d j)
  timed "exec" 32 fun j => executable Γ (t j)

def env (b : Mode) : (n : Nat) → Ctx n
  | 0 => .nil
  | n+1 => .bind (env b n) b carrier

@[noinline] def measureList (work : Unit → List (Term n)) : IO (List (Term n) × Nat) := do
  let start ← IO.monoNanosNow
  let out := work ()
  let stop ← IO.monoNanosNow
  return (out,(stop - start) / 1000)

def compareBatch (b : Mode) (n k : Nat) : IO Unit := do
  let Γ := env b n
  let g : PairGoal n := ⟨.linear,.linear,carrier,carrier⟩
  let ts := (List.ofFn (fun i : Fin n => Term.var i)).take k
  let (base,t0) ← measureList fun _ => reference 12 Γ g ts ts
  let (cached,t1) ← measureList fun _ => select 12 Γ g ts ts false
  let (pruned,t2) ← measureList fun _ => select 12 Γ g ts ts true
  unless base == cached && cached == pruned do throw (IO.userError "result mismatch")
  let rs := ts.map (prepare (view 12) Γ)
  let cap := limit g rs
  let need := mass (lo ∘ modes Γ)
  let pairs := (rs.filter (possible Γ g need cap)).length * ts.length
  IO.println s!"{repr b},{n},{k},{pairs},{base.length},{t0},{t1},{t2}"
end Profile

def main : IO Unit := do
  IO.println "stage,repetitions,success,ns"
  for n in [8,12,16,32] do
    if h : 0 < n then Profile.profile n h
  IO.println "mode,context,k,remaining,solutions,reference_us,cached_us,pruned_us"
  for n in [8,16,32,64] do Profile.compareBatch .reuse n 8
  for k in [4,8,16,32] do
    Profile.compareBatch .reuse 32 k
    Profile.compareBatch .linear 32 k
