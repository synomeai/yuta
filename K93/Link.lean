import K93.Environment

namespace Yuta.K93
open K92 Mixed

-- Ports are named by their occurrence in the client. Two occurrences of
-- the same type need not have the same provider. A goal may mention all of them.
structure Port where
  mode : Mode
  ty : T

structure Client where
  imports : List Pin
  ports : List Port
  body : T
  result : T
  laws : List T := []

structure OpenClient where
  names : Map
  ports : List Port
  body : T
  result : T
  laws : List T

def prepare (r : Registry) (c : Client) (n : Nat) : Check OpenClient := do
  let m ← imports r c.imports
  let e := r.publicEnv
  let mut ctx : Context := []
  let mut ports := []
  for p in c.ports do
    let a ← relocate m p.ty
    wellFormed e n a
    kernel (K92.permits e n p.mode a)
    ctx := ⟨p.mode,a,false⟩ :: ctx
    ports := ports ++ [Port.mk p.mode a]
  let b ← relocate m c.body
  let a ← relocate m c.result
  let laws ← c.laws.mapM (relocate m)
  for goal in a :: laws do
    let _ ← kernel (sortOf e n (← kernel (judge e n ctx goal)))
  let checked ← kernel (judge e n ctx b)
  let _ ← kernel (discharge ctx checked.uses ctx.length)
  kernel (equal e n checked.ty a)
  return ⟨m,ports,b,a,laws⟩

structure Linked where
  binding : List Key
  goals : List T
  code : IR

def choose (r : Registry) (k : Key) : Check Export :=
  match r.exports.find? (fun a => a.1 == k) with
  | some (_,x) => pure x
  | none => throw (.unknown k)

-- Exact coverage: one closed evidence term per instantiated goal.
def verifyOne (r : Registry) (names : Map) (n i : Nat) (goal q : T) : Check Unit := do
  let proof ← relocate names q
  let h ← kernel (judge r.publicEnv n [] proof)
  let _ ← kernel (sortOf r.full n (← kernel (judge r.full n [] goal)))
  match equal r.full n h.ty goal with
  | .ok _ => pure ()
  | .error .mismatch => throw (.law i)
  | .error err => throw (.kernel err)

def verifyAll (r : Registry) (names : Map) (n : Nat) : Nat → List T → List T → Check Unit
  | _,[],[] => .ok ()
  | i,t::ts,q::qs => (verifyOne r names n i t q).bind fun _ => verifyAll r names n (i+1) ts qs
  | _,_,_ => .error .arity

theorem coverage (r : Registry) (names : Map) (n i : Nat) (ts qs : List T) :
    verifyAll r names n i ts qs = .ok () ↔ ts.length = qs.length ∧
    ∀ j t q, ts[j]? = some t → qs[j]? = some q →
      verifyOne r names n (i+j) t q = .ok () := by
  induction ts generalizing qs i with
  | nil => cases qs <;> simp [verifyAll]
  | cons a ts ih =>
    cases qs with
    | nil => simp [verifyAll]
    | cons b qs =>
      rw [verifyAll]
      cases e : verifyOne r names n i a b with
      | error err =>
        constructor
        · intro h; contradiction
        · rintro ⟨_,h⟩
          have z := h 0 a b rfl rfl
          rw [Nat.add_zero,e] at z
          contradiction
      | ok z =>
        change verifyAll r names n (i+1) ts qs = .ok () ↔ _
        rw [ih]
        constructor
        · rintro ⟨len,h⟩
          refine ⟨congrArg Nat.succ len,?_⟩
          intro j t q x y
          cases j with
          | zero => cases x; cases y; exact e
          | succ j =>
            rw [show i+j.succ = i+1+j by omega]
            exact h j _ _ x y
        · rintro ⟨len,h⟩
          refine ⟨Nat.succ.inj len,?_⟩
          intro j t q x y
          rw [show i+1+j = i+j.succ by omega]
          exact h (j+1) _ _ x y

-- Keep selection explicit so the preservation proof can identify each image.
def selectTerms (r : Registry) (n : Nat) :
    List (Key × Mode) → List Key → List Port → Check (List T)
  | _,[],[] => .ok []
  | seen,k::ks,p::ps => do
    let x ← choose r k
    kernel (equal r.publicEnv n x.ty p.ty)
    if seen.any (fun (a,b) => a == k && !(K7.many b && K7.many p.mode)) then
      throw (.conflict k)
    let tail ← selectTerms r n ((k,p.mode)::seen) ks ps
    return x.term :: tail
  | _,_,_ => .error .arity

-- Recompute every law from the selected terms. Proof terms are checked
-- against the client's public view. No cached success is an input.
def assemble (ps : Assembly) (c : Client) (binding : List Key)
    (proofs : List T) (n := 160) : Check Linked := do
  let r ← build ps n
  let u ← prepare r c n
  if binding.length != u.ports.length || proofs.length != u.laws.length then throw .arity
  let terms ← selectTerms r n [] binding u.ports
  let close := plug r.full terms
  let goals := u.laws.map close
  verifyAll r u.names n 0 goals proofs
  let out ← kernel (judge r.full n [] (close u.body))
  kernel (equal r.full n out.ty (close u.result))
  return ⟨binding,goals,out.ir⟩

def execute (ps : Assembly) (c : Client) (binding : List Key) (proofs : List T)
    (n := 160) : Check Val := do
  let product ← assemble ps c binding proofs n
  kernel (run n [] product.code)

end Yuta.K93

namespace Yuta.K93
open K92

-- Verify a client against the declared public interface only. This does
-- not attest the origin or assert that any provider has been installed.
def standalone (c : Client) (n := 160) : Check Unit := do
  let mut env := []
  let mut types : Catalog := []
  let mut names : Map := []
  for p in c.imports do
    if p.expected.access == .localOnly then throw .privateRef
    if surface p.expected != p.expected then throw (.changed p.key)
    let d ← moveDecl names p.expected.decl
    let item := {p.expected with decl := d}
    match locate p.key types with
    | some (j,prev) =>
      if prev != item then throw (.changed p.key)
      names := names ++ [some j]
    | none =>
      env ← kernel (extendEnv env n d)
      names := names ++ [some types.length]
      types := types ++ [(p.key,item)]
  let _ ← prepare {types := types} c n
  pure ()
end Yuta.K93

namespace Yuta.K93
open K92

structure Selection where
  binding : List Key
  proofs : List T

-- Keep the client, its assumptions and the original registry fixed.
-- Recheck both bindings; an old Linked record is never accepted as evidence.
def exchange (before extra : Assembly) (c : Client) (old proposed : Selection)
    (n := 160) : Check (Linked × Linked) := do
  let a ← assemble before c old.binding old.proofs n
  let b ← assemble (before ++ extra) c proposed.binding proposed.proofs n
  return (a,b)

end Yuta.K93
