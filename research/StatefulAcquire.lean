import research.Worlds
import research.OpenHandoff

/-! A sequential program layer over the existing versioned store. A successful
    write returns its new revision. Forgetting the receipt keeps the write. -/
namespace Research.StatefulAcquire
open Worlds
variable {w : World} {α β : Type}

inductive Program (α : Type) where
  | done (a : α)
  | request (r : Request) (k : Nat → Program α)
  | discard (r : Request) (next : Program α)

inductive Event where
  | attempt (r : Request)
  | enter (revision : Nat)
  | reject

structure Report (w : World) (α : Type) where
  state : State w
  trace : List Event
  answer : Option α

def failed (s : State w) (r : Request) : Report w α :=
  ⟨s,[.attempt r,.reject],none⟩

def prepend (r : Request) (t : State w) (out : Report w α) : Report w α :=
  { out with trace := .attempt r :: .enter t.rev :: out.trace }

-- Direct evaluation records each attempt, including a failing last request.
def direct : Program α → State w → Report w α
  | .done a, s => ⟨s,[],some a⟩
  | .request r k, s =>
    match commit s r with
    | none => failed s r
    | some t => prepend r t (direct (k t.rev) t)
  | .discard r p, s =>
    match commit s r with
    | none => failed s r
    | some t => prepend r t (direct p t)

-- CPS threads the history in reverse and branches before invoking the body.
abbrev Exit (w : World) (α β : Type) := State w → List Event → Option α → β

def issue (r : Request) (s : State w) (rev : List Event)
    (bad : State w → List Event → β) (ok : State w → List Event → β) : β :=
  if Enabled s r then
    let t := applyStore s r
    ok t (.enter t.rev :: .attempt r :: rev)
  else bad s (.reject :: .attempt r :: rev)

def cps (exit : Exit w α β) : Program α → State w → List Event → β
  | .done a, s, rev => exit s rev (some a)
  | .request r k, s, rev =>
    issue r s rev (fun u h => exit u h none) (fun t h => cps exit (k t.rev) t h)
  | .discard r p, s, rev =>
    issue r s rev (fun u h => exit u h none) (fun t h => cps exit p t h)

theorem sim (exit : Exit w α β) (p : Program α) (s : State w) (rev : List Event) :
    cps exit p s rev =
      exit (direct p s).state ((direct p s).trace.reverse ++ rev) (direct p s).answer := by
  induction p generalizing s rev with
  | done => simp [cps,direct]
  | request r k ih =>
    by_cases h : Enabled s r <;>
      simp [direct,cps,issue,commit,h,failed,prepend,ih,List.append_assoc]
  | discard r p ih =>
    by_cases h : Enabled s r <;>
      simp [direct,cps,issue,commit,h,failed,prepend,ih,List.append_assoc]

def viaCPS (p : Program α) (s : State w) : Report w α :=
  cps (fun t h a => ⟨t,h.reverse,a⟩) p s []

theorem same (p : Program α) (s : State w) : viaCPS p s = direct p s := by
  simp [viaCPS,sim]

theorem reject (s : State w) (r : Request) (k : Nat → Program α)
    (bad : ¬ Enabled s r) :
    viaCPS (.request r k) s = failed s r ∧ direct (.request r k) s = failed s r := by
  simp [same,direct,commit,bad]

-- Prove the erasure optimization even when the answer is used at source
-- level, given a uniform equality of the projected continuations.
theorem eraseReceipt (r : Request) (k : Nat → Program α) (q : Program α)
    (indep : ∀ i, k i = q) (s : State w) :
    direct (.request r k) s = viaCPS (.discard r q) s := by
  rw [same,direct,direct]
  cases commit s r <;> simp [indep]

theorem cannotDelete (s : State w) (r : Request) (a : α) :
    direct (.discard r (.done a)) s ≠ direct (.done a) s := by
  intro h
  have eq := congrArg Report.trace h
  rw [direct,direct] at eq
  cases e : commit s r <;> simp [e,failed,prepend] at eq

-- A failed second request does not undo the first.
theorem staleSecond (s : State w) (r : Request) (k : Nat → Program α)
    (ok : Enabled s r) :
    viaCPS (.discard r (.request r k)) s =
      prepend r (applyStore s r) (failed (applyStore s r) r) := by
  have bad : r.expected ≠ (applyStore s r).rev := by
    rw [ok.2.1]; simp [applyStore]
  rw [same,direct,accepted.mpr ⟨ok,rfl⟩]
  simp only [direct,stale bad]

-- Every successful prefix is a legal history even if the last attempt failed.
def committed : List Event → List Request
  | .attempt r :: .enter _ :: xs => r :: committed xs
  | _ => []

theorem legal (p : Program α) (s : State w) :
    Runs s (committed (direct p s).trace) (direct p s).state := by
  induction p generalizing s with
  | done => exact .done
  | request r k ih =>
    rw [direct]
    cases e : commit s r with
    | none => exact .done
    | some t => exact .more e (ih t.rev t)
  | discard r p ih =>
    rw [direct]
    cases e : commit s r with
    | none => exact .done
    | some t => exact .more e (ih t)

-- Stores preserve the registry and leave every untouched cell intact,
-- including on a failed suffix. This does not return an API-level handle.
theorem untouched (p : Program α) (s : State w) (i : Nat)
    (other : ∀ r ∈ committed (direct p s).trace, i ≠ r.addr) :
    (direct p s).state.held = s.held ∧ (direct p s).state.heap i = s.heap i := by
  suffices ∀ {t : State w} {rs : List Request}, Runs s rs t →
      (∀ r ∈ rs, i ≠ r.addr) → t.held = s.held ∧ t.heap i = s.heap i from
    this (legal p s) other
  intro t rs h
  clear other
  induction h with
  | done => exact fun _ => ⟨rfl,rfl⟩
  | @more s t u rs r ok _ ih =>
    intro fresh
    have ne := fresh r (List.mem_cons_self ..)
    obtain ⟨a,b⟩ := ih (fun q h => fresh q (List.mem_cons_of_mem _ h))
    obtain ⟨_,rfl⟩ := accepted.mp ok
    exact ⟨a,by rw [b]; simp [applyStore,Ownership.write,Ownership.put,ne]⟩

-- Keep the residual resource outside either continuation until the branch
-- is known. Compare with putting it inside a success-only closure.
inductive Branch (ρ : Type) where
  | failed (resource : ρ)
  | entered (revision : Nat) (resource : ρ)

def route (s : State w) (r : Request) (x : ρ) : Branch ρ :=
  issue r s [] (fun _ _ => .failed x) (fun t _ => .entered t.rev x)

theorem routeOnce (s : State w) (r : Request) (x : ρ) :
    route s r x = match commit s r with
      | none => .failed x
      | some t => .entered t.rev x := by
  by_cases h : Enabled s r <;> simp [route,issue,commit,h]

open Yuta.K2 Yuta.K2.Conv Yuta.K2.Conv.Acquisition
-- Bridge a dependent erased K2 body to the stateful program. Each receipt
-- is represented by an externally supplied, checked zero-demand image.
theorem erasedBody {n : Nat} {Γ : Ctx n} {b : Yuta.Mixed.Mode} {A : Term n}
    {t T : Term (n+1)} {p : Plan (n+1)} {d : Yuta.Mixed.Demand (n+1)}
    (h : Summary (.bind Γ b A) t T d p) (ghost : live b = false)
    {c : Code (width Γ)} (body : emit (drop (layout Γ)) p = some c)
    (x X : Nat → Term n) (r : Nat → Plan n)
    (ty : ∀ i, Typed Γ (x i) (X i)) (j : ∀ i, Join (X i) A)
    (f : ∀ i, Flow Γ (x i) (fun _ => 0) (r i))
    (req : Request) (s : State w) :
    direct (.request req (fun i => .done (emit (layout Γ) (p.sub (Fin.cases (r i) Plan.var))))) s =
      viaCPS (.discard req (.done (some c))) s := by
  apply eraseReceipt
  intro i
  obtain ⟨_,q,_,g,e⟩ := ghostHandoff h (ty i) (j i) (f i) ghost body
  obtain ⟨_,_,g'⟩ := openHandoff h (ty i) (j i) (f i)
  have eq := (g'.flow.unique g.flow).2
  rw [eq,e]

end Research.StatefulAcquire
