import research.LinearLink
import research.Worlds

/-! K4.6f. Direct heap vs pending writes. The client can branch on a
response, including a failed request, and issue further operations. -/
namespace Research.StateSwap
open Ownership Worlds Linked

inductive Command where
  | read (r : Request)
  | store (r : Request)

inductive Reply where
  | denied
  | seen (value : Option Nat)
  | stored (revision : Nat)
  deriving DecidableEq

inductive Client where
  | done
  | ask (cmd : Command) (next : Reply → Client)

abbrev Log := List (Command × Reply)
abbrev Machine (S : Type) := S → Command → Reply × S

def run {S : Type} (step : Machine S) : Client → S → Log × S
  | .done,s => ([],s)
  | .ask cmd k,s =>
    let (a,t) := step s cmd
    let (xs,u) := run step (k a) t
    ((cmd,a)::xs,u)

variable {w : World}
def direct : Machine (State w)
  | s,.read r => if Enabled s r then (.seen (s.heap r.addr).value,s) else (.denied,s)
  | s,.store r =>
    match commit s r with
    | none => (.denied,s)
    | some t => (.stored t.rev,t)

structure Journal (w : World) where
  rev : Nat
  base : Heap
  pending : List (Addr × Nat)
  held : Rights

def load (s : State w) : Journal w := ⟨s.rev,s.heap,[],s.held⟩

def view (j : Journal w) : State w :=
  ⟨j.rev,j.pending.foldr (fun e h => write h e.1 e.2) j.base,j.held⟩

def lookup (p : Addr) (base : Heap) : List (Addr × Nat) → Option Nat
  | [] => (base p).value
  | (q,v)::xs => if p = q then some v else lookup p base xs

theorem latest (p : Addr) (base : Heap) (xs : List (Addr × Nat)) :
    lookup p base xs = ((xs.foldr (fun e h => write h e.1 e.2) base) p).value := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨q,v⟩ := e
    by_cases h : p = q <;> simp [lookup,write,put,h,ih]

-- Operational path reads the newest matching change, never rebuilds the heap.
def journal (j : Journal w) (cmd : Command) : Reply × Journal w :=
  let r := match cmd with | .read a | .store a => a
  if r.target = w ∧ r.expected = j.rev ∧ j.held r.addr = some r.gen then
    match cmd with
    | .read _ => (.seen (lookup r.addr j.base j.pending),j)
    | .store _ => (.stored (j.rev+1),
        { j with rev := j.rev+1, pending := (r.addr,r.value)::j.pending })
  else (.denied,j)

theorem one (j : Journal w) (cmd : Command) :
    Prod.map id view (journal j cmd) = direct (view j) cmd := by
  cases cmd with
  | read r =>
    by_cases h : Enabled (view j) r <;>
      simp [journal,direct,show (r.target = w ∧ r.expected = j.rev ∧ j.held r.addr = some r.gen) =
        Enabled (view j) r from rfl,h,Prod.map]
    rw [latest]; rfl
  | store r =>
    by_cases h : Enabled (view j) r <;>
      simp [journal,direct,commit,show (r.target = w ∧ r.expected = j.rev ∧ j.held r.addr = some r.gen) =
        Enabled (view j) r from rfl,h,Prod.map]
    exact ⟨rfl,rfl⟩

-- A local proof is enough for all finite adaptive clients.
theorem simulate {S T : Type} (f : S → T) (a : Machine S) (b : Machine T)
    (step : ∀ x c, Prod.map id f (a x c) = b (f x) c) (p : Client) (x : S) :
    Prod.map id f (run a p x) = run b p (f x) := by
  induction p generalizing x with
  | done => rfl
  | ask c k ih =>
    simp only [run,← step]
    cases a x c with
    | mk r y =>
      simp only [Prod.map,id_eq,← ih r y]

theorem exchange (p : Client) (j : Journal w) :
    Prod.map id view (run journal p j) = run direct p (view j) :=
  simulate view journal direct one p j

theorem migrate (p : Client) (s : State w) :
    Prod.map id view (run journal p (load s)) = run direct p s :=
  exchange p (load s)

def Keeps (s t : State w) (f : Rights) :=
  t.held = s.held ∧ Valid t.heap t.held f ∧ ∀ i g, f i = some g → t.heap i = s.heap i

theorem keepStep (s : State w) (c : Command) {f : Rights} (v : Valid s.heap s.held f) :
    Keeps s (direct s c).2 f := by
  have same : Keeps s s f := ⟨rfl,v,fun _ _ _ => rfl⟩
  cases c with
  | read r => simp only [direct]; split <;> exact same
  | store r =>
    by_cases ok : Enabled s r
    · simp only [direct,commit,ok]
      refine ⟨rfl,writeValid v ok.2.2 _,?_⟩
      intro i g held
      have ne : i ≠ r.addr := by
        intro eq
        subst i
        exact noDouble v ok.2.2 held
      simp [applyStore,write,put,ne]
    · simpa [direct,commit,ok] using same

theorem keepRun (p : Client) (s : State w) {f : Rights} (v : Valid s.heap s.held f) :
    Keeps s (run direct p s).2 f := by
  induction p generalizing s with
  | done => exact ⟨rfl,v,fun _ _ _ => rfl⟩
  | ask c k ih =>
    have a := keepStep s c v
    have b := ih (direct s c).1 (direct s c).2 a.2.1
    exact ⟨b.1.trans a.1,b.2.1,fun i g h => (b.2.2 i g h).trans (a.2.2 i g h)⟩

theorem journalKeeps (p : Client) (j : Journal w) {f : Rights}
    (v : Valid (view j).heap j.held f) :
    Keeps (view j) (view (run journal p j).2) f := by
  have e := congrArg Prod.snd (exchange p j)
  change view (run journal p j).2 = _ at e
  rw [e]
  exact keepRun p _ v

-- Reattach the same K4.6e slot correspondence after any sequence of
-- reads/writes. This interface does not allocate or revoke rights.
def packet {n : Nat} (s : State w) (slots : Fin n → Handle) : Packet n :=
  ⟨s.heap,s.held,slots⟩

theorem slotsPreserved {n : Nat} {g : Yuta.K2.Ctx n} {slots : Fin n → Handle}
    {f : Rights} (j : Journal w) (p : Client) (b : Backed g (packet (view j) slots) f) :
    Backed g (packet (view (run journal p j).2) slots) f := by
  obtain ⟨eq,v,_⟩ := journalKeeps p j b.valid
  refine ⟨b.ctx,v,b.linear,?_,b.distinct,?_⟩
  · intro i
    simp only [packet,eq]
    exact b.holds i
  · intro a k h
    simp only [packet,eq] at h
    exact b.complete a k h

end Research.StateSwap
