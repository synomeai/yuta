import research.PolicyRefinement
import research.MachineAgreement
import research.EnvironmentNormalization
import research.ResourceReduction

/- UK-H16. One definition for exchange, migration and compilation.
   The relation, its composition and the exchange theorem are in
   PolicyRefinement. This file has what clients see, migration, compilation
   and operations that take functions. -/
namespace Yuta.Decision.Refinement
open PolicyRefinement
open Yuta.Relational (seq)
variable {S T U A B C O P Q : Type}

-- The states the right-hand side may be in, given what has been observed.
def post (q : Policy T A O) (K : T → Prop) (a : A) (o : O) (t' : T) := ∃ t, K t ∧ q t a o t'

def Tracks (p : Policy S A O) (q : Policy T A O) (R : S → (T → Prop) → Prop) :=
  ∀ s K, R s K → (∃ t, K t) ∧ ∀ a o s', p s a o s' → R s' (post q K a o)

-- Relating states to sets of states is sound and complete for inclusion.
theorem tracksIff (p : Policy S A O) (q : Policy T A O) (s : S) (t : T) :
    Incl p s q t ↔ ∃ R, Tracks p q R ∧ R s (· = t) := by
  constructor
  · intro inc
    refine ⟨fun s K => ∀ h, Hist p s h → ∃ t, K t ∧ Hist q t h,?_,fun h k => ⟨t,rfl,inc h k⟩⟩
    intro s K all
    refine ⟨(all [] trivial).imp fun _ h => h.1,?_⟩
    intro a o s' step h run
    obtain ⟨t,k,t',step',run'⟩ := all ((a,o)::h) ⟨s',step,run⟩
    exact ⟨t',⟨t,k,step'⟩,run'⟩
  · rintro ⟨R,tr,r⟩ h run
    suffices ∀ h s K, R s K → Hist p s h → ∃ t, K t ∧ Hist q t h by
      obtain ⟨_,rfl,k⟩ := this h s _ r run
      exact k
    intro h
    induction h with
    | nil => intro s K r _; exact (tr s K r).1.imp fun _ k => ⟨k,trivial⟩
    | cons e h ih =>
      rintro s K r ⟨s',step,run⟩
      obtain ⟨t',⟨t,k,step'⟩,run'⟩ := ih s' _ ((tr s K r).2 _ _ _ step) run
      exact ⟨t,k,t',step',run'⟩

/-! ## What a client can see -/

-- An adaptive client. `copy` uses the same state twice.
inductive Client (A O : Type) where
  | done
  | ask (a : A) (next : O → Client A O)
  | copy (c d : Client A O)

inductive Log (A O : Type) where
  | done
  | step (a : A) (o : O) (rest : Log A O)
  | both (l m : Log A O)

def Client.linear : Client A O → Prop
  | .done => True
  | .ask _ k => ∀ o, (k o).linear
  | .copy _ _ => False

inductive Sees (p : Policy S A O) : Client A O → S → Log A O → Prop where
  | done {s} : Sees p .done s .done
  | ask {a} {k : O → Client A O} {s o t m} : p s a o t → Sees p (k o) t m →
      Sees p (.ask a k) s (.step a o m)
  | copy {c d s m n} : Sees p c s m → Sees p d s n →
      Sees p (.copy c d) s (.both m n)

def record : List (A × O) → Log A O
  | [] => .done
  | (a,o)::h => .step a o (record h)

def script : List (A × O) → Client A O
  | [] => .done
  | (a,_)::h => .ask a fun _ => script h

theorem scriptLinear (h : List (A × O)) : (script h).linear := by
  induction h with
  | nil => trivial
  | cons e h ih => exact fun _ => ih

theorem scripted {p : Policy S A O} (h : List (A × O)) (s : S) :
    Sees p (script h) s (record h) ↔ Hist p s h := by
  induction h generalizing s with
  | nil => exact ⟨fun _ => trivial, fun _ => .done⟩
  | cons e h ih =>
    constructor
    · intro see
      cases see with
      | ask step rest => exact ⟨_,step,(ih _).mp rest⟩
    · rintro ⟨t,step,rest⟩
      exact .ask step ((ih t).mpr rest)

theorem linearLog {p : Policy S A O} {c : Client A O} (lin : c.linear) {s l}
    (see : Sees p c s l) : ∃ h, l = record h ∧ Hist p s h ∧
      ∀ {T : Type} (q : Policy T A O) t, Hist q t h → Sees q c t l := by
  induction see with
  | done => exact ⟨[],rfl,trivial,fun _ _ _ => .done⟩
  | @ask a k s o t m step _ ih =>
    obtain ⟨h,rfl,run,back⟩ := ih (lin o)
    refine ⟨(a,o)::h,rfl,⟨t,step,run⟩,?_⟩
    rintro T q x ⟨y,next,rest⟩
    exact .ask next (back q y rest)
  | copy => exact lin.elim

-- For clients that use the state once, inclusion of histories is exactly
-- the absence of a distinguishing client.
theorem linearClients (p : Policy S A O) (q : Policy T A O) (s : S) (t : T) :
    Incl p s q t ↔ ∀ c : Client A O, c.linear → ∀ l, Sees p c s l → Sees q c t l := by
  constructor
  · intro inc c lin l see
    obtain ⟨h,_,run,back⟩ := linearLog lin see
    exact back q t (inc h run)
  · intro all h run
    exact (scripted h t).mp (all _ (scriptLinear h) _ ((scripted h s).mpr run))

theorem simSees {p : Policy S A O} {q : Policy T A O} {R : S → T → Prop}
    (sim : Sim p q Eq Eq R) (c : Client A O) {s t l} (r : R s t) (see : Sees p c s l) :
    Sees q c t l := by
  induction see generalizing t with
  | done => exact .done
  | ask step _ ih =>
    obtain ⟨_,_,next,rfl,r'⟩ := sim _ _ r _ _ rfl _ _ step
    exact .ask next (ih r')
  | copy _ _ left right => exact .copy (left r) (right r)

-- For clients that may copy the state, forward simulation is exactly the
-- absence of a distinguishing client. Finite branching on the right only.
theorem copyingClients (p : Policy S A O) (q : Policy T A O)
    (fin : ∀ t a o, ∃ l : List T, ∀ t', q t a o t' → t' ∈ l) (s : S) (t : T) :
    (∃ R, Sim p q Eq Eq R ∧ R s t) ↔ ∀ c : Client A O, ∀ l, Sees p c s l → Sees q c t l := by
  constructor
  · rintro ⟨R,sim,r⟩ c l see
    exact simSees sim c r see
  · intro all
    refine ⟨fun s t => ∀ c : Client A O, ∀ l, Sees p c s l → Sees q c t l,?_,all⟩
    rintro s t all a _ rfl o s' step
    apply Classical.byContradiction
    intro none
    obtain ⟨ts,mem⟩ := fin t a o
    -- The finite cover may include non-successors. A finished client
    -- suffices for those entries, so all witnesses combine in the same way.
    have each (x : T) : ∃ c l, Sees p c s' l ∧ (q t a o x → ¬ Sees q c x l) := by
      by_cases h : q t a o x
      · apply Classical.byContradiction
        intro no
        refine none ⟨o,x,h,rfl,fun c l see => ?_⟩
        exact Classical.byContradiction fun bad => no ⟨c,l,see,fun _ => bad⟩
      · exact ⟨.done,.done,.done,fun step => (h step).elim⟩
    have one : ∃ c l, Sees p c s' l ∧ ∀ t' ∈ ts, q t a o t' → ¬ Sees q c t' l := by
      clear mem
      induction ts with
      | nil => exact ⟨.done,.done,.done,fun _ mem => nomatch mem⟩
      | cons x ts ih =>
        obtain ⟨c,l,see,sep⟩ := ih
        obtain ⟨d,m,see',sep'⟩ := each x
        refine ⟨.copy d c,.both m l,.copy see' see,?_⟩
        intro y mem next both
        cases both with
        | copy u v =>
          cases mem with
          | head => exact sep' next u
          | tail _ rest => exact sep y rest next v
    obtain ⟨c,l,see,sep⟩ := one
    have answer := all (.ask a fun _ => c) (.step a o l) (.ask step see)
    cases answer with
    | ask next rest => exact sep _ (mem _ next) next rest

-- Found by the search. The right-hand side chooses one step earlier.
def late : Policy Bool Unit Bool := fun s _ o t => match s with
  | false => o = false ∧ t = true
  | true => t = false
def early : Policy Bool Unit Bool := fun s _ o t => match s with
  | false => o = false
  | true => o = true ∧ t = false

theorem copyingMatters :
    Incl late false early false ∧ ¬ ∃ R, Sim late early Eq Eq R ∧ R false false := by
  constructor
  · rw [tracksIff]
    refine ⟨fun s K => K false ∧ (s = true → K true),?_,rfl,by simp⟩
    rintro s K ⟨f,t⟩
    refine ⟨⟨_,f⟩,?_⟩
    rintro _ o s' step
    cases s with
    | false =>
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨⟨false,f,rfl⟩,fun _ => ⟨false,f,rfl⟩⟩
    | true =>
      cases (step : s' = false)
      refine ⟨?_,by simp⟩
      cases o
      · exact ⟨false,f,rfl⟩
      · exact ⟨true,t rfl,rfl,rfl⟩
  · rintro ⟨R,sim,r⟩
    obtain ⟨_,t,_,rfl,r'⟩ := sim _ _ r () () rfl false true ⟨rfl,rfl⟩
    cases t with
    | false =>
      obtain ⟨_,_,h,rfl,_⟩ := sim _ _ r' () () rfl true false rfl
      cases (h : true = false)
    | true =>
      obtain ⟨_,_,h,rfl,_⟩ := sim _ _ r' () () rfl false false rfl
      cases h.1

/-! ## Exchange -/

-- `exchange` itself is in PolicyRefinement. Its condition on the
-- specification cannot be dropped.
-- UK-H3 promises only the result of a whole sequence of operations. That is
-- the case of one operation per sequence and no visible state, so the client
-- needs no relation between private states.
theorem wholeRuns {f g m : A → O} (hf : ∀ a, f a = m a) (hg : ∀ a, g a = m a) :
    Same (fun (_ : Unit) a => (f a,())) (fun (_ : Unit) a => (g a,())) () () := by
  have one (k : A → O) (h : ∀ a, k a = m a) :
      Incl (graph fun (_ : Unit) a => (k a,())) () (graph fun (_ : Unit) a => (m a,())) () := by
    refine Sim.included (R := fun _ _ => True) ?_ trivial
    rintro _ _ _ a _ rfl o _ step
    exact ⟨o,(),(by simpa only [graph,h] using step),rfl,trivial⟩
  refine (machines _ _ _ _).mp (exchange (one f hf) (one g hg) ?_ (graphAnswers _ _))
  refine determined ?_ ()
  intro _ _ _ _ _ _ x y
  exact Prod.mk.inj ((show _ = _ from x).symm.trans y)

theorem sharedSpecOnly : ∃ (p f g : Policy Unit Unit Bool),
    Incl f () p () ∧ Incl g () p () ∧ Answers f () ∧ Answers g () ∧ ¬ Incl f () g () := by
  let reply (b : Bool) : Machine Unit Unit Bool := fun _ _ => (b, ())
  have any (b : Bool) : Incl (graph (reply b)) ()
      (fun (_ : Unit) (_ : Unit) (_ : Bool) (_ : Unit) => True) () := by
    refine Sim.included (R := fun _ _ => True) ?_ trivial
    rintro _ _ _ _ _ rfl o _ _
    exact ⟨o,(),trivial,rfl,trivial⟩
  refine ⟨_,_,_,any false,any true,graphAnswers _ _,graphAnswers _ _,?_⟩
  intro inc
  obtain ⟨_,e,_⟩ := inc [((),false)] ⟨(),rfl,trivial⟩
  cases e

/-! ## Migration -/

def Run (p : Policy S A O) : S → List (A × O) → S → Prop
  | s, [], t => s = t
  | s, (a,o)::h, u => ∃ t, p s a o t ∧ Run p t h u

theorem Run.append {p : Policy S A O} {s t h k} (run : Run p s h t) (rest : Hist p t k) :
    Hist p s (h ++ k) := by
  induction h generalizing s with
  | nil => cases run; exact rest
  | cons e h ih => obtain ⟨x,step,run⟩ := run; exact ⟨x,step,ih run⟩

-- Seen from outside: a hand-over at any moment adds no history.
def Unseen (p : Policy S A O) (s : S) (M : S → T → Prop) (q : Policy T A O) :=
  ∀ h s' t k, Run p s h s' → M s' t → Hist q t k → Hist p s (h ++ k)

-- Checked state by state.
def Safe (p : Policy S A O) (M : S → T → Prop) (q : Policy T A O) :=
  ∀ s t, M s t → Incl q t p s

theorem Safe.unseen {p : Policy S A O} {M : S → T → Prop} {q : Policy T A O}
    (safe : Safe p M q) (s : S) : Unseen p s M q :=
  fun _ s' t k run m rest => run.append (safe s' t m k rest)

-- The second migration must accept every state the first one produces and
-- every state reached from there, whether or not a fresh start reaches it.
theorem Safe.twice {p : Policy S A O} {q : Policy T A O} {r : Policy U A O}
    {M : S → T → Prop} {N : T → U → Prop} (x : Safe p M q) (y : Safe q N r) :
    ∀ s s' h k l t t' u, Run p s h s' → M s' t → Run q t k t' → N t' u → Hist r u l →
      Hist p s (h ++ (k ++ l)) :=
  fun s s' h k l t t' u run m run' n rest =>
    x.unseen s h s' t _ run m (y.unseen t k t' u l run' n rest)

namespace Fresh
def old : Policy Bool Unit Bool := fun s _ o t => o = false ∧ t = !s
def mid : Policy Bool Unit Bool := fun s _ o t => o = false ∧ t = s
def new : Policy Bool Unit Bool := fun s _ o t => o = s ∧ t = s

theorem midStays {s t : Bool} {h} (run : Run mid s h t) : t = s := by
  induction h generalizing s with
  | nil => exact run.symm
  | cons e h ih => obtain ⟨_,⟨_,rfl⟩,run⟩ := run; exact ih run

theorem quiet {s : Bool} {h : List (Unit × Bool)} :
    Hist old s h ↔ ∀ e ∈ h, e.2 = false := by
  induction h generalizing s with
  | nil => simp [Hist]
  | cons e h ih =>
    simp only [Hist,old,List.mem_cons,forall_eq_or_imp]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,b⟩; exact ⟨a,ih.mp b⟩
    · rintro ⟨a,b⟩; exact ⟨_,⟨a,rfl⟩,ih.mpr b⟩

-- Both policies answer false regardless of how their states evolve.
theorem midSafe {M : Bool → Bool → Prop} : Safe old M mid := by
  intro s t _
  refine Sim.included (R := fun _ _ => True) ?_ trivial
  rintro _ x _ _ _ rfl o _ ⟨out,_⟩
  exact ⟨o,!x,⟨out,rfl⟩,rfl,trivial⟩

theorem newFalse : Incl new false mid false := by
  refine Sim.included (R := fun x y => x = false ∧ y = false) ?_ ⟨rfl,rfl⟩
  rintro _ _ ⟨rfl,rfl⟩ _ _ rfl o _ ⟨out,rfl⟩
  exact ⟨o,false,⟨out,rfl⟩,rfl,rfl,rfl⟩

-- Each hand-over is invisible from its own initial state, but not the two in
-- a row: a fresh `mid` never enters the state in which `new` misbehaves.
theorem notTwice : Unseen old false Eq mid ∧ Unseen mid false Eq new ∧
    ∃ h s' t' l, Run old false h s' ∧ Run mid s' [] t' ∧ Hist new t' l ∧
      ¬ Hist old false (h ++ ([] ++ l)) := by
  refine ⟨?_,?_,[((),false)],true,true,[((),true)],⟨_,⟨rfl,rfl⟩,rfl⟩,rfl,
    ⟨true,⟨rfl,rfl⟩,trivial⟩,?_⟩
  · exact midSafe.unseen false
  · rintro h s' _ k run rfl rest
    cases midStays run
    exact run.append (newFalse k rest)
  · rintro ⟨_,_,_,⟨bad,_⟩,_⟩
    cases bad
end Fresh

-- With choice, an invisible hand-over need not be safe at the current state:
-- the old component could have chosen differently without anyone noticing.
-- Use the same early choice as in copyingMatters.
namespace Hindsight
def new : Policy Unit Unit Bool := fun _ _ o _ => o = false

theorem zeros : Incl new () early false := by
  refine Sim.included (R := fun _ y => y = false) ?_ rfl
  rintro _ _ rfl _ _ rfl o _ out
  exact ⟨o,false,out,rfl,rfl⟩

theorem reroute {s t : Bool} {h} (run : Run early s h t) : h = [] ∧ s = t ∨ Run early s h false := by
  induction h generalizing s with
  | nil => exact .inl ⟨rfl,run⟩
  | cons e h ih =>
    obtain ⟨x,step,run⟩ := run
    right
    rcases ih run with ⟨rfl,rfl⟩ | run
    · cases s with
      | false => exact ⟨false,step,rfl⟩
      | true => obtain ⟨a,rfl⟩ := step; exact ⟨false,⟨a,rfl⟩,rfl⟩
    · exact ⟨x,step,run⟩

theorem unseenNotSafe :
    Unseen early false (fun _ _ => True) new ∧ ¬ Safe early (fun _ _ => True) new := by
  constructor
  · rintro h s' _ k run _ rest
    rcases reroute run with ⟨rfl,rfl⟩ | run
    · exact zeros k rest
    · exact run.append (zeros k rest)
  · intro safe
    obtain ⟨_,⟨a,_⟩,_⟩ := safe true () trivial [((),false)] ⟨(),rfl,trivial⟩
    cases a
end Hindsight

-- `path s d`: storage may contain d while the state s is being moved.
-- States sharing a reading must be related. For necessity it suffices
-- that two states related to the same decoded value are related to each other.
theorem recoverable {D : Type} [Nonempty S] (path : S → D → Prop) (E : S → S → Prop)
    (shared : ∀ {r x y}, E r x → E r y → E x y) :
    (∃ read : D → S, ∀ s d, path s d → E (read d) s) ↔
    ∀ s s' d, path s d → path s' d → E s s' := by
  constructor
  · rintro ⟨read,ok⟩ s s' d x y
    exact shared (ok s d x) (ok s' d y)
  · intro sep
    classical
    refine ⟨fun d => if h : ∃ s, path s d then Classical.choose h
      else Classical.choice inferInstance,?_⟩
    intro s d x
    have h : ∃ s, path s d := ⟨s,x⟩
    simp only [h,dite_true]
    exact sep _ _ d (Classical.choose_spec h) x

/-! ## Compilation -/

-- Agreement of the two results when both exist does not compose.
def Agree (x y : Option O) := ∀ a b, x = some a → y = some b → a = b

theorem agreeNotTransitive :
    ∃ x y z : Option Bool, Agree x y ∧ Agree y z ∧ ¬ Agree x z :=
  ⟨some false,none,some true,by simp [Agree],by simp [Agree],by simp [Agree]⟩

-- Equality after the translation of responses gives back equality before it
-- when no two responses are merged.
theorem reflect {f : Policy S A O} {g : Policy T A O} {s t} (e : O → P)
    (inj : ∀ a b, e a = e b → a = b)
    (inc : Incl (fun s a u s' => ∃ o, f s a o s' ∧ e o = u) s
      (fun t a u t' => ∃ o, g t a o t' ∧ e o = u) t) : Incl f s g t := by
  have translated {X : Type} (p : Policy X A O) (x : X) (h : List (A × O)) :
      Hist (fun s a u t => ∃ o, p s a o t ∧ e o = u) x (h.map fun z => (z.1,e z.2)) ↔
        Hist p x h := by
    induction h generalizing x with
    | nil => exact Iff.rfl
    | cons z h ih =>
      constructor
      · rintro ⟨t,⟨o,step,eq⟩,run⟩
        exact ⟨t,inj _ _ eq ▸ step,(ih t).mp run⟩
      · rintro ⟨t,step,run⟩
        exact ⟨t,⟨z.2,step,rfl⟩,(ih t).mpr run⟩
  exact fun h run => (translated g t h).mp (inc _ ((translated f s h).mpr run))

-- Yuta.ProgramEvaluation, one call per operation. A response is a result at some budget, so no
-- threshold appears in the statement.
section Yuta.ProgramEvaluation
open Yuta.ProgramEvaluation Yuta.ProgramEvaluation.Agreement
variable {p : Yuta.ProjectChecking.Project}

def source (a : Program p) : Policy Unit Yuta.Term.Expr Yuta.Observation.View := fun _ x v _ =>
  ∃ n u, Yuta.Term.computeAt n (Yuta.Term.expanded p.env (a.source x)) = .ok u ∧ Yuta.Observation.payload p.env n u = .ok v
def target (a : Program p) : Policy Unit Yuta.Term.Expr Yuta.Observation.View := fun _ x v _ =>
  ∃ n, a.execute x n = .ok v
def admitted (a : Program p) := on fun x : Yuta.Term.Expr => ∃ i, Admitted a x i

-- Two successful observations agree even without a separate admission proof.
theorem sourceTargetAgree (a : Program p) {x v w}
    (src : source a () x v ()) (dst : target a () x w ()) : v = w := by
  obtain ⟨n,u,norm,view⟩ := src
  obtain ⟨_,run⟩ := dst
  obtain ⟨b,same⟩ := agreement a run norm
  have more := Yuta.Metatheory.Execution.payloadMore view (Nat.le_max_left n b)
  exact Except.ok.inj (more.symm.trans (same _ (Nat.le_max_right n b)))

theorem compiler (a : Program p) :
    Sim (source a) (target a) (admitted a) Eq Eq ∧
    Sim (target a) (source a) (admitted a) Eq Eq ∧
    ∀ x i, Admitted a x i → ∃ v N, ∀ n ≥ N,
      (Yuta.Term.computeAt n (Yuta.Term.expanded p.env (a.source x))).bind (Yuta.Observation.payload p.env n) = .ok v ∧
      a.execute x n = .ok v := by
  have models {x i v} (h : Admitted a x i) : source a () x v () ↔ target a () x v () := by
    obtain ⟨u,w,N,all⟩ := settles a h
    obtain ⟨norm,exec,view⟩ := all N (Nat.le_refl _)
    have src : source a () x w () := ⟨N,u,norm,view⟩
    have dst : target a () x w () := ⟨N,exec⟩
    exact ⟨fun r => (sourceTargetAgree a r dst).symm ▸ dst,
      fun r => sourceTargetAgree a src r ▸ src⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ _ rfl x _ ⟨rfl,i,h⟩ v _ run
    exact ⟨v,(),(models h).mp run,rfl,rfl⟩
  · rintro _ _ rfl x _ ⟨rfl,i,h⟩ v _ run
    exact ⟨v,(),(models h).mpr run,rfl,rfl⟩
  · intro x i h
    obtain ⟨u,w,N,all⟩ := settles a h
    refine ⟨w,N,fun n le => ?_⟩
    obtain ⟨norm,exec,view⟩ := all n le
    rw [norm]; exact ⟨view,exec⟩
end Yuta.ProgramEvaluation

/-! ## Operations that take functions -/

def Arrow (R : S → T → Prop) (Q : A → B → Prop) (f : S → A) (g : T → B) :=
  ∀ s t, R s t → Q (f s) (g t)

-- Always: a chain of related functions is related along the chain.
theorem arrowChain {R : S → T → Prop} {R' : T → U → Prop} {f : S → S} {g : T → T} {h : U → U}
    (x : Arrow R R f g) (y : Arrow R' R' g h) : Arrow (seq R R') (seq R R') f h := by
  rintro s u ⟨t,r,r'⟩
  exact ⟨g t,x s t r,y t u r'⟩

-- Not conversely, already for two migration functions in a row.
theorem arrowGap : ∃ (m : Bool × Bool → Bool) (n : Bool → Unit)
    (f : Bool × Bool → Bool × Bool) (h : Unit → Unit),
    Arrow (seq (fun s t => m s = t) (fun t u => n t = u))
      (seq (fun s t => m s = t) (fun t u => n t = u)) f h ∧
    ¬ ∃ g, Arrow (fun s t => m s = t) (fun s t => m s = t) f g ∧
      Arrow (fun t u => n t = u) (fun t u => n t = u) g h := by
  refine ⟨Prod.fst,fun _ => (),Prod.swap,id,fun _ _ _ => ⟨_,rfl,rfl⟩,?_⟩
  rintro ⟨g,x,_⟩
  have a := x (true,true) true rfl
  have b := x (true,false) true rfl
  simp only [Prod.swap] at a b
  exact Bool.noConfusion (a.trans b.symm)

-- A middle state that determines both ends makes the converse hold.
theorem arrowSpan {R : S → T → Prop} {R' : T → U → Prop} (l : T → S) (r : T → U)
    (hl : ∀ s t, R s t ↔ l t = s) (hr : ∀ t u, R' t u ↔ r t = u) {f : S → S} {h : U → U}
    (x : Arrow (seq R R') (seq R R') f h) : ∃ g, Arrow R R f g ∧ Arrow R' R' g h := by
  have mid (t : T) : seq R R' (f (l t)) (h (r t)) :=
    x _ _ ⟨t,(hl _ _).mpr rfl,(hr _ _).mpr rfl⟩
  refine ⟨fun t => Classical.choose (mid t),?_,?_⟩
  · intro s t k
    cases (hl s t).mp k
    exact (Classical.choose_spec (mid t)).1
  · intro t u k
    cases (hr t u).mp k
    exact (Classical.choose_spec (mid t)).2

#print axioms tracksIff
#print axioms linearClients
#print axioms copyingClients
#print axioms copyingMatters
#print axioms wholeRuns
#print axioms sharedSpecOnly
#print axioms Safe.twice
#print axioms Fresh.notTwice
#print axioms Hindsight.unseenNotSafe
#print axioms recoverable
#print axioms agreeNotTransitive
#print axioms reflect
#print axioms compiler
#print axioms arrowGap
#print axioms arrowSpan
end Yuta.Decision.Refinement
