import research.M1.Simulation

/- UK-H16. One definition for exchange, migration and compilation.
   A system is PolicyRefinement.Policy: s, a ↦ the possible (response, next
   state). No step means no response, for example exhausted fuel. A refusal
   that a client may rely on is a response of its own. -/
namespace M1.Refinement
open PolicyRefinement
variable {S T U A B C O P Q : Type}

/-! ## The relation -/

-- Every step of the left is answered on the right. Inputs and responses are
-- compared by relations, so the two sides need not share either type.
def Sim (p : Policy S A O) (q : Policy T B P) (In : A → B → Prop) (Out : O → P → Prop)
    (R : S → T → Prop) : Prop :=
  ∀ s t, R s t → ∀ a b, In a b → ∀ o s', p s a o s' → ∃ u t', q t b u t' ∧ Out o u ∧ R s' t'

def seq (R : S → T → Prop) (Q : T → U → Prop) (s : S) (u : U) := ∃ t, R s t ∧ Q t u

theorem Sim.compose {p : Policy S A O} {q : Policy T B P} {r : Policy U C Q}
    {In : A → B → Prop} {In' : B → C → Prop} {Out : O → P → Prop} {Out' : P → Q → Prop}
    {R : S → T → Prop} {R' : T → U → Prop}
    (x : Sim p q In Out R) (y : Sim q r In' Out' R') :
    Sim p r (seq In In') (seq Out Out') (seq R R') := by
  rintro s u ⟨t,h,k⟩ a c ⟨b,i,j⟩ o s' step
  obtain ⟨v,t',step',e,h'⟩ := x s t h a b i o s' step
  obtain ⟨w,u',step'',e',k'⟩ := y t u k b c j v t' step'
  exact ⟨w,u',step'',⟨v,e,e'⟩,t',h',k'⟩

def Hist (p : Policy S A O) : S → List (A × O) → Prop
  | _, [] => True
  | s, (a,o)::h => ∃ t, p s a o t ∧ Hist p t h

inductive Along (R : A → B → Prop) : List A → List B → Prop
  | nil : Along R [] []
  | cons {a b as bs} : R a b → Along R as bs → Along R (a::as) (b::bs)

-- Responses along a history, for any inputs the relation admits.
theorem Sim.histories {p : Policy S A O} {q : Policy T B P} {In : A → B → Prop}
    {Out : O → P → Prop} {R : S → T → Prop} (sim : Sim p q In Out R)
    {s t} (r : R s t) {h : List (A × O)} (run : Hist p s h)
    {bs : List B} (ins : Along (fun e b => In e.1 b) h bs) :
    ∃ k, Hist q t k ∧ k.map Prod.fst = bs ∧ Along (fun e d => Out e.2 d.2) h k := by
  induction h generalizing s t bs with
  | nil => cases ins; exact ⟨[],trivial,rfl,.nil⟩
  | cons e h ih =>
    obtain ⟨a,o⟩ := e
    cases ins with
    | cons i rest =>
      obtain ⟨s',step,run⟩ := run
      obtain ⟨u,t',step',e,r'⟩ := sim s t r a _ i o s' step
      obtain ⟨k,run',m,l⟩ := ih r' run rest
      exact ⟨(_,u)::k,⟨t',step',run'⟩,by simp [m],.cons e l⟩

-- Versions with different operations: agreement survives a chain exactly on
-- the operations that every version in the chain has.
def on (I : A → Prop) (a b : A) := a = b ∧ I a

theorem interfaces {p : Policy S A O} {q : Policy T A O} {r : Policy U A O}
    {I J : A → Prop} {R : S → T → Prop} {R' : T → U → Prop}
    (x : Sim p q (on I) Eq R) (y : Sim q r (on J) Eq R') :
    Sim p r (on fun a => I a ∧ J a) Eq (seq R R') := by
  rintro s u k a _ ⟨rfl,i,j⟩ o s' step
  obtain ⟨w,u',step',⟨_,rfl,rfl⟩,k'⟩ := x.compose y s u k a a ⟨a,⟨rfl,i⟩,rfl,j⟩ o s' step
  exact ⟨o,u',step',rfl,k'⟩

/-! ## One use of the state: histories -/

def Incl (p : Policy S A O) (s : S) (q : Policy T A O) (t : T) :=
  ∀ h, Hist p s h → Hist q t h

theorem Incl.trans {p : Policy S A O} {q : Policy T A O} {r : Policy U A O} {s t u}
    (x : Incl p s q t) (y : Incl q t r u) : Incl p s r u := fun h k => y h (x h k)

theorem Sim.included {p : Policy S A O} {q : Policy T A O} {R : S → T → Prop}
    (sim : Sim p q Eq Eq R) {s t} (r : R s t) : Incl p s q t := by
  intro h
  induction h generalizing s t with
  | nil => exact fun _ => trivial
  | cons e h ih =>
    rintro ⟨s',step,run⟩
    obtain ⟨_,t',step',rfl,r'⟩ := sim s t r e.1 _ rfl e.2 s' step
    exact ⟨t',step',ih r' run⟩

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

def Sees (p : Policy S A O) : Client A O → S → Log A O → Prop
  | .done, _, l => l = .done
  | .ask a k, s, l => ∃ o t m, p s a o t ∧ Sees p (k o) t m ∧ l = .step a o m
  | .copy c d, s, l => ∃ m n, Sees p c s m ∧ Sees p d s n ∧ l = .both m n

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
  | nil => simp [script,record,Sees,Hist]
  | cons e h ih =>
    constructor
    · rintro ⟨o,t,m,step,rest,eq⟩
      injection eq with _ eo em
      subst eo em
      exact ⟨t,step,(ih t).mp rest⟩
    · rintro ⟨t,step,rest⟩
      exact ⟨e.2,t,_,step,(ih t).mpr rest,rfl⟩

theorem linearLog {p : Policy S A O} {c : Client A O} (lin : c.linear) {s l}
    (see : Sees p c s l) : ∃ h, l = record h ∧ Hist p s h ∧
      ∀ {T : Type} (q : Policy T A O) t, Hist q t h → Sees q c t l := by
  induction c generalizing s l with
  | done => exact ⟨[],see,trivial,fun _ _ _ => see⟩
  | ask a k ih =>
    obtain ⟨o,s',m,step,rest,rfl⟩ := see
    obtain ⟨h,rfl,run,back⟩ := ih o (lin o) rest
    refine ⟨(a,o)::h,rfl,⟨s',step,run⟩,?_⟩
    rintro T q t ⟨t',step',run'⟩
    exact ⟨o,t',_,step',back q t' run',rfl⟩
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

theorem Sim.sees {p : Policy S A O} {q : Policy T A O} {R : S → T → Prop}
    (sim : Sim p q Eq Eq R) (c : Client A O) {s t l} (r : R s t) (see : Sees p c s l) :
    Sees q c t l := by
  induction c generalizing s t l with
  | done => exact see
  | ask a k ih =>
    obtain ⟨o,s',m,step,rest,rfl⟩ := see
    obtain ⟨_,t',step',rfl,r'⟩ := sim s t r a _ rfl o s' step
    exact ⟨o,t',m,step',ih o r' rest,rfl⟩
  | copy c d l r' =>
    obtain ⟨m,n,x,y,rfl⟩ := see
    exact ⟨m,n,l r x,r' r y,rfl⟩

-- For clients that may copy the state, forward simulation is exactly the
-- absence of a distinguishing client. Finite branching on the right only.
theorem copyingClients (p : Policy S A O) (q : Policy T A O)
    (fin : ∀ t a o, ∃ l : List T, ∀ t', q t a o t' → t' ∈ l) (s : S) (t : T) :
    (∃ R, Sim p q Eq Eq R ∧ R s t) ↔ ∀ c : Client A O, ∀ l, Sees p c s l → Sees q c t l := by
  constructor
  · rintro ⟨R,sim,r⟩ c l see
    exact sim.sees c r see
  · intro all
    refine ⟨fun s t => ∀ c : Client A O, ∀ l, Sees p c s l → Sees q c t l,?_,all⟩
    rintro s t all a _ rfl o s' step
    apply Classical.byContradiction
    intro none
    obtain ⟨ts,mem⟩ := fin t a o
    have each : ∀ t', q t a o t' → ∃ c l, Sees p c s' l ∧ ¬ Sees q c t' l := by
      intro t' step'
      apply Classical.byContradiction
      intro no
      refine none ⟨o,t',step',rfl,fun c l see => ?_⟩
      exact Classical.byContradiction fun bad => no ⟨c,l,see,bad⟩
    have one : ∃ c l, Sees p c s' l ∧ ∀ t' ∈ ts, q t a o t' → ¬ Sees q c t' l := by
      clear mem
      induction ts with
      | nil => exact ⟨.done,.done,rfl,by simp⟩
      | cons x ts ih =>
        obtain ⟨c,l,see,sep⟩ := ih
        by_cases h : q t a o x
        · obtain ⟨d,m,see',sep'⟩ := each x h
          refine ⟨.copy d c,.both m l,⟨m,l,see',see,rfl⟩,?_⟩
          rintro t' mem' step' ⟨m',l',u,v,eq⟩
          injection eq with em el
          subst em el
          rcases List.mem_cons.mp mem' with rfl | mem'
          · exact sep' u
          · exact sep t' mem' step' v
        · refine ⟨c,l,see,?_⟩
          intro t' mem' step'
          rcases List.mem_cons.mp mem' with rfl | mem'
          · exact (h step').elim
          · exact sep t' mem' step'
    obtain ⟨c,l,see,sep⟩ := one
    obtain ⟨_,t',m,step',see',eq⟩ := all (.ask a fun _ => c) (.step a o l) ⟨o,s',l,step,see,rfl⟩
    injection eq with _ eo em
    subst eo em
    exact sep t' (mem t' step') step' see'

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

/-! ## Exchange: two implementations below one specification -/

theorem Hist.snoc {p : Policy S A O} {s : S} {h : List (A × O)} {a : A} {o : O} :
    Hist p s (h ++ [(a,o)]) → Hist p s h := by
  induction h generalizing s with
  | nil => exact fun _ => trivial
  | cons e h ih => rintro ⟨t,step,run⟩; exact ⟨t,step,ih run⟩

-- After a history that really happens, some step is possible for every input.
def Answers (p : Policy S A O) (s : S) :=
  ∀ h, Hist p s h → ∀ a, ∃ o, Hist p s (h ++ [(a,o)])

-- Only responses have to be determined, and only along possible histories.
def Determined (p : Policy S A O) (s : S) :=
  ∀ h a o o', Hist p s (h ++ [(a,o)]) → Hist p s (h ++ [(a,o')]) → o = o'

theorem exchange {f : Policy S A O} {g : Policy T A O} {p : Policy U A O} {s t u}
    (left : Incl f s p u) (right : Incl g t p u) (det : Determined p u) (live : Answers g t) :
    Incl f s g t := by
  intro h
  suffices ∀ n (h : List (A × O)), h.length = n → Hist f s h → Hist g t h from this _ h rfl
  intro n
  induction n with
  | zero => intro h len _; cases List.length_eq_zero_iff.mp len; trivial
  | succ n ih =>
    intro h len run
    have ne : h ≠ [] := by rintro rfl; simp at len
    obtain ⟨k,⟨a,o⟩,rfl⟩ := (List.eq_nil_or_concat h).resolve_left ne
    simp only [List.concat_eq_append] at run len ⊢
    obtain ⟨o',run'⟩ := live k (ih k (by simpa using len) run.snoc) a
    cases det k a o o' (left _ run) (right _ run')
    exact run'

-- The condition of UKModel.Unification.exchange is stronger: it also fixes
-- the next state of the specification.
theorem determined {p : Policy S A O} (det : Functional p) (s : S) : Determined p s := by
  intro h
  induction h generalizing s with
  | nil =>
    rintro a o o' ⟨t,x,_⟩ ⟨t',y,_⟩
    exact (det _ _ _ _ _ _ x y).1
  | cons e h ih =>
    rintro a o o' ⟨t,x,run⟩ ⟨t',y,run'⟩
    cases (det _ _ _ _ _ _ x y).2
    exact ih t a o o' run run'

-- A total deterministic machine as a system. Inclusion is then the existing
-- equality of observations, so M1.Observation covers this case.
def graph (f : Machine S A O) : Policy S A O := fun s a o t => f s a = (o,t)

theorem histGraph (f : Machine S A O) (s : S) (h : List (A × O)) :
    Hist (graph f) s h ↔ observe f s (h.map Prod.fst) = h.map Prod.snd := by
  induction h generalizing s with
  | nil => simp [Hist,observe]
  | cons e h ih =>
    simp only [Hist,graph,List.map_cons,observe,List.cons.injEq]
    constructor
    · rintro ⟨t,step,run⟩
      rw [step]; exact ⟨rfl,(ih t).mp run⟩
    · rintro ⟨out,run⟩
      exact ⟨(f s e.1).2,by rw [← out],(ih _).mpr run⟩

theorem runsAll (f : Machine S A O) (s : S) (xs : List A) :
    ∃ h, h.map Prod.fst = xs ∧ Hist (graph f) s h := by
  induction xs generalizing s with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons a xs ih =>
    obtain ⟨h,rfl,run⟩ := ih (f s a).2
    exact ⟨(a,(f s a).1)::h,rfl,_,rfl,run⟩

theorem machines (f : Machine S A O) (g : Machine T A O) (s : S) (t : T) :
    Incl (graph f) s (graph g) t ↔ Observation.Same f g s t := by
  constructor
  · intro inc xs
    obtain ⟨h,rfl,run⟩ := runsAll f s xs
    exact ((histGraph f s h).mp run).trans ((histGraph g t h).mp (inc h run)).symm
  · intro same h run
    exact (histGraph g t h).mpr ((same _).symm.trans ((histGraph f s h).mp run))

theorem sharedSpecOnly : ∃ (p f g : Policy Unit Unit Bool),
    Incl f () p () ∧ Incl g () p () ∧ Answers f () ∧ Answers g () ∧ ¬ Incl f () g () := by
  have always (b : Bool) : ∀ h, Hist (fun (_ : Unit) (_ : Unit) o (_ : Unit) => o = b) () h →
      Hist (fun _ _ o _ => o = b) () (h ++ [((),b)]) := by
    intro h
    induction h with
    | nil => exact fun _ => ⟨(),rfl,trivial⟩
    | cons e h ih => rintro ⟨t,step,run⟩; exact ⟨t,step,ih run⟩
  have any (b : Bool) : Incl (fun (_ : Unit) (_ : Unit) o (_ : Unit) => o = b) ()
      (fun (_ : Unit) (_ : Unit) (_ : Bool) (_ : Unit) => True) () := by
    refine Sim.included (R := fun _ _ => True) ?_ trivial
    rintro _ _ _ _ _ rfl o _ _
    exact ⟨o,(),trivial,rfl,trivial⟩
  refine ⟨fun _ _ _ _ => True,fun _ _ o _ => o = false,fun _ _ o _ => o = true,
    any false,any true,fun h r _ => ⟨_,always false h r⟩,fun h r _ => ⟨_,always true h r⟩,?_⟩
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
  fun _ s' _ _ l t t' u run m run' n rest =>
    run.append (x s' t m _ (run'.append (y t' u n l rest)))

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

theorem midQuiet {s : Bool} {h : List (Unit × Bool)} (run : Hist mid s h) :
    ∀ e ∈ h, e.2 = false := by
  induction h generalizing s with
  | nil => simp
  | cons e h ih =>
    obtain ⟨_,⟨a,rfl⟩,run⟩ := run
    simpa [a] using ih run

theorem newFalse {h : List (Unit × Bool)} (run : Hist new false h) : Hist mid false h := by
  induction h with
  | nil => trivial
  | cons e h ih => obtain ⟨_,⟨a,rfl⟩,run⟩ := run; exact ⟨false,⟨a,rfl⟩,ih run⟩

theorem midAppend {s : Bool} {h k} (run : Run mid s h s) (rest : Hist mid s k) :
    Hist mid s (h ++ k) := run.append rest

-- Each hand-over is invisible from its own initial state, but not the two in
-- a row: a fresh `mid` never enters the state in which `new` misbehaves.
theorem notTwice : Unseen old false Eq mid ∧ Unseen mid false Eq new ∧
    ∃ h s' t' l, Run old false h s' ∧ Run mid s' [] t' ∧ Hist new t' l ∧
      ¬ Hist old false (h ++ ([] ++ l)) := by
  refine ⟨?_,?_,[((),false)],true,true,[((),true)],⟨_,⟨rfl,rfl⟩,rfl⟩,rfl,
    ⟨true,⟨rfl,rfl⟩,trivial⟩,?_⟩
  · rintro h s' _ k run rfl rest
    exact run.append (quiet.mpr (midQuiet rest))
  · rintro h s' _ k run rfl rest
    cases midStays run
    exact run.append (newFalse rest)
  · intro bad
    have := quiet.mp bad ((),true) (by simp)
    cases this
end Fresh

-- With choice, an invisible hand-over need not be safe at the current state:
-- the old component could have chosen differently without anyone noticing.
namespace Hindsight
def old : Policy Bool Unit Bool := fun s _ o t => match s with
  | false => o = false
  | true => o = true ∧ t = false
def new : Policy Unit Unit Bool := fun _ _ o _ => o = false

theorem zeros {h : List (Unit × Bool)} (run : Hist new () h) : Hist old false h := by
  induction h with
  | nil => trivial
  | cons e h ih => obtain ⟨_,a,run⟩ := run; exact ⟨false,a,ih run⟩

theorem reroute {s t : Bool} {h} (run : Run old s h t) : h = [] ∧ s = t ∨ Run old s h false := by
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
    Unseen old false (fun _ _ => True) new ∧ ¬ Safe old (fun _ _ => True) new := by
  constructor
  · rintro h s' _ k run _ rest
    rcases reroute run with ⟨rfl,rfl⟩ | run
    · exact zeros rest
    · exact run.append (zeros rest)
  · intro safe
    obtain ⟨_,⟨a,_⟩,_⟩ := safe true () trivial [((),false)] ⟨(),rfl,trivial⟩
    cases a
end Hindsight

-- `path s d`: storage may contain d while the state s is being moved.
-- Recovery from the contents alone is possible, up to the equivalence E,
-- exactly when no contents are shared by two inequivalent states.
theorem recoverable {D : Type} [Nonempty S] (path : S → D → Prop) (E : S → S → Prop)
    (eq : Equivalence E) :
    (∃ read : D → S, ∀ s d, path s d → E (read d) s) ↔
    ∀ s s' d, path s d → path s' d → E s s' := by
  constructor
  · rintro ⟨read,ok⟩ s s' d x y
    exact eq.trans (eq.symm (ok s d x)) (ok s' d y)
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
  have into : ∀ h s, Hist f s h →
      Hist (fun s a u s' => ∃ o, f s a o s' ∧ e o = u) s (h.map fun x => (x.1,e x.2)) := by
    intro h
    induction h with
    | nil => exact fun _ _ => trivial
    | cons x h ih => rintro s ⟨s',step,run⟩; exact ⟨s',⟨x.2,step,rfl⟩,ih s' run⟩
  have back : ∀ h t,
      Hist (fun t a u t' => ∃ o, g t a o t' ∧ e o = u) t (h.map fun x => (x.1,e x.2)) →
      Hist g t h := by
    intro h
    induction h with
    | nil => exact fun _ _ => trivial
    | cons x h ih =>
      rintro t ⟨t',⟨o,step,eq⟩,run⟩
      cases inj _ _ eq
      exact ⟨t',step,ih t' run⟩
  exact fun h run => back h t (inc _ (into h s run))

-- UK4, one call per operation. A response is a result at some budget, so no
-- threshold appears in the statement.
section UK4
open UK4 UK4.Agreement
variable {p : UK35.Bridge.Project}

def source (a : Program p) : Policy Unit UK2.Expr UK25.View := fun _ x v _ =>
  ∃ n u, UK2.norm n (UK2.expanded p.env (a.source x)) = .ok u ∧ UK25.payload p.env n u = .ok v
def target (a : Program p) : Policy Unit UK2.Expr UK25.View := fun _ x v _ =>
  ∃ n, a.execute x n = .ok v
def admitted (a : Program p) := on fun x : UK2.Expr => ∃ i, Admitted a x i

theorem compiler (a : Program p) :
    Sim (source a) (target a) (admitted a) Eq Eq ∧
    Sim (target a) (source a) (admitted a) Eq Eq ∧
    ∀ x i, Admitted a x i → ∃ v, source a () x v () ∧ target a () x v () := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ rfl x _ ⟨rfl,i,h⟩ v _ ⟨n,u,k,j⟩
    obtain ⟨w,N,all⟩ := converse a h k
    obtain ⟨run,same⟩ := all (max n N) (Nat.le_max_right _ _)
    have e := UK3.Execution.payloadMore j (Nat.le_max_left n N)
    cases Except.ok.inj (e.symm.trans same)
    exact ⟨v,(),⟨_,run⟩,rfl,rfl⟩
  · rintro _ _ rfl x _ ⟨rfl,i,h⟩ v _ ⟨n,run⟩
    obtain ⟨u,w,N,all⟩ := settles a h
    obtain ⟨norm,exec,view⟩ := all N (Nat.le_refl _)
    obtain ⟨b,same⟩ := agreement a run norm
    have more := UK3.Execution.payloadMore view (Nat.le_max_left N b)
    cases Except.ok.inj (more.symm.trans (same _ (Nat.le_max_right N b)))
    exact ⟨v,(),⟨N,u,norm,view⟩,rfl,rfl⟩
  · intro x i h
    obtain ⟨u,w,N,all⟩ := settles a h
    obtain ⟨norm,exec,view⟩ := all N (Nat.le_refl _)
    exact ⟨w,⟨N,u,norm,view⟩,N,exec⟩
end UK4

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

#print axioms Sim.compose
#print axioms Sim.histories
#print axioms interfaces
#print axioms tracksIff
#print axioms linearClients
#print axioms copyingClients
#print axioms copyingMatters
#print axioms exchange
#print axioms determined
#print axioms machines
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
end M1.Refinement
