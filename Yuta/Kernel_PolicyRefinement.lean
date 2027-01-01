import Yuta.Kernel_Relations
import Yuta.Kernel_Paired

/- B4.3b. A contract lists permitted (observation, next abstract state)
   pairs. Private states can remember strictly more than the contract. -/
namespace PolicyRefinement
variable {S C D A O : Type}

abbrev Policy (S A O : Type) := S → A → O → S → Prop
abbrev Machine (C A O : Type) := C → A → O × C

def Preserves (p : Policy S A O) (f : Machine C A O) (view : C → S) (c : C) : Prop :=
  ∀ a, p (view c) a (f c a).1 (view (f c a).2)

inductive Reach (f : Machine C A O) (start : C) : C → Prop
  | init : Reach f start start
  | step {c} : Reach f start c → (a : A) → Reach f start (f c a).2

-- A deterministic policy fixes observable traces only on the same abstract
-- state. A relational policy can admit different traces from that state.
def Functional (p : Policy S A O) : Prop :=
  ∀ s a o t o' t', p s a o t → p s a o' t' → o = o' ∧ t = t'

def observe (f : Machine C A O) : C → List A → List O
  | _, [] => []
  | c, a::as => (f c a).1 :: observe f (f c a).2 as

-- An abstract state need not be uniquely recoverable from a private one.
-- For this checker only, each observed reply determines the next public state.
def NextUnique (p : Policy S A O) : Prop :=
  ∀ s a o t t', p s a o t → p s a o t' → t = t'

end PolicyRefinement

/- UK-H16 and later. One relation for exchange, migration and compilation.
   A policy is read as a system: s, a ↦ the possible (response, next state).
   No step means no response, for example exhausted fuel. A refusal that a
   client may rely on is a response of its own. -/
namespace PolicyRefinement
variable {S T U A B C O P Q : Type}

/-! ## The relation -/

-- Every step of the left is answered on the right. Inputs and responses are
-- compared by relations, so the two sides need not share either type.
def Sim (p : Policy S A O) (q : Policy T B P) (In : A → B → Prop) (Out : O → P → Prop)
    (R : S → T → Prop) : Prop :=
  ∀ s t, R s t → ∀ a b, In a b → ∀ o s', p s a o s' → ∃ u t', q t b u t' ∧ Out o u ∧ R s' t'

open Yuta.Relational (seq)

theorem Sim.compose {p : Policy S A O} {q : Policy T B P} {r : Policy U C Q}
    {In : A → B → Prop} {In' : B → C → Prop} {Out : O → P → Prop} {Out' : P → Q → Prop}
    {R : S → T → Prop} {R' : T → U → Prop}
    (x : Sim p q In Out R) (y : Sim q r In' Out' R') :
    Sim p r (seq In In') (seq Out Out') (seq R R') := by
  rintro s u ⟨t,h,k⟩ a c ⟨b,i,j⟩ o s' step
  obtain ⟨v,t',step',e,h'⟩ := x s t h a b i o s' step
  obtain ⟨w,u',step'',e',k'⟩ := y t u k b c j v t' step'
  exact ⟨w,u',step'',⟨v,e,e'⟩,t',h',k'⟩

/-- A history may also constrain the final state. Plain observations
forget that state by taking the constantly true postcondition. -/
def Hist (p : Policy S A O) (s : S) (h : List (A × O)) (post : S → Prop := fun _ => True) : Prop :=
  h.foldr (fun e rest s => ∃ t, p s e.1 e.2 t ∧ rest t) post s

theorem Hist.append_iff {p : Policy S A O} {s h k} {goal : S → Prop} :
    Hist p s (h ++ k) goal ↔ ∃ t, Hist p s h (· = t) ∧ Hist p t k goal := by
  induction h generalizing s with
  | nil => exact ⟨fun h => ⟨s,rfl,h⟩,fun ⟨_,(e : s = _),h⟩ => e.symm ▸ h⟩
  | cons e h ih =>
    constructor
    · rintro ⟨x,step,rest⟩
      obtain ⟨t,run,last⟩ := (ih (s := x)).mp rest
      exact ⟨t,⟨x,step,run⟩,last⟩
    · rintro ⟨t,⟨x,step,run⟩,last⟩
      exact ⟨x,step,(ih (s := x)).mpr ⟨t,run,last⟩⟩

theorem Hist.endpoints {p : Policy S A O} {s h} {goal : S → Prop} :
    Hist p s h goal ↔ ∃ t, Hist p s h (· = t) ∧ goal t := by
  have nil : h ++ [] = h := by
    induction h with
    | nil => rfl
    | cons e _ ih => exact congrArg (List.cons e) ih
  have split := Hist.append_iff (p := p) (s := s) (h := h) (k := []) (goal := goal)
  rw [nil] at split
  exact split

theorem Sim.histories {p : Policy S A O} {q : Policy T B P} {In : A → B → Prop}
    {Out : O → P → Prop} {R : S → T → Prop} (sim : Sim p q In Out R)
    {s t} (r : R s t) {h : List (A × O)} {post : S → Prop} (run : Hist p s h post)
    {bs : List B} (ins : Yuta.Paired (fun e b => In e.1 b) h bs)
    {goal : T → Prop} (finish : ∀ {u v}, R u v → post u → goal v) :
    ∃ k, Hist q t k goal ∧ k.map Prod.fst = bs ∧ Yuta.Paired (fun e d => Out e.2 d.2) h k := by
  induction ins generalizing s t with
  | nil => exact ⟨[],finish r run,rfl,.nil⟩
  | @cons entry b _ _ i _ ih =>
    obtain ⟨s',step,run⟩ := run
    obtain ⟨u,t',step',e,r'⟩ := sim s t r entry.1 b i entry.2 s' step
    obtain ⟨k,run',m,l⟩ := ih r' run
    exact ⟨(b,u)::k,⟨t',step',run'⟩,congrArg (List.cons b) m,.cons e l⟩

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

theorem Sim.matching {p : Policy S A O} {q : Policy T A O} {R : S → T → Prop}
    (sim : Sim p q Eq Eq R) {s t} (r : R s t) {h} {post : S → Prop} (run : Hist p s h post)
    {goal : T → Prop} (finish : ∀ {u v}, R u v → post u → goal v) : Hist q t h goal := by
  obtain ⟨k,ok,inputs,outputs⟩ := sim.histories r run
    ((Yuta.Paired.refl (E := Eq) (fun _ => rfl) h).mapRight Prod.fst (fun e => congrArg Prod.fst e)) finish
  have same : h = k := by
    clear run ok
    induction outputs with
    | nil => rfl
    | cons e _ ih =>
      obtain ⟨a,b⟩ := List.cons.inj inputs
      rw [Prod.ext a.symm e, ih b]
  exact same.symm ▸ ok

theorem Sim.included {p : Policy S A O} {q : Policy T A O} {R : S → T → Prop}
    (sim : Sim p q Eq Eq R) {s t} (r : R s t) : Incl p s q t :=
  fun _ run => sim.matching r run fun _ _ => trivial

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

-- `Functional` also fixes the next state of the specification.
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

-- A history determines responses but need not determine the hidden state.
-- The missing condition is precisely uniqueness of the successor for a fixed response.
theorem functional_iff {p : Policy S A O} :
    Functional p ↔ NextUnique p ∧ ∀ s, Determined p s := by
  constructor
  · exact fun h => ⟨fun _ _ _ _ _ x y => (h _ _ _ _ _ _ x y).2,determined h⟩
  · rintro ⟨one,det⟩ s a o t u v l r
    have e := det s [] a o u ⟨t,l,trivial⟩ ⟨v,r,trivial⟩
    cases e
    exact ⟨rfl,one _ _ _ _ _ l r⟩

theorem answers_iff {p : Policy S A O} :
    (∀ s, Answers p s) ↔ ∀ s a, ∃ o t, p s a o t := by
  constructor
  · intro all s a
    obtain ⟨o,t,h,_⟩ := all s [] trivial a
    exact ⟨o,t,h⟩
  · intro total s h run a
    obtain ⟨t,init,_⟩ := Hist.endpoints.mp run
    obtain ⟨o,u,step⟩ := total t a
    exact ⟨o,Hist.append_iff.mpr ⟨t,init,u,step,trivial⟩⟩

-- A total deterministic machine as a system.
def graph (f : Machine S A O) : Policy S A O := fun s a o t => f s a = (o,t)

theorem histGraph (f : Machine S A O) (s : S) (h : List (A × O)) :
    Hist (graph f) s h ↔ observe f s (h.map Prod.fst) = h.map Prod.snd := by
  induction h generalizing s with
  | nil => simp [Hist,observe]
  | cons e h ih =>
    simp only [Hist,List.foldr_cons,graph,List.map_cons,observe,List.cons.injEq]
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

def Same (f : Machine S A O) (g : Machine T A O) (s : S) (t : T) :=
  ∀ xs, observe f s xs = observe g t xs

-- Between such machines inclusion is equality of all observations.
theorem machines (f : Machine S A O) (g : Machine T A O) (s : S) (t : T) :
    Incl (graph f) s (graph g) t ↔ Same f g s t := by
  constructor
  · intro inc xs
    obtain ⟨h,rfl,run⟩ := runsAll f s xs
    exact ((histGraph f s h).mp run).trans ((histGraph g t h).mp (inc h run)).symm
  · intro same h run
    exact (histGraph g t h).mpr ((same _).symm.trans ((histGraph f s h).mp run))

/-! ## Which relation to exhibit -/

-- If the response fixes the next state on the right, inclusion of histories
-- is itself a simulation, hence the largest one.
theorem complete {p : Policy S A O} {q : Policy T A O} (one : NextUnique q) :
    Sim p q Eq Eq (fun s t => Incl p s q t) := by
  rintro s t inc a _ rfl o s' step
  obtain ⟨t',step',_⟩ := inc [(a,o)] ⟨s',step,trivial⟩
  refine ⟨o,t',step',rfl,?_⟩
  intro h run
  obtain ⟨t'',other,rest⟩ := inc ((a,o)::h) ⟨s',step,run⟩
  cases one _ _ _ _ _ step' other
  exact rest

theorem simIff {p : Policy S A O} {q : Policy T A O} (one : NextUnique q) (s : S) (t : T) :
    Incl p s q t ↔ ∃ R, Sim p q Eq Eq R ∧ R s t :=
  ⟨fun inc => ⟨_,complete one,inc⟩,fun ⟨_,sim,r⟩ => sim.included r⟩

theorem graphFunctional (f : Machine S A O) : Functional (graph f) := by
  intro s a o t u v x y
  exact Prod.mk.inj ((show f s a = (o,t) from x).symm.trans y)

theorem machineSim (f : Machine S A O) (g : Machine T A O) (s : S) (t : T) :
    Same f g s t ↔ ∃ R, Sim (graph f) (graph g) Eq Eq R ∧ R s t :=
  (machines f g s t).symm.trans (simIff (functional_iff.mp (graphFunctional g)).1 s t)

theorem graphAnswers (f : Machine S A O) : ∀ s, Answers (graph f) s :=
  answers_iff.mpr fun _ _ => ⟨_,_,rfl⟩

-- A chosen abstraction, followed at every state the machine can reach, is a
-- simulation by a function. The relation names the abstraction; inclusion of
-- histories alone would forget it.
def Tracked (f : Machine S A O) (start : S) (v : S → T) (s : S) (t : T) :=
  Reach f start s ∧ v s = t

theorem viewSim (p : Policy T A O) (f : Machine S A O) (v : S → T) (start : S) :
    (∀ s, Reach f start s → Preserves p f v s) ↔
    Sim (graph f) p Eq Eq (Tracked f start v) := by
  constructor
  · rintro all s _ ⟨reach,rfl⟩ a _ rfl o s' (step : f s a = _)
    have k := all s reach a
    have r := Reach.step reach a
    rw [step] at k r
    exact ⟨o,v s',k,rfl,r,rfl⟩
  · intro sim s reach a
    obtain ⟨_,_,step,rfl,_,rfl⟩ := sim s _ ⟨reach,rfl⟩ a _ rfl _ _ rfl
    exact step

#print axioms Sim.compose
#print axioms Sim.histories
#print axioms interfaces
#print axioms exchange
#print axioms determined
#print axioms machines
#print axioms complete
#print axioms machineSim
#print axioms viewSim
end PolicyRefinement

-- Without NextUnique, a run-by-run witness can anticipate the next input:
-- histories are included, yet no simulation exists even for a machine.
namespace PolicyRefinement.Lookahead
def guess : Policy (Option Bool) Bool Unit := fun s a _ t =>
  match s with
  | none => ∃ b, t = some b
  | some b => a = b ∧ t = none
def echoUnit : Machine Unit Bool Unit := fun _ _ => ((), ())

theorem included : ∀ h, Hist guess none h
  | [] => trivial
  | [_] => ⟨some false,⟨false,rfl⟩,trivial⟩
  | _::(a,_)::rest => ⟨some a,⟨a,rfl⟩,none,⟨rfl,rfl⟩,included rest⟩

theorem noSimulation : Incl (graph echoUnit) () guess none ∧
    ¬ ∃ R, Sim (graph echoUnit) guess Eq Eq R ∧ R () none := by
  refine ⟨fun h _ => included h,?_⟩
  rintro ⟨R,sim,r⟩
  obtain ⟨_,_,⟨b,rfl⟩,_,k⟩ := sim _ _ r false _ rfl () () rfl
  obtain ⟨_,_,⟨e,_⟩,_⟩ := sim _ _ k (!b) _ rfl () () rfl
  cases b <;> contradiction

#print axioms noSimulation
end PolicyRefinement.Lookahead
