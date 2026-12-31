import JointPreservation
import JointRelease
import ReleaseMinimum

/-! Static slot selection for one issued derivation. A family may restrict
the admissible transitions to a particular evaluator or calling convention.
Only boxed occurrences constrain a slot. The runtime operation is gather. -/
namespace AutoRegion.Joint.Release
open Yuta.Admission Research.Ownership
open Yuta.Minimality (Least required)
variable {D : Fams} {S : Scope} {t : Yuta.Term.Expr}

structure Run (q : Issued D S t) where
  P : Scope
  ps : List Ptr
  h : Store
  m : Heap
  a : Rights
  f : Rights
  out : Store
  n : Heap
  b : Rights
  perm : IssuedMemory.Permits P S
  fit : Layout P ps q.cost.den h m a f
  back : Backed h m
  step : Transition h m a out n b

variable {q : Issued D S t} (family : Run q → Prop)

def Run.must (r : Run q) (i p : Nat) :=
  r.P.names[i]? = some (.pass .linear) ∧ active r.n p ≠ some (r.m p).gen

/-- Two possible observations per demanded linear slot. -/
def observes (i : Nat) (release : Bool) :=
  i ∈ indices S q.cost.den ∧ ∃ r, family r ∧
    ∃ p, r.ps[i]?.getD none = some p ∧ (release = true ↔ r.must i p)

/-- After placement, the list must give exactly the minimum tickets,
including their generations, on every allowed run. -/
def Exact (xs : List Nat) :=
  xs ⊆ indices S q.cost.den ∧ ∀ r, family r → ∀ p g,
    (p ∈ gather xs r.ps ∧ (r.m p).gen = g) ↔ required (safe r.h r.m r.out r.n) owns (p,g)

private theorem slot (r : Run q) {i p} (live : i ∈ indices S q.cost.den)
    (hit : r.ps[i]?.getD none = some p) :
    required (safe r.h r.m r.out r.n) owns (p,(r.m p).gen) ↔ r.must i p := by
  rw [safe_iff r.back r.fit.valid r.step,issued q r.perm r.fit r.back r.step]
  obtain ⟨l,d⟩ := index_iff.mp live
  constructor
  · rintro ⟨⟨j,_,grant,used,atJ⟩,_,lost⟩
    have e := r.fit.privateRoot j (ref p) grant used (by simp [slots,atJ])
      i (ref p) d (by simp [slots,hit]) rfl
    exact ⟨e.symm ▸ grant,lost⟩
  · exact fun ⟨grant,lost⟩ => ⟨⟨i,l,grant,d,hit⟩,rfl,lost⟩

theorem exact_iff (xs : List Nat) :
    Exact family xs ↔ xs ⊆ indices S q.cost.den ∧
      ∀ i b, observes family i b → (i ∈ xs ↔ b = true) := by
  constructor
  · rintro ⟨sub,correct⟩
    refine ⟨sub,?_⟩
    rintro i b ⟨live,r,allow,p,hit,test⟩
    rw [test,← slot r live hit,← correct r allow]
    constructor
    · exact fun mem => ⟨List.mem_filterMap.mpr ⟨i,mem,hit⟩,rfl⟩
    · rintro ⟨seen,_⟩
      obtain ⟨j,mem,atJ⟩ := List.mem_filterMap.mp seen
      have grant := ((slot r live hit).mp ((correct r allow p _).mp ⟨seen,rfl⟩)).1
      have e := r.fit.privateRoot i (ref p) grant (index_iff.mp live).2
        (by simp [slots,hit]) j (ref p) (index_iff.mp (sub mem)).2 (by simp [slots,atJ]) rfl
      exact e ▸ mem
  · rintro ⟨sub,agrees⟩
    refine ⟨sub,?_⟩
    intro r allow p g
    constructor
    · rintro ⟨seen,rfl⟩
      obtain ⟨i,mem,hit⟩ := List.mem_filterMap.mp seen
      apply (slot r (sub mem) hit).mpr
      exact Classical.byContradiction fun no =>
        Bool.false_ne_true ((agrees i false ⟨sub mem,r,allow,p,hit,by simp [no]⟩).mp mem)
    · intro need
      rw [safe_iff r.back r.fit.valid r.step,issued q r.perm r.fit r.back r.step] at need
      obtain ⟨⟨i,l,grant,d,hit⟩,rfl,lost⟩ := need
      have pos : observes family i true :=
        ⟨index_iff.mpr ⟨l,d⟩,r,allow,p,hit,iff_of_true rfl ⟨grant,lost⟩⟩
      exact ⟨List.mem_filterMap.mpr ⟨i,(agrees i true pos).mpr rfl,hit⟩,rfl⟩

def Uniform := ∀ i, observes family i true → ¬ observes family i false

theorem static_iff : (∃ xs, Exact family xs) ↔ Uniform family := by
  classical
  constructor
  · rintro ⟨xs,ok⟩ i yes no
    have e := ((exact_iff family xs).mp ok).2 i
    exact Bool.false_ne_true ((e false no).mp ((e true yes).mpr rfl))
  · intro uniform
    refine ⟨(indices S q.cost.den).filter (fun i => decide (observes family i true)),
      (exact_iff ..).mpr ⟨fun _ h => (List.mem_filter.mp h).1,?_⟩⟩
    intro i b h
    cases b with
    | true => simp [h,h.1]
    | false => simp [show ¬ observes family i true from fun y => uniform i y h]

/-- Compile-time decision given exact reachability of the two outcomes.
The mask is derived from logical demand. No store or address is inspected. -/
def select (q : Issued D S t) (may : Nat → Bool → Bool) : Option (List Nat) :=
  let xs := (indices S q.cost.den).filter (fun i => may i true)
  if xs.any (fun i => may i false) then none else some xs

theorem select_spec (may : Nat → Bool → Bool)
    (summary : ∀ i b, may i b = true ↔ observes family i b) :
    match select q may with
    | none => ¬ ∃ xs, Exact family xs
    | some xs => Least (Exact family) (fun ys i => i ∈ ys) xs := by
  unfold select
  dsimp only
  by_cases conflict : ((indices S q.cost.den).filter (fun i => may i true)).any (fun i => may i false) = true
  · rw [ite_eq_left conflict]
    obtain ⟨i,mem,no⟩ := List.any_eq_true.mp conflict
    exact fun h => (static_iff family).mp h i ((summary ..).mp (List.mem_filter.mp mem).2)
      ((summary ..).mp no)
  · rw [ite_eq_right conflict]
    refine ⟨(exact_iff ..).mpr ⟨fun _ h => (List.mem_filter.mp h).1,?_⟩,?_⟩
    · intro i b obs
      cases b with
      | true => simp [obs.1,(summary i true).mpr obs]
      | false =>
        exact ⟨fun h => (conflict (List.any_eq_true.mpr ⟨i,h,(summary ..).mpr obs⟩)).elim,
          fun h => (Bool.false_ne_true h).elim⟩
    · intro ys exactY i mem
      exact (((exact_iff ..).mp exactY).2 i true
        ((summary ..).mp (List.mem_filter.mp mem).2)).mpr rfl

/-- A purely syntactic certificate, even for an unbounded family of calls. -/
theorem noCandidates (empty : indices S q.cost.den = []) :
    Least (Exact family) (fun ys i => i ∈ ys) [] := by
  refine ⟨(exact_iff ..).mpr ⟨List.nil_subset _,?_⟩,fun _ _ _ mem => nomatch mem⟩
  exact fun _ _ obs => (List.not_mem_nil (empty ▸ obs.1)).elim

/-- Physical ticket constants need the entire address-generation map to
be invariant. A slot plan can still exist if placements differ. -/
theorem constant_iff :
    (∃ a, ∀ r, family r → Least (safe r.h r.m r.out r.n) owns a) ↔
    ∀ r, family r → ∀ s, family s → minimum r.m r.n = minimum s.m s.n := by
  apply Yuta.Minimality.common_iff owns family (fun r => safe r.h r.m r.out r.n)
    (fun r => minimum r.m r.n) (fun r _ => safeLeast r.back r.fit.valid r.step)
  intro a b eq
  funext p
  exact Option.ext fun g => iff_of_eq (congrFun eq (p,g))

/-- Direct reuse specialisation. The lowering must prove its effect law
for all inputs. The compiled plan then depends only on q.consume. -/
theorem direct (effect : ∀ r, family r →
    match q.consume.bind (fun i => r.ps[i]?.getD none) with
    | none => r.n = r.m
    | some p => r.n = renewed r.m p ∧ (r.m p).value ≠ none) :
    Exact family q.consume.toList := by
  constructor
  · intro i mem
    have hit : q.consume = some i := by simpa using mem
    obtain ⟨rest,split,_⟩ := (q.consumption hit).2.2
    apply index_iff.mpr
    rw [split]
    exact ⟨(Scope.consume_iff.mp hit).2,Surface.Machine.used.left
      (by simp [Surface.Machine.used,Yuta.Metatheory.delta])⟩
  intro r ok p g
  rw [safe_iff r.back r.fit.valid r.step,required_iff r.step.trace r.fit.valid r.back r.step.backed]
  have atP : p ∈ gather q.consume.toList r.ps ↔
      q.consume.bind (fun i => r.ps[i]?.getD none) = some p := by
    cases q.consume <;> simp [gather,List.mem_filterMap]
  rw [atP]
  have law := effect r ok
  cases e : q.consume.bind (fun i => r.ps[i]?.getD none) with
  | none =>
    rw [e] at law
    change r.n = r.m at law
    simp [law]
  | some i =>
    rw [e] at law
    obtain ⟨eq,live⟩ := law
    rw [eq]
    by_cases same : p = i
    · subst p
      cases h : (r.m i).value with
      | none => exact (live h).elim
      | some v =>
        simp [active,renewed,write,free,Research.Ownership.put,h]
        intro eq; rw [← eq]; exact Nat.succ_ne_self _
    · simp [active,renewed,write,free,Research.Ownership.put,same,Ne.symm same]

#print axioms static_iff
#print axioms select_spec
#print axioms noCandidates
#print axioms constant_iff
#print axioms direct
end AutoRegion.Joint.Release

namespace AutoRegion.Joint.Release
open Yuta.Term Yuta.Metatheory Surface.Machine Research.Ownership
open Yuta.Admission
open Yuta.Minimality (Least)
variable {D : Fams} {S P : Scope} {t : Expr} {h out : Store}
  {m n : Heap} {a b f : Rights}

/-- The ordinary evaluator returns every initial ticket, including when
it returns a new cell. Temporary allocation requires no initial grant. -/
theorem noRelease (back : Backed h m) (ok : Valid m a f)
    (tr : Transition h m a out n b) (old : ∀ i, i < h.size → b i = a i) :
    Least (safe h m out n) owns noneHeld := by
  have empty : minimum m n = noneHeld := by
    funext i
    cases e : minimum m n i with
    | none => rfl
    | some g =>
      have need := ((least tr.trace ok).iff_required (i,g)).mp e
      have tk := need a ⟨f,b,ok,tr.trace⟩
      have lost := ((required_iff tr.trace ok back tr.backed i g).mp need).2
      obtain ⟨_,_,live⟩ := current ok tk
      rw [back] at live
      split at live
      · rename_i bound
        have now : b i = some g := (old i bound).trans tk
        exact (lost ((traceValid tr.trace ok).1.exclusive now).2).elim
      · contradiction
  exact empty ▸ safeLeast back ok tr

/-- Static selector for the existing runIssued lowering. -/
def operand (q : Issued D S t) :=
  destination q.consume (q.output.code (S.names.map (·.live)))

/-- Agreement only concerns the chosen operand, never the entire scope. -/
theorem grant_iff (q : Issued D S t) (perm : IssuedMemory.Permits P S) :
    destination (P.consume t) (q.output.code (S.names.map (·.live))) = operand q ↔
      ∀ i, operand q = some i → P.names[i]? = some (.pass .linear) := by
  constructor
  · exact fun eq _ hit => (Scope.consume_iff.mp (selected (eq.trans hit)).1).2
  · intro grant
    cases e : operand q with
    | some i =>
      have pick := (selected e).1
      have same : P.consume t = q.consume :=
        (Scope.consume_iff.mpr ⟨(Scope.consume_iff.mp pick).1,grant i e⟩).trans pick.symm
      rw [same]
      exact e
    | none =>
      cases hit : destination (P.consume t) (q.output.code (S.names.map (·.live))) with
      | none => rfl
      | some i =>
        have pick := (selected hit).1
        have same : P.consume t = q.consume := pick.trans (perm.pick pick).symm
        rw [same] at hit
        exact hit.symm.trans e

/-- A fixed lowering choice and a represented pair at that operand suffice.
No output heap, effect summary or generation test is assumed. -/
theorem issuedPlan (q : Issued D S t) {ps : List Ptr} {g : List Value} {k : Nat} {x : Value}
    (perm : IssuedMemory.Permits P S)
    (env : RepOn h g ps q.cost.den) (fit : Layout P ps q.cost.den h m a f)
    (back : Backed h m)
    (granted : destination (P.consume t) (q.output.code (S.names.map (·.live))) = operand q)
    (pairs : ∀ i, operand q = some i → ∃ z l r v w, ps[i]?.getD none = some z ∧
      Rep h (.pair l r v w) (some z))
    (ev : evalAt (k+3) (project .absent (plan S.names.length q.cost.den) g)
        (q.output.code (S.names.map (·.live))) = .ok x) :
    ∃ p out n b, runIssued P q (S.names.map (·.live)) ps (k+3) h = .ok (p,out) ∧
      Transition h m a out n b ∧ Least (safe h m out n) owns
        ((operand q).bind (fun i => ps[i]?.getD none) |>.elim noneHeld
          (fun z => ticket z (m z).gen)) := by
  unfold runIssued execute
  rw [granted]
  cases e : operand q with
  | none =>
    have closed : Closed h := layoutClosed fit
    have r := realize (env.project _) closed back fit.valid ev
    obtain ⟨p,s,n,u,hit,_,step,_,_,old⟩ := r.transition closed
    exact ⟨p,s,n,u,hit,step,noRelease back fit.valid step old⟩
  | some i =>
    obtain ⟨z,l,r,v,w,hit,pair⟩ := pairs i e
    have pick := (selected (granted.trans e)).1
    obtain ⟨_,_,rest,part,_⟩ := q.consumption (perm.pick pick)
    obtain ⟨s,done,_,_,_,step,_⟩ := swapAt_safe q.ty pick part
      (fun _ lin => linearLast q.budget (perm _ lin)) env fit back hit pair
    have eq : minimum m (renewed m z) = ticket z (m z).gen := by
      have lt : z < h.size := pair.bound
      funext j
      by_cases same : j = z
      · subst j
        have diff : m z ≠ renewed m z z := by
          intro same
          have bad := congrArg Cell.gen same
          simp [renewed,write,Research.Ownership.free,put] at bad
        simp [minimum,diff,active,back z,lt,ticket,put]
      · simp [minimum,renewed,write,Research.Ownership.free,put,same,ticket,noneHeld]
    refine ⟨_,_,_,_,done,step,?_⟩
    simp only [Option.bind_some,hit,Option.elim]
    exact eq ▸ safeLeast back fit.valid step

private theorem splitForm {i : Nat} (q : Issued D S t) (e : operand q = some i) :
    ∃ mot body, t = .split (.var i) mot body := by
  obtain ⟨pick,eq⟩ := selected e
  have sub := (Scope.consume_iff.mp pick).1
  have code := q.output.emits (S.names.map (·.live))
  rw [eq] at code
  cases t <;> simp only [subject] at sub <;> try contradiction
  all_goals
    split at sub <;> try contradiction
    cases sub
    first | exact ⟨_,_,rfl⟩ | cases code

/-- A typed input supplies the pair, evaluation and all shape facts.
When P = S the grant agreement is definitional. -/
theorem typedPlan (q : Issued D S t) {ps : List Ptr} {g : List Value} {ρ : Yuta.Metatheory.Sub}
    (ready : Yuta.Typing.Ready D.sig)
    (fr : Frame D true (S.names.map (·.live)) g S ρ (Asked S t q.cost.den))
    (perm : IssuedMemory.Permits P S)
    (env : RepOn h g ps q.cost.den) (fit : Layout P ps q.cost.den h m a f)
    (back : Backed h m)
    (granted : ∀ i, operand q = some i → P.names[i]? = some (.pass .linear)) :
    ∃ bound, ∀ k ≥ bound, ∃ p out n b,
      runIssued P q (S.names.map (·.live)) ps k h = .ok (p,out) ∧
      Transition h m a out n b ∧ Least (safe h m out n) owns
        ((operand q).bind (fun i => ps[i]?.getD none) |>.elim noneHeld
          (fun z => ticket z (m z).gen)) := by
  obtain ⟨_,v,_,_,_,_,_,n,ev⟩ := typedEvaluation ready q.typed q.admit fr (q.output.emits _)
  refine ⟨n+3,?_⟩
  rintro (_|_|_|k) ge <;> try omega
  apply issuedPlan q perm env fit back ((grant_iff q perm).mpr granted) _ (ev (k+3) (by omega)).2.1
  intro i e
  obtain ⟨mot,body,rfl⟩ := splitForm q e
  have lin := (Scope.consume_iff.mp (selected e).1).2
  obtain ⟨_,paid,l,r,x,y,hit⟩ := splitValue ready q.admit fr (List.getElem?_eq_some_iff.mp lin).choose
  have rep := env i paid
  rw [hit] at rep
  generalize slot : ps[i]?.getD none = ptr at rep
  cases rep with
  | pair load left right => exact ⟨_,l,r,x,y,rfl,.pair load left right⟩

#print axioms grant_iff
#print axioms typedPlan
end AutoRegion.Joint.Release
