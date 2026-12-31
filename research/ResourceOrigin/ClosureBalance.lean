import research.ResourceOrigin.ResourceBalance
import Yuta.Kernel.Consumption

/-! # Capturing resources for repeated calls

A call pays the body's outer bill. Its argument is supplied anew.
The first part classifies *admission* for an unchanged lambda and Pi
with fixed annotations except for Calls. The second part treats a fixed
physical command list with a passive external frame. Neither identifies
the bill with the concrete memory trace of an arbitrary function.
-/
namespace Yuta.ClosureBalance
open YutaUsage Yuta.ResourceBalance Yuta.Term Yuta.Metatheory Yuta.Typing Yuta.Admission

/-- Minimum stock to fund n invocations, with no replenishment between
calls. The rank is a representative, not an exact dynamic event count. -/
def required (q x : Q) (n : Nat) : Nat :=
  (uses (account q).final (n * rank x)).need

theorem amount (q x : Q) (n : Nat) :
    required q x n =
      if q = .many then min 1 (n * rank x) else n * rank x := by
  unfold required
  generalize n * rank x = j
  induction j with
  | zero => cases q <;> rfl
  | succ j ih =>
    cases q with
    | none | once =>
      simp only [account,uses,Flow.seq] at ih ⊢
      simp at ih ⊢; omega
    | many =>
      simp [account,uses,Flow.seq] at ih ⊢; omega

/-- A closure can leave some stock to its surrounding program. In
particular, an untouched linear slot is not forced to be spent here. -/
def Funded (g : Ctx) (u : Uses) (n : Nat) : Prop :=
  ∀ i b, g[i]? = some b → ∀ c,
    required (b.mode.weight.get c) ((u i).get c) n ≤ (account (b.mode.weight.get c)).initial

theorem single {g : Ctx} {u : Uses} (h : Budget g u) : Funded g u 1 := by
  intro i b e c
  have a := (h i b e c).2
  rw [amount]
  generalize b.mode.weight.get c = q at a ⊢
  cases q <;> simp [account,rank] at a ⊢ <;> omega

theorem funded_iff {g : Ctx} {u : Uses} {n : Nat} (hn : 2 ≤ n) :
    Funded g u n ↔ Reusable g u := by
  have test (q x : Q) :
      required q x n ≤ (account q).initial ↔ (x ≠ 0 → q = .many) := by
    rw [amount]
    cases q <;> cases x <;> simp [account,rank,show (0:Q) = .none from rfl] <;> omega
  simp only [Funded,test,Reusable.iff_channels]

theorem unlimited {g : Ctx} {u : Uses} :
    Reusable g u ↔ ∀ n, Funded g u n := by
  constructor
  · intro h n i b e c
    have z := Reusable.iff_channels.mp h i b e c
    rw [amount]
    by_cases x : (u i).get c = 0
    · simp [x,show rank 0 = 0 from rfl]
    · simp [z x,account]; omega
  · exact fun h => (funded_iff (n := 2) (by decide)).mp (h 2)

theorem exactOnce {g : Ctx} {u : Uses} (h : Budget g u) (bad : ¬ Reusable g u) (n : Nat) :
    Funded g u n ↔ n ≤ 1 := by
  match n with
  | 0 => simp [Funded,amount]
  | 1 => exact iff_of_true (single h) (by decide)
  | n+2 => rw [funded_iff (by omega)]; simp [bad]

variable {D : Fams} {S : Scope} {b : Grant} {a e t : Expr} {u : Uses}

theorem admission :
    Admit D S true (.lam .many b a e) u ↔
      Admit D S true (.lam .once b a e) u ∧ Funded S.frame u 2 := by
  rw [funded_iff (by decide)]
  constructor
  · intro h
    cases h with
    | useLam ask ty body pay =>
      exact ⟨.useLam ask ty body (fun on => ⟨(pay on).1,fun eq => by cases eq⟩),(pay rfl).2 rfl⟩
  · rintro ⟨h,ok⟩
    cases h with
    | useLam ask ty body pay =>
      exact .useLam ask ty body (fun on => ⟨(pay on).1,fun _ => ok⟩)

private theorem changeCalls {k j : Calls}
    (h : Types D.sig S.ctx (S.at_ (.lam k b a e)) (S.at_ (.pi k b a t))) :
    Types D.sig S.ctx (S.at_ (.lam j b a e)) (S.at_ (.pi j b a t)) := by
  rw [atLam,atPi] at h ⊢
  obtain ⟨_,origin,eq⟩ := h.origin
  cases origin with
  | lam dom body =>
    exact .conv (.lam dom body) (eq.pi.2.2.2.map (Expr.pi j b (S.at_ a))
      (fun p => .pi (Par.same _) p))

/-- The same source annotated for one call can be admitted for many
exactly when its captures fund two calls. -/
theorem promote :
    TermOK D S (.lam .many b a e) (.pi .many b a t) u ↔
      TermOK D S (.lam .once b a e) (.pi .once b a t) u ∧ Funded S.frame u 2 := by
  constructor
  · rintro ⟨ty,h,ok⟩
    obtain ⟨one,two⟩ := admission.mp h
    exact ⟨⟨changeCalls ty,one,ok⟩,two⟩
  · rintro ⟨⟨ty,h,ok⟩,two⟩
    exact ⟨changeCalls ty,admission.mpr ⟨h,two⟩,ok⟩

theorem piCopy (d : Sig) (mask : Nat → Bool) (k : Calls) :
    Copyable d mask (.pi k b a t) ↔ k = .many := by
  constructor
  · rintro ⟨_,h,c⟩
    obtain ⟨_,_,rfl,_,_⟩ := h.pi
    cases k <;> simp_all [Admission.copies]
  · rintro rfl; exact ⟨_,.refl,by simp [Admission.copies]⟩

/-- Copyability requires a suitable function type, not just a
replenished environment. This theorem quantifies over reannotation. -/
theorem copyableChoice
    (one : TermOK D S (.lam .once b a e) (.pi .once b a t) u) :
    (∃ k, TermOK D S (.lam k b a e) (.pi k b a t) u ∧
      Copyable D.sig (marks S.ctx) (S.at_ (.pi k b a t))) ↔
    ∀ n, Funded S.frame u n := by
  simp only [atPi,piCopy]
  rw [← unlimited,← funded_iff (n := 2) (by decide)]
  constructor
  · rintro ⟨_,h,rfl⟩; exact (promote.mp h).2
  · exact fun h => ⟨.many,promote.mpr ⟨one,h⟩,rfl⟩

/-- A valid single-call lambda either admits promotion, or a second
call is already impossible in the static capture accounts. -/
theorem dichotomy
    (one : TermOK D S (.lam .once b a e) (.pi .once b a t) u) :
    (TermOK D S (.lam .many b a e) (.pi .many b a t) u ∧ ∀ n, Funded S.frame u n) ∨
    (¬TermOK D S (.lam .many b a e) (.pi .many b a t) u) ∧
      ∀ n, Funded S.frame u n ↔ n ≤ 1 := by
  by_cases h : Reusable S.frame u
  · have all := unlimited.mp h
    exact .inl ⟨promote.mpr ⟨one,all 2⟩,all⟩
  · exact .inr ⟨fun m => h ((funded_iff (by decide)).mp (promote.mp m).2),exactOnce one.2.2 h⟩

/-- For a mixed resource, the logical part can be replenished but
the runtime part cannot. -/
theorem mixed (x : YutaUsage.D) :
    Funded [⟨.mixed,.univ 0⟩] (fun _ => x) 2 ↔ x.get 1 = 0 := by
  rw [funded_iff (by decide),← mixedCapture]
  constructor
  · exact fun h => h 0 ⟨.mixed,.univ 0⟩ rfl
  · intro h i b e
    cases i with
    | zero => cases e; exact h
    | succ => simp at e

namespace Examples
def env : Fams := {sig := {}}
def outer (m : Grant) := Scope.bind {} ⟨m,.univ 1⟩
def returnsOuter (m : Grant) (k : Calls) :=
  TermOK env (outer m) (.lam k .index (.univ 1) (.var 1))
    (.pi k .index (.univ 1) (.univ 1)) (tail (delta 1))

theorem oneCall (m : Grant) (ok : Fits m 1) : returnsOuter m .once := by
  refine ⟨?_,?_,?_⟩
  · rw [atLam,atPi]
    simp only [Scope.at_,outer,Scope.bind,place,up]
    have j := Derivation.var (resolve := Selected) (conversion := true) (d := env.sig)
      (g := [⟨.index,.univ 1⟩,⟨m,.univ 1⟩]) (i := 1) (b := ⟨m,.univ 1⟩) rfl
    refine .lam (l := 2) .univ ?_
    simpa [lift,mapVars] using j
  · exact .useLam (fun h => by cases h) .useUniv (.useVar (by change 1 < 2; decide))
      (fun _ => ⟨by decide, fun e => by cases e⟩)
  · rintro (_|i) b e
    · cases e; exact ok
    · simp [outer,Scope.frame,Scope.bind] at e

theorem classification (m : Grant) (ok : Fits m 1) : returnsOuter m .many ↔ m = .reuse := by
  have h₁ := oneCall m ok
  unfold returnsOuter at *
  rw [promote,and_iff_right h₁,funded_iff (by decide), Reusable.iff_channels]
  constructor
  · intro h
    have z := h 0 ⟨m,.univ 0⟩ rfl 1 (by decide)
    rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  · rintro rfl (_|i) b e c _
    · cases e; match c with | 0 | 1 => rfl
    · simp [outer,Scope.frame,Scope.bind] at e

theorem checkedBoundary :
    returnsOuter .linear .once ∧ ¬returnsOuter .linear .many ∧
    returnsOuter .mixed .once ∧ ¬returnsOuter .mixed .many ∧
    returnsOuter .reuse .many := by
  exact ⟨oneCall _ (by decide), fun h => (by decide : Grant.linear ≠ .reuse)
    ((classification _ (by decide)).mp h), oneCall _ (by decide),
    fun h => (by decide : Grant.mixed ≠ .reuse) ((classification _ (by decide)).mp h),
    (classification _ (by decide)).mpr rfl⟩

/-- Without the unit bound, funding two calls need not fund three. -/
theorem twoTokens : (uses 0 2).need ≤ 2 ∧ ¬ (uses 0 3).need ≤ 2 := by decide
end Examples

end Yuta.ClosureBalance

namespace Research.Ownership.Observation.Capture
open Yuta.ResourceBalance
variable {s : State} {f : Rights} {cs : List Cmd}

/-- Transfer just the initial titles needed by the body. A location
allocated within the call need not be captured on entry. -/
def take (a : Rights) (cs : List Cmd) : Rights :=
  fun p => if (summary p .held cs).need = 0 then none else a p
def leave (a : Rights) (cs : List Cmd) : Rights :=
  fun p => if (summary p .held cs).need = 0 then a p else none
def inside (s : State) (cs : List Cmd) : State := ⟨s.h,take s.a cs⟩
def outside (s : State) (cs : List Cmd) : Rights := leave (active s.h) cs

theorem partition (a : Rights) (cs : List Cmd) : Join (take a cs) (leave a cs) a := by
  intro p
  by_cases e : (summary p .held cs).need = 0
  · exact .inl (by simp [take,leave,e])
  · exact .inr (by simp [take,leave,e])

private theorem needed (ok : safe s cs) (v : Valid s.h s.a f) {p}
    (e : (summary p .held cs).need ≠ 0) : s.a p ≠ none := by
  intro z
  have h := (safety v cs).mp ok p .held
  simp [stock,z] at h
  exact e h

/-- The caller retains its other titles. They and the original external
frame form precisely the new external frame of the closure. -/
theorem move (v : Valid s.h s.a f) (ok : safe s cs) :
    Join (leave s.a cs) f (outside s cs) ∧
    Valid s.h (take s.a cs) (outside s cs) := by
  have eq : take (active s.h) cs = take s.a cs := by
    funext p
    by_cases e : (summary p .held cs).need = 0
    · simp [take,e]
    obtain ⟨_,g⟩ := Option.ne_none_iff_exists'.mp (needed ok v e)
    simp [take,e,g,(v.exclusive g).2]
  refine ⟨?_,eq ▸ partition (active s.h) cs⟩
  intro p
  by_cases e : (summary p .held cs).need = 0
  · simpa [leave,outside,e] using v p
  · obtain ⟨_,g⟩ := Option.ne_none_iff_exists'.mp (needed ok v e)
    exact .inl (by simp [outside,leave,e,(v.exclusive g).1])

theorem sufficient (v : Valid s.h s.a f) (ok : safe s cs) : safe (inside s cs) cs := by
  have inv : Valid (inside s cs).h (inside s cs).a (outside s cs) := (move v ok).2
  apply (safety inv _).mpr
  intro p k
  have h := (safety v cs).mp ok p k
  cases k with
  | vacant => exact h
  | held =>
    by_cases e : (summary p .held cs).need = 0
    · rw [e]; exact Nat.zero_le _
    · simpa [inside,stock,take,e] using h

/-- Any executable suballocation of the original titles contains the
captured tickets, including their generations. -/
theorem least {a rest : Rights} (v : Valid s.h s.a f)
    (split : Join a rest s.a) (ok : safe ⟨s.h,a⟩ cs) :
    ∀ p g, take s.a cs p = some g → a p = some g := by
  intro p g h
  unfold take at h
  split at h
  · contradiction
  next n =>
    obtain ⟨_,_,inv⟩ := v.comm.regroup split
    exact ((split p).resolve_left (fun z => needed ok inv n z.1)).2.trans h

/-- Move the final titles back to the caller. Old tickets are not
restored blindly, since the closure may have freed and reallocated. -/
theorem returnTitles (v : Valid s.h s.a f) (ok : safe s cs) :
    let out := finish (inside s cs) cs
    ∃ a, Join out.a (leave s.a cs) a ∧ Valid out.h a f ∧
      ∀ p g, leave s.a cs p = some g → out.h p = s.h p := by
  obtain ⟨frame,inv⟩ := move v ok
  obtain ⟨post,unchanged,_⟩ := traceValid (execution (sufficient v ok)) inv
  obtain ⟨a,join,valid⟩ := post.regroup frame.comm
  exact ⟨a,join,valid.comm,fun p g h => unchanged p g (frame.exclusive h).2⟩

/-- Independent entrance from the same heap snapshot. This concerns
exclusive titles only. It does not authorize races for vacant cells. -/
def twoEnvironments (s : State) (cs : List Cmd) :=
  ∃ a b, Join a b s.a ∧ safe ⟨s.h,a⟩ cs ∧ safe ⟨s.h,b⟩ cs

theorem split_iff (v : Valid s.h s.a f) (ok : safe s cs) :
    twoEnvironments s cs ↔ take s.a cs = noneHeld := by
  constructor
  · rintro ⟨a,b,h,i,j⟩
    funext p
    cases e : take s.a cs p with
    | none => rfl
    | some g => exact (noDouble h (least v h i _ _ e) (least v h.comm j _ _ e)).elim
  · intro h
    have k := sufficient v ok
    unfold inside at k
    rw [h] at k
    exact ⟨noneHeld,s.a,fun _ => .inl ⟨rfl,rfl⟩,k,ok⟩

theorem balanced (v : Valid s.h s.a f) (ok : safe s cs) :
    safe s (cs ++ cs) ↔ ∀ p k, (summary p k cs).need = (summary p k cs).give := by
  rw [repeat_iff v ok]
  constructor <;> intro h p k <;> have e := (conservation v ok p k).2 <;>
    have j := h p k <;> omega

theorem physicalDichotomy (v : Valid s.h s.a f) (ok : safe s cs) :
    (∀ n, safe s (List.replicate n cs).flatten) ∨
    (∀ n, safe s (List.replicate n cs).flatten ↔ n ≤ 1) := by
  by_cases h : safe s (cs ++ cs)
  · exact .inl (allRepeats v ok h)
  right
  intro n
  match n with
  | 0 => exact iff_of_true trivial (by decide)
  | 1 => simpa using ok
  | n+2 =>
    refine iff_of_false (fun z => h ?_) (by omega)
    have pre (l r : List Cmd) (s : State) (j : safe s (l ++ r)) : safe s l := by
      induction l generalizing s with
      | nil => trivial
      | cons c cs ih => exact ⟨j.1,ih _ j.2⟩
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,
      ← List.append_assoc] at z
    exact pre _ _ _ z

theorem repeatNoSplit :
    (∀ n, safe mine (List.replicate n (.store 0 1))) ∧
    ¬twoEnvironments mine [.store 0 1] := by
  refine ⟨fun n => repeatWrite _ _ _ _ (by unfold own; decide),?_⟩
  obtain ⟨f,v⟩ := validAll.2.2
  intro h
  have bad := (split_iff v (show safe mine [.store 0 1] from ⟨by change mine.a 0 ≠ none; decide,trivial⟩)).mp h
  exact (by decide : take mine.a [.store 0 1] 0 ≠ none) (congrFun bad 0)

theorem splitNoRepeat :
    twoEnvironments emptyS [.issue 0 1] ∧ ¬safe emptyS [.issue 0 1,.issue 0 1] :=
  ⟨⟨noneHeld,noneHeld,fun _ => .inl ⟨rfl,rfl⟩,⟨rfl,trivial⟩,⟨rfl,trivial⟩⟩,
   fun h => (by unfold vac; decide : ¬vac (after emptyS (.issue 0 1)) 0) h.2.1⟩
end Research.Ownership.Observation.Capture

namespace Yuta.ClosureBalance
open YutaUsage Yuta.Term Yuta.ResourceBalance Yuta.Admission
open Research.Ownership Research.Ownership.Observation

/-- Interpret one captured channel by a single physical title. Repetition
uses the same address each time. This is the account implementation from
ResourceBalance, not a simulation of arbitrary generated code. -/
def call (q x : Q) (p : Addr) := perform (account q) p (rank x)

theorem unfoldCalls (q x : Q) (p n : Nat) :
    (List.replicate n (call q x p)).flatten = perform (account q) p (n * rank x) := by
  induction n with
  | zero => simp [perform]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm]
    unfold call perform
    generalize n * rank x = l
    generalize rank x = k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

theorem physical {s : State} {f : Rights} (v : Valid s.h s.a f)
    (q x : Q) (p n : Nat) (init : stock s p .held = (account q).initial) :
    safe s (List.replicate n (call q x p)).flatten ↔ required q x n ≤ (account q).initial := by
  rw [unfoldCalls]
  constructor
  · intro ok
    have h := (safety v _).mp ok p .held
    rwa [performCost,init] at h
  · intro h
    cases z : n * rank x with
    | zero => exact trivial
    | succ j =>
      have title (e : (account q).initial = 1) : own s p := by
        intro eq; simp [stock,eq,e] at init
      rw [amount,z] at h
      cases q with
      | none => simp [account] at h
      | many => exact repeatWrite s p 0 _ (title rfl)
      | once =>
        have : j = 0 := by simp [account] at h; omega
        subst j
        exact ⟨title rfl,trivial⟩

/-- An independent account test per binding and per channel. The
quantifiers do not require all channels to own one common address. -/
def probe (q : Q) : State := if q = 0 then emptyS else mine

theorem probes (g : Ctx) (u : Uses) (n : Nat) :
    Funded g u n ↔ ∀ i b, g[i]? = some b → ∀ c,
      let q := b.mode.weight.get c
      safe (probe q) (List.replicate n (call q ((u i).get c) 0)).flatten := by
  have aux (q x : Q) : safe (probe q) (List.replicate n (call q x 0)).flatten ↔
      required q x n ≤ (account q).initial := by
    have h : valid (probe q) := by
      unfold probe; split
      · exact validAll.1
      · exact validAll.2.2
    obtain ⟨f,v⟩ := h
    exact physical (s := probe q) v q x 0 n (by cases q <;> rfl)
  simp only [Funded,aux]

theorem physicalPromotion {D : Fams} {S : Scope} {b : Grant} {a e t : Expr} {u : Uses}
    (one : TermOK D S (.lam .once b a e) (.pi .once b a t) u) :
    TermOK D S (.lam .many b a e) (.pi .many b a t) u ↔
      ∀ i z, S.frame[i]? = some z → ∀ c,
        let q := z.mode.weight.get c
        safe (probe q) (List.replicate 2 (call q ((u i).get c) 0)).flatten := by
  rw [promote,and_iff_right one,probes]
end Yuta.ClosureBalance

namespace Yuta.ClosureBalance
#print axioms amount
#print axioms single
#print axioms funded_iff
#print axioms unlimited
#print axioms exactOnce
#print axioms promote
#print axioms copyableChoice
#print axioms dichotomy
#print axioms mixed
#print axioms Examples.checkedBoundary
#print axioms Examples.twoTokens
#print axioms physicalPromotion
end Yuta.ClosureBalance

namespace Research.Ownership.Observation.Capture
#print axioms move
#print axioms sufficient
#print axioms least
#print axioms returnTitles
#print axioms split_iff
#print axioms balanced
#print axioms physicalDichotomy
#print axioms repeatNoSplit
#print axioms splitNoRepeat
end Research.Ownership.Observation.Capture
