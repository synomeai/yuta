import Init

/-! Safety of a finite trace with arbitrarily many reference registers.
Addresses are opaque. Allocation creates a fresh name by shifting old names.
Freed names may persist in registers. Only the success of the trace is
observed; there is no pointer comparison, finite capacity or value branch.
-/
namespace AliasSafety
structure State (I : Type) where
  ptr : I → Nat
  heap : Nat → Option Bool

inductive Op (I : Type) where
  | alloc (i : I)
  | read (i : I)
  | write (i : I) (value : Bool)
  | copy (src dst : I)
  | free (i : I)

variable {I : Type}
def empty : State I := ⟨fun _ => 0, fun _ => none⟩
def value (s : State I) (i : I) := s.heap (s.ptr i)
def Live (s : State I) (i : I) := value s i ≠ none
def Alias (s : State I) (i j : I) := Live s i ∧ s.ptr i = s.ptr j

theorem diag (s : State I) (i : I) : Alias s i i ↔ Live s i := by simp [Alias]
theorem swap {s : State I} {i j} (h : Alias s i j) : Alias s j i := by
  exact ⟨by unfold Live value; rw [← h.2]; exact h.1,h.2.symm⟩
theorem link {s : State I} {i j k} (h : Alias s i j) (g : Alias s j k) : Alias s i k :=
  ⟨h.1,h.2.trans g.2⟩

def enabled (s : State I) : Op I → Prop
  | .alloc _ => True
  | .read i | .write i _ | .copy i _ | .free i => Live s i

variable [DecidableEq I]

def redirect (a b j : I) := if j = b then a else j

/-- Used only after checking enabledness. -/
def next (s : State I) : Op I → State I
  | .alloc i => ⟨fun j => if j = i then 0 else s.ptr j + 1,
                 fun n => match n with | 0 => some false | k+1 => s.heap k⟩
  | .copy i j => ⟨fun x => s.ptr (redirect i j x),s.heap⟩
  | .free i => ⟨s.ptr, fun k => if k = s.ptr i then none else s.heap k⟩
  | .write i v => ⟨s.ptr, fun k => if k = s.ptr i then some v else s.heap k⟩
  | .read _ => s

def Safe (s : State I) : List (Op I) → Prop
  | [] => True
  | o::w => enabled s o ∧ Safe (next s o) w

def update (R : I → I → Prop) : Op I → I → I → Prop
  | .alloc i,x,y => (x = i ∧ y = i) ∨ (x ≠ i ∧ y ≠ i ∧ R x y)
  | .copy i j,x,y => R (redirect i j x) (redirect i j y)
  | .free i,x,y => R x y ∧ ¬ R x i
  | .read _,x,y | .write _ _,x,y => R x y

theorem liveFree (s : State I) (i j : I) :
    Live (next s (.free i)) j ↔ Live s j ∧ ¬ Alias s j i := by
  by_cases h : s.ptr j = s.ptr i <;> simp [Alias,Live,value,next,h]

theorem liveWrite (s : State I) (i j : I) (v : Bool) (h : Live s i) :
    Live (next s (.write i v)) j ↔ Live s j := by
  by_cases e : s.ptr j = s.ptr i <;> simp [Live,value,next,e] at *
  exact h

theorem evolve (s : State I) (o : Op I) (h : enabled s o) :
    Alias (next s o) = update (Alias s) o := by
  funext x y; apply propext
  cases o with
  | read | copy => rfl
  | write i v => exact and_congr (liveWrite s i x v h) Iff.rfl
  | free i =>
    change (Live (next s (.free i)) x ∧ s.ptr x = s.ptr y) ↔ Alias s x y ∧ ¬ Alias s x i
    rw [liveFree]; unfold Alias; grind
  | alloc i =>
    by_cases a : x = i <;> by_cases b : y = i <;>
      simp [Alias,Live,value,next,update,a,b]

def guard (R : I → I → Prop) : Op I → Prop
  | .alloc _ => True
  | .read i | .write i _ | .copy i _ | .free i => R i i

def predict (R : I → I → Prop) : List (Op I) → Prop
  | [] => True
  | o::w => guard R o ∧ predict (update R o) w

theorem exactTrace (s : State I) (w : List (Op I)) :
    Safe s w ↔ predict (Alias s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons o w ih =>
    have e : guard (Alias s) o ↔ enabled s o := by cases o <;> simp [guard,enabled,diag]
    rw [Safe,predict,e]
    exact and_congr_right fun h => by rw [ih,evolve s o h]

def Future (s t : State I) := ∀ w, Safe s w ↔ Safe t w

/-- A read tests validity. Freeing one handle then reading another
distinguishes the alias partition without pointer equality. -/
theorem probe (s : State I) (x y : I) :
    Alias s x y ↔ Safe s [.read x] ∧ Safe s [.read y] ∧ ¬ Safe s [.free y,.read x] := by
  simp only [Safe,enabled,liveFree,and_true]
  exact ⟨fun h => ⟨h.1,(swap h).1,fun e => e.2.2 h⟩,
    fun h => Classical.byContradiction fun k => h.2.2 ⟨h.2.1,h.1,k⟩⟩

theorem minimal (s t : State I) : Future s t ↔ Alias s = Alias t := by
  constructor
  · intro h
    funext x y; apply propext
    rw [probe,probe,h,h,h]
  · intro e w; rw [exactTrace,exactTrace,e]

theorem twoSteps (s t : State I) :
    Future s t ↔ ∀ w : List (Op I), w.length ≤ 2 → (Safe s w ↔ Safe t w) := by
  refine ⟨fun h w _ => h w,fun h => (minimal ..).mpr ?_⟩
  funext x y; apply propext
  rw [probe,probe,h [.read x] (by simp),h [.read y] (by simp),
    h [.free y,.read x] (by simp)]

def LocalFuture (P : I → Prop) (s t : State I) :=
  ∀ w : List (Op I), (∀ o ∈ w, match o with
    | .copy x y => P x ∧ P y
    | .alloc i | .free i | .read i | .write i _ => P i) → (Safe s w ↔ Safe t w)

def Agree (P : I → Prop) (s t : State I) :=
  ∀ x y, P x → P y → (Alias s x y ↔ Alias t x y)

theorem localExact (P : I → Prop) (s t : State I) :
    LocalFuture P s t ↔ Agree P s t := by
  constructor
  · intro h x y a b
    rw [probe,probe,h [.read x] (by simp [a]),h [.read y] (by simp [b]),
      h [.free y,.read x] (by simp [a,b])]
  · intro q w
    induction w generalizing s t with
    | nil => intro _; rfl
    | cons o w ih =>
      intro z
      have m := z o (by simp)
      have l (i) (p : P i) : Live s i ↔ Live t i := by rw [← diag,← diag t,q i i p p]
      have e : enabled s o ↔ enabled t o := by
        cases o <;> simp only [enabled] <;> first | rfl | exact l _ m | exact l _ m.1
      rw [Safe,Safe,← e]
      refine and_congr_right fun a => ih _ _ ?_ (fun k h => z k (by simp [h]))
      intro i j u v
      rw [evolve s o a,evolve t o (e.mp a)]
      cases o with
      | copy x y =>
        have r (k) (p : P k) : P (redirect x y k) := by
          unfold redirect; split; exact m.1; exact p
        exact q _ _ (r _ u) (r _ v)
      | free x => exact and_congr (q _ _ u v) (not_congr (q _ _ u m))
      | _ => simp only [update,q i j u v]

def Separate (s : State I) (i : I) (P : I → Prop) :=
  ∀ j, P j → ¬ Alias s j i

/-- Preserving arbitrary clients of protected handles requires exactly
separation from those handles. It says nothing about unobserved aliases. -/
theorem release (s : State I) (i : I) (P : I → Prop) :
    (enabled s (.free i) ∧ LocalFuture P s (next s (.free i))) ↔
    Live s i ∧ Separate s i P := by
  rw [localExact]
  refine and_congr_right fun h => ?_
  constructor
  · intro q j p a
    have k := (q j j p p).mp ((diag ..).mpr a.1)
    exact ((liveFree ..).mp ((diag ..).mp k)).2 a
  · intro q x y px _
    rw [evolve _ _ h,update,and_iff_left (q _ px)]

theorem uniqueFree (s : State I) (i : I) :
    (enabled s (.free i) ∧ LocalFuture (· ≠ i) s (next s (.free i))) ↔
      Live s i ∧ ∀ j, Alias s j i → j = i := by
  rw [release]; unfold Separate; grind

theorem writeSafe (s : State I) (i : I) (v : Bool) (h : Live s i) :
    Future s (next s (.write i v)) :=
  (minimal ..).mpr (evolve s (.write i v) h).symm

/-- If clients can observe values, protection against every write
recovers precisely the same separation condition as release. -/
theorem writeValues (s : State I) (i : I) (P : I → Prop) (h : Live s i) :
    (∀ v j, P j → value (next s (.write i v)) j = value s j) ↔ Separate s i P := by
  constructor
  · intro q j p a
    have e := (q false j p).trans (q true j p).symm
    simp [value,next,a.2] at e
  · intro q v j p
    have ne : s.ptr j ≠ s.ptr i := fun e => q j p (swap ⟨h,e.symm⟩)
    simp [value,next,ne]

/-- Clients without free, including arbitrary copies, need only validity. -/
theorem noFree (s t : State I) :
    (∀ w, (∀ j, Op.free j ∉ w) → (Safe s w ↔ Safe t w)) ↔ ∀ j, Live s j ↔ Live t j := by
  constructor
  · intro h j; simpa [Safe,enabled] using h [.read j] (by simp)
  · intro q w
    induction w generalizing s t with
    | nil => intro _; rfl
    | cons o w ih =>
      intro f
      have e : enabled s o ↔ enabled t o := by cases o <;> simp [enabled,q]
      rw [Safe,Safe,← e]
      refine and_congr_right fun a => ih _ _ ?_ (fun j k => f j (by simp [k]))
      intro j
      rw [← diag,← diag (next t _),evolve s o a,evolve t o (e.mp a)]
      cases o with
      | free i => exact (f i (by simp)).elim
      | _ => simp only [update,diag,q]

/-- The relation between aliases can be invisible to one-step tests. -/
def one : State Bool := ⟨fun _ => 0,fun _ => some false⟩
def two : State Bool := ⟨Bool.toNat,fun _ => some false⟩

theorem shortest :
    (∀ o, Safe one [o] ↔ Safe two [o]) ∧
    ¬ Safe one [.free false,.read true] ∧ Safe two [.free false,.read true] := by
  refine ⟨fun o => ?_,?_,?_⟩
  · cases o <;> rfl
  · simp [Safe,enabled,Live,value,next,one]
  · simp [Safe,enabled,Live,value,next,two]

theorem aliasStillSafe : Alias one true false ∧ Safe one [.free false,.alloc true,.read true] := by
  simp [Alias,Safe,enabled,Live,value,next,one]

/-- Incoming handles which this straight-line continuation dereferences
before replacing them. Copy checks its source, not its old destination. -/
def need : List (Op I) → I → Prop
  | [],_ => False
  | .alloc i::w,j => j ≠ i ∧ need w j
  | .copy i k::w,j => j = i ∨ (j ≠ k ∧ need w j)
  | .read i::w,j | .write i _::w,j | .free i::w,j => j = i ∨ need w j

def erase (s : State I) (n : Nat) : State I :=
  ⟨s.ptr,fun a => if a = n then none else s.heap a⟩

omit [DecidableEq I] in
theorem alive (s : State I) (n : Nat) (i : I) :
    Live (erase s n) i ↔ Live s i ∧ s.ptr i ≠ n := by
  by_cases e : s.ptr i = n <;> simp [Live,value,erase,e]

theorem commuteAlloc (s : State I) (n : Nat) (i : I) :
    next (erase s n) (.alloc i) = erase (next s (.alloc i)) (n+1) := by
  simp only [next,erase,State.mk.injEq,true_and]
  funext k
  cases k <;> simp

theorem commuteFree (s : State I) (n : Nat) (i : I) :
    next (erase s n) (.free i) = erase (next s (.free i)) n := by
  simp only [next,erase,State.mk.injEq,true_and]
  funext k; grind

theorem commuteWrite (s : State I) (n : Nat) (i : I) (v : Bool) (h : s.ptr i ≠ n) :
    next (erase s n) (.write i v) = erase (next s (.write i v)) n := by
  simp only [next,erase,State.mk.injEq,true_and]
  funext k; grind

theorem fixed (w : List (Op I)) (s : State I) (ok : Safe s w) (n : Nat) :
    Safe (erase s n) w ↔ ∀ j, need w j → s.ptr j ≠ n := by
  induction w generalizing s n with
  | nil => simp [Safe,need]
  | cons o w ih =>
    rw [Safe] at ok ⊢
    cases o with
    | alloc i =>
      rw [commuteAlloc,ih _ ok.2]
      simp only [enabled,true_and,need,next]
      constructor
      · intro h j p; simpa [p.1] using h j p.2
      · intro h j p
        split
        · omega
        · rename_i ne; exact fun eq => h j ⟨ne,p⟩ (Nat.succ.inj eq)
    | copy i k =>
      change Live (erase s n) i ∧ Safe (erase (next s (.copy i k)) n) w ↔ _
      rw [alive,ih _ ok.2,and_iff_right (show Live s i from ok.1)]
      simp only [need,next,redirect]
      constructor
      · rintro ⟨p,q⟩ j (rfl|⟨ne,y⟩)
        · exact p
        · simpa [ne] using q j y
      · intro h
        exact ⟨h i (.inl rfl),fun j y => by split <;> grind⟩
    | read i =>
      change Live (erase s n) i ∧ Safe (erase s n) w ↔ _
      rw [alive,ih s ok.2,and_iff_right (show Live s i from ok.1)]
      simp only [need]; grind
    | free i =>
      rw [commuteFree,ih _ ok.2,enabled,alive,and_iff_right (show Live s i from ok.1)]
      simp only [need,next]; grind
    | write i v =>
      rw [enabled,alive,and_iff_right (show Live s i from ok.1)]
      by_cases e : s.ptr i = n
      · simp only [need]; grind
      · rw [commuteWrite s n i v e,ih _ ok.2]
        simp only [need,next]; grind

theorem earlyFree (w : List (Op I)) (s : State I) (i : I) (ok : Safe s w) :
    Safe s (.free i :: w) ↔ Live s i ∧ Separate s i (need w) := by
  change Live s i ∧ Safe (erase s (s.ptr i)) w ↔ _
  rw [fixed w s ok]
  exact and_congr_right fun h =>
    ⟨fun k j p a => k j p a.2,fun k j p e => k j p (swap ⟨h,e.symm⟩)⟩

/-- Admissible diagrams are partial equivalence relations. Invalid
registers have no incident edges, not even a self-loop. -/
structure Diagram (R : I → I → Prop) : Prop where
  sym : ∀ {i j}, R i j → R j i
  trans : ∀ {i j k}, R i j → R j k → R i k

omit [DecidableEq I] in
theorem shape (s : State I) : Diagram (Alias s) := ⟨swap,link⟩

inductive Attain : State I → Prop
  | init : Attain empty
  | step {s : State I} (o) : Attain s → enabled s o → Attain (next s o)

theorem realizeOn (R : I → I → Prop) (d : Diagram R) (l : List I) (nd : l.Nodup) :
    ∃ s, Attain s ∧ ∀ x y, Alias s x y ↔ x ∈ l ∧ y ∈ l ∧ R x y := by
  induction l with
  | nil => exact ⟨empty,.init,by simp [Alias,Live,value,empty]⟩
  | cons i l ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp nd
    obtain ⟨s,ok,e⟩ := ih k
    have diagR {x y} (p : R x y) : R x x := d.trans p (d.sym p)
    by_cases seen : ∃ j ∈ l, R i j
    · obtain ⟨j,m,p⟩ := seen
      have a : enabled s (.copy j i) :=
        (diag s j).mp ((e j j).mpr ⟨m,m,diagR (d.sym p)⟩)
      refine ⟨_,.step _ ok a,fun x y => ?_⟩
      rw [evolve _ _ a,update,e]
      have r (z) : R i z ↔ R j z := ⟨d.trans (d.sym p),d.trans p⟩
      have u (z) : R z i ↔ R z j := ⟨fun h => d.trans h p,fun h => d.trans h (d.sym p)⟩
      by_cases f : x = i <;> by_cases g : y = i <;>
        simp [redirect,f,g,m,r,u]
    · have absent (j) (a : j ∈ l) : ¬ R i j := fun h => seen ⟨j,a,h⟩
      have other (j) (a : j ∈ l) : ¬ R j i := fun h => absent j a (d.sym h)
      by_cases live : R i i
      · refine ⟨_,.step (.alloc i) ok trivial,fun x y => ?_⟩
        rw [evolve s (.alloc i) trivial, update,e]
        simp only [List.mem_cons]; grind
      · refine ⟨s,ok,fun x y => ?_⟩
        rw [e]; simp only [List.mem_cons]; grind

theorem realizable (all : List I) (nd : all.Nodup) (full : ∀ i, i ∈ all)
    (R : I → I → Prop) : (∃ s, Attain s ∧ Alias s = R) ↔ Diagram R := by
  constructor
  · rintro ⟨s,_,rfl⟩; exact shape s
  · intro h
    obtain ⟨s,a,e⟩ := realizeOn R h all nd
    exact ⟨s,a,by funext x y; apply propext; simpa [full] using e x y⟩

/-- Add a distinguished element. Its block contains exactly the invalid
registers. Thus successful future classes on n registers correspond to
partitions of n+1 elements (Bell numbers). -/
def extend (R : I → I → Prop) : Option I → Option I → Prop
  | none,none => True
  | some i,none | none,some i => ¬ R i i
  | some i,some j => R i j ∨ (¬ R i i ∧ ¬ R j j)

def restrict (E : Option I → Option I → Prop) (i j : I) :=
  E (some i) (some j) ∧ ¬ E (some i) none

omit [DecidableEq I] in
theorem partition {R : I → I → Prop} (h : Diagram R) : Equivalence (extend R) := by
  have a {i j} (p : R i j) : R i i := h.trans p (h.sym p)
  have b {i j} (p : R i j) : R j j := h.trans (h.sym p) p
  have sy := @h.sym
  have tr := @h.trans
  constructor
  · rintro (_|i) <;> simp [extend] <;> exact Classical.em _
  · rintro (_|i) (_|j) <;> simp only [extend] <;> grind
  · rintro (_|i) (_|j) (_|k) <;> simp only [extend] <;> grind

omit [DecidableEq I] in
theorem diagram {E : Option I → Option I → Prop} (h : Equivalence E) : Diagram (restrict E) := by
  constructor
  · exact fun a => ⟨h.symm a.1,fun b => a.2 (h.trans a.1 b)⟩
  · exact fun a b => ⟨h.trans a.1 b.1,a.2⟩

omit [DecidableEq I] in
theorem inverseR {R : I → I → Prop} (h : Diagram R) : restrict (extend R) = R := by
  funext i j
  have a (p : R i j) : R i i := h.trans p (h.sym p)
  simp only [restrict,extend]; grind

omit [DecidableEq I] in
theorem inverseE {E : Option I → Option I → Prop} (h : Equivalence E) :
    extend (restrict E) = E := by
  have r := h.refl
  have s := @h.symm
  have t := @h.trans
  funext x y
  cases x <;> cases y <;> simp only [extend,restrict] <;> grind

abbrev Matrix (I : Type) := I → I → Bool

def transition (b : Matrix I) : Op I → Matrix I
  | .alloc i => fun x y => if x = i then decide (y = i) else if y = i then false else b x y
  | .copy i j => fun x y => b (redirect i j x) (redirect i j y)
  | .free i => fun x y => b x y && !b x i
  | .read _ | .write _ _ => b

def allowed (b : Matrix I) : Op I → Bool
  | .alloc _ => true
  | .read i | .write i _ | .copy i _ | .free i => b i i

def check (b : Matrix I) : List (Op I) → Bool
  | [] => true
  | o::w => allowed b o && check (transition b o) w

def graph (b : Matrix I) (i j : I) := b i j = true

theorem transitionEq (b : Matrix I) (o : Op I) :
    graph (transition b o) = update (graph b) o := by
  funext x y
  cases o with
  | alloc i => by_cases a : x = i <;> by_cases c : y = i <;> simp [graph,transition,update,a,c]
  | free => simp [graph,transition,update]
  | _ => rfl

theorem implements (w : List (Op I)) (b : Matrix I) :
    check b w = true ↔ predict (graph b) w := by
  induction w generalizing b with
  | nil => simp [check,predict]
  | cons o w ih =>
    rw [check,predict,Bool.and_eq_true,ih,transitionEq]
    exact and_congr (by cases o <;> simp [allowed,guard,graph]) Iff.rfl

theorem executeEmpty (w : List (Op I)) :
    check (fun _ _ => false) w = true ↔ Safe empty w := by
  have e : Alias (empty : State I) = graph (fun _ _ => false) := by
    funext x y; simp [Alias,empty,Live,value,graph]
  rw [implements,exactTrace,e]

/-- No encoding preserving future safety on reachable states can
identify two different partitions. No enumeration order is assumed. -/
theorem lowerBound {B : Type} (code : State I → B)
    (ok : ∀ s t, Attain s → Attain t → code s = code t → Future s t)
    (all : List I) (nd : all.Nodup) (full : ∀ i, i ∈ all) :
    ∃ f : {E : Option I → Option I → Prop // Equivalence E} → B, Function.Injective f := by
  let Part := {E : Option I → Option I → Prop // Equivalence E}
  have choose (p : Part) : ∃ s, Attain s ∧ Alias s = restrict p.val :=
    (realizable all nd full _).mpr (diagram p.property)
  let repr (p : Part) := Classical.choose (choose p)
  have spec (p : Part) : Attain (repr p) ∧ Alias (repr p) = restrict p.val :=
    Classical.choose_spec (choose p)
  refine ⟨fun p => code (repr p),?_⟩
  intro p q e
  have a := (minimal ..).mp (ok _ _ (spec p).1 (spec q).1 e)
  rw [(spec p).2,(spec q).2] at a
  apply Subtype.ext
  exact (inverseE p.property).symm.trans ((congrArg extend a).trans (inverseE q.property))

/-- Executable backwards predicate. No heap access is required. -/
def demand : List (Op I) → I → Bool
  | [],_ => false
  | .alloc i::w,j => decide (j ≠ i) && demand w j
  | .copy i k::w,j => decide (j = i) || (decide (j ≠ k) && demand w j)
  | .read i::w,j | .write i _::w,j | .free i::w,j => decide (j = i) || demand w j

theorem demand_iff (w : List (Op I)) (i : I) : demand w i = true ↔ need w i := by
  induction w with
  | nil => simp [demand,need]
  | cons o w ih => cases o <;> simp [demand,need,ih]

/-- For an already safe continuation. The register list may include
duplicates but must cover all registers for the correctness theorem. -/
def canRelease (all : List I) (b : Matrix I) (i : I) (w : List (Op I)) :=
  b i i && all.all (fun j => !(demand w j && b j i))

theorem canRelease_iff (s : State I) (b : Matrix I) (e : graph b = Alias s)
    (i : I) (w : List (Op I)) (ok : Safe s w) :
    ∀ all : List I, (∀ j, j ∈ all) →
    (canRelease all b i w = true ↔ Safe s (.free i :: w)) := by
  intro all full
  rw [earlyFree w s i ok,← diag,canRelease,Bool.and_eq_true,List.all_eq_true,← e]
  unfold Separate
  rw [← e]
  simp only [graph,full,true_implies,Bool.not_eq_true',Bool.and_eq_false_iff]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v,fun j p q => ?_⟩
    have u := (demand_iff w j).mpr p
    have k := h j
    simp [q,u] at k
  · rintro ⟨v,h⟩
    refine ⟨v,fun j => ?_⟩
    have k := h j
    rw [← demand_iff] at k
    cases a : demand w j <;> cases c : b j i <;> simp_all

/-- The same alias topology admits early release before overwriting
a handle but rejects it before using that handle. -/
example : check (I := Nat) (fun _ _ => false)
    [.alloc 0,.copy 0 1,.copy 1 2,.free 0,.read 2] = false := by decide
example : check (I := Nat) (fun _ _ => false)
    [.alloc 0,.copy 0 1,.copy 1 2,.free 0,.alloc 2,.read 2] = true := by decide

/-- Safety alone forgets leaks and stored bits. This checker cannot
justify elimination of an allocation or write under stronger observations. -/
theorem leakInvisible :
    let s : State Bool := ⟨fun _ => 0, fun n => if n = 1 then some true else none⟩
    Future empty s ∧ (empty : State Bool).heap ≠ s.heap := by
  refine ⟨(minimal ..).mpr ?_,?_⟩
  · funext i j; simp [Alias,empty,Live,value]
  · intro e; have h := congrFun e 1; cases h

example : canRelease [false,true] (fun _ _ => true) false [.read true] = false := by decide
example : canRelease [false,true] (fun _ _ => true) false [.alloc true,.read true] = true := by decide

/-- Even restricting to two live handles, no fixed-size code can
distinguish all future tests when the register names are unbounded.
The finite families below also test the effect of aliases alone. -/
def pairState (i : Nat) :=
  next (next (empty : State Nat) (.alloc 0)) (.copy 0 (i+1))

theorem pairReachable (i : Nat) : Attain (pairState i) :=
  .step _ (.step _ .init trivial) (by simp [enabled,Live,value,next])

theorem manyNames {B : Type} (f : State Nat → B)
    (ok : ∀ s t, Attain s → Attain t → f s = f t → Future s t) :
    Function.Injective (fun i => f (pairState i)) := by
  intro i j e
  have h := ok _ _ (pairReachable i) (pairReachable j) e [.read (i+1)]
  apply Classical.byContradiction; intro q
  simp [Safe,enabled,Live,value,pairState,next,redirect,q,empty] at h

/-- Even fixing every register's validity, there is no uniform finite
bound as the register count grows. For each possible partner of 0,
realize a partition where just that partner aliases 0. -/
theorem partners (n : Nat) :
    ∃ f : Fin n → State (Fin (n+1)),
      (∀ i, Attain (f i)) ∧ (∀ i j, Live (f i) j) ∧
      ∀ i j, Future (f i) (f j) ↔ i = j := by
  let name (i : Fin n) (x : Fin (n+1)) :=
    if x.val = i.val+1 then 0 else x.val
  let R (i : Fin n) (x y : Fin (n+1)) := name i x = name i y
  have h (i : Fin n) : ∃ s, Attain s ∧ Alias s = R i :=
    (realizable (List.finRange _) (List.nodup_finRange _) List.mem_finRange (R i)).mpr
      ⟨fun p => Eq.symm p,fun p q => Eq.trans p q⟩
  let f (i : Fin n) := Classical.choose (h i)
  have e (i) : Attain (f i) ∧ Alias (f i) = R i := Classical.choose_spec (h i)
  refine ⟨f,fun i => (e i).1,fun i j => ?_,fun i j => ?_⟩
  · rw [← diag,(e i).2]
  · refine ⟨fun a => ?_,by rintro rfl; exact fun _ => Iff.rfl⟩
    have k := (minimal ..).mp a
    rw [(e i).2,(e j).2] at k
    have p : R j 0 i.succ := by rw [← k]; simp [R,name]
    simp [R,name] at p
    exact Fin.ext p

end AliasSafety
