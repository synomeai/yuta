import research.AliasSafety

/-! # Independent safety checks and the limits of exclusivity

No types, grades or ownership annotations. Safety observes whether a
straight-line trace succeeds. Each register can be checked using a
single bit. A separate test describes exactly when freeing through
another handle would invalidate a later use. -/
namespace AliasSafety.Independence
variable {I : Type} [DecidableEq I]

/-- A register sees only its own events. Copy uses the source and
installs a live destination. Only a direct free clears this local bit. -/
def single (j : I) (v : Prop) : List (Op I) → Prop
  | [] => True
  | .alloc i :: w => single j (j = i ∨ v) w
  | .copy i k :: w => (j = i → v) ∧ single j (j = k ∨ v) w
  | .free i :: w => (j = i → v) ∧ single j (j ≠ i ∧ v) w
  | .read i :: w | .write i _ :: w => (j = i → v) ∧ single j v w

def Independent (s : State I) (w : List (Op I)) := ∀ j, single j (Live s j) w

omit [DecidableEq I] in
/-- All dependence on the incoming bit factors through need. -/
theorem incoming (j : I) (v : Prop) (w : List (Op I)) :
    single j v w ↔ single j True w ∧ (need w j → v) := by
  induction w generalizing v with
  | nil => simp [single,need]
  | cons o w ih =>
    cases o <;> simp only [single,need] <;> grind

def fixedChecks (w : List (Op I)) := ∀ j, single j True w

omit [DecidableEq I] in
theorem incomingAll (s : State I) (w : List (Op I)) :
    Independent s w ↔ fixedChecks w ∧ ∀ j, need w j → Live s j := by
  unfold Independent fixedChecks
  rw [← forall_and]
  exact forall_congr' fun j => incoming _ _ _

/-- Obligations at each free; in particular a dead alias need not be
removed from the register file. The state changes use pointer identities,
not the result of any future safety check. -/
def Loans (s : State I) : List (Op I) → Prop
  | [] => True
  | o :: w => (match o with
    | .free i => Separate s i (need w)
    | _ => True) ∧ Loans (next s o) w

theorem allocBit (s : State I) (i j : I) :
    Live (next s (.alloc i)) j ↔ j = i ∨ Live s j := by
  by_cases e : j = i <;> simp [Live,value,next,e]

theorem copyBit (s : State I) (i k j : I) (h : Live s i) :
    Live (next s (.copy i k)) j ↔ j = k ∨ Live s j := by
  by_cases e : j = k <;> simp [Live,value,next,redirect,e] at *
  exact h

theorem independentFree (s : State I) (w : List (Op I)) (i : I) :
    Independent (next s (.free i)) w ↔
      (∀ j, single j (j ≠ i ∧ Live s j) w) ∧ Separate s i (need w) := by
  unfold Independent Separate
  conv => lhs; ext j; rw [incoming,liveFree]
  conv => rhs; lhs; ext j; rw [incoming]
  simp only [Alias]
  constructor
  · intro p
    constructor
    · intro j
      refine ⟨(p j).1,fun e => ?_⟩
      have q := (p j).2 e
      exact ⟨fun k => q.2 ⟨q.1,congrArg s.ptr k⟩,q.1⟩
    · exact fun j e => ((p j).2 e).2
  · rintro ⟨p,q⟩ j
    exact ⟨(p j).1,fun e => ⟨((p j).2 e).2,q j e⟩⟩

theorem factor (s : State I) (w : List (Op I)) :
    Safe s w ↔ Independent s w ∧ Loans s w := by
  induction w generalizing s with
  | nil => simp [Safe,Independent,single,Loans]
  | cons o w ih =>
    rw [Safe,ih]
    have get (i) : (∀ j, j = i → Live s j) ↔ Live s i := by simp
    cases o <;> simp only [Loans]
    case alloc i =>
      simp only [enabled,Independent,single,propext (allocBit _ _ _),true_and]
    case read i =>
      simp only [enabled,Independent,single,next,true_and,forall_and,get,and_assoc]
    case write i v =>
      simp only [enabled,true_and]
      unfold Independent
      simp only [single,forall_and,get,and_assoc]
      apply and_congr_right
      intro h
      simp only [propext (liveWrite _ _ _ _ h)]
    case copy i k =>
      simp only [enabled,true_and]
      unfold Independent
      simp only [single,forall_and,get,and_assoc]
      apply and_congr_right
      intro h
      simp only [propext (copyBit _ _ _ _ h)]
    case free i =>
      simp only [enabled]
      conv => rhs; lhs; unfold Independent; simp only [single,forall_and,get]
      rw [and_assoc]
      constructor
      · rintro ⟨h,p,q⟩
        exact ⟨h,((independentFree _ _ _).mp p).1,((independentFree _ _ _).mp p).2,q⟩
      · rintro ⟨h,p,r,q⟩
        exact ⟨h,(independentFree _ _ _).mpr ⟨p,r⟩,q⟩

/-! ## Fixed partitions
A block can allocate and copy inside itself. Only selected blocks
are allowed to release. The others can still mutate: values are not
observed here. A cross-block copy is not a block-local operation. -/
section Blocks
variable {C : Type} (color : I → C) (canFree : C → Prop)
def owner : Op I → I
  | .read i | .write i _ | .free i | .alloc i | .copy i _ => i

def InScope : Op I → Prop
  | .copy i j => color i = color j
  | .free i => canFree (color i)
  | _ => True

def Admits (w : List (Op I)) := ∀ o ∈ w, InScope color canFree o

/-- A block which can free must contain each entire live alias class
that it touches. All other blocks may share. -/
def Closed (s : State I) := ∀ x y, Alias s x y → canFree (color x) → color x = color y

theorem redirectColor (i j x : I) (h : color i = color j) :
    color (redirect i j x) = color x := by
  unfold redirect; split <;> grind

theorem stable {s : State I} (h : Closed color canFree s) (o : Op I)
    (k : InScope color canFree o) (a : enabled s o) :
    Closed color canFree (next s o) := by
  intro x y p
  rw [evolve s o a] at p
  cases o with
  | read | write => exact h _ _ p
  | free => exact h _ _ p.1
  | alloc =>
    rcases p with ⟨rfl,rfl⟩|⟨_,_,q⟩
    · exact fun _ => rfl
    · exact h _ _ q
  | copy i j =>
    have u := h (redirect i j x) (redirect i j y) p
    rwa [redirectColor color i j x k,redirectColor color i j y k] at u

theorem other {s : State I} (h : Closed color canFree s) (o : Op I)
    (k : InScope color canFree o) (a : enabled s o) (c : C)
    (ne : color (owner o) ≠ c) :
    LocalFuture (fun i => color i = c) s (next s o) := by
  rw [localExact]
  intro x y u v
  rw [evolve s o a]
  cases o with
  | read | write => rfl
  | free i =>
    exact (and_iff_left (show ¬ Alias s x i from fun e =>
      ne ((h i x (swap e) k).trans u))).symm
  | alloc i =>
    change color i ≠ c at ne
    have xne : x ≠ i := by grind
    have yne : y ≠ i := by grind
    simp [update,xne,yne]
  | copy i j =>
    change color i = color j at k
    change color i ≠ c at ne
    have xne : x ≠ j := by grind
    have yne : y ≠ j := by grind
    simp [update,redirect,xne,yne]

variable [DecidableEq C]
def project (c : C) (w : List (Op I)) := w.filter (fun o => decide (color (owner o) = c))
def Parts (s : State I) (w : List (Op I)) := ∀ c, Safe s (project color c w)

theorem unchanged {s : State I} (h : Closed color canFree s) (o : Op I)
    (k : InScope color canFree o) (a : enabled s o) (c : C)
    (ne : color (owner o) ≠ c) {w : List (Op I)} (ok : Admits color canFree w) :
    Safe s (project color c w) ↔ Safe (next s o) (project color c w) := by
  apply other color canFree h o k a c ne
  intro t e
  obtain ⟨mem,r⟩ := List.mem_filter.mp e
  have q := of_decide_eq_true r
  have u := ok t mem
  cases t with
  | copy i j => exact ⟨q,Eq.trans (Eq.symm u) q⟩
  | _ => exact q

theorem splitSafe {s : State I} (h : Closed color canFree s)
    {w : List (Op I)} (ok : Admits color canFree w) :
    Safe s w ↔ Parts color s w := by
  induction w generalizing s with
  | nil => simp [Safe,Parts,project]
  | cons o w ih =>
    have k := ok o (by simp)
    have tail : Admits color canFree w := fun t m => ok t (by simp [m])
    have head (c : C) (e : color (owner o) = c) :
        Safe s (project color c (o::w)) ↔ enabled s o ∧ Safe (next s o) (project color c w) := by
      simp [project,e,Safe]
    have rest (c : C) (e : color (owner o) ≠ c) (a : enabled s o) :
        Safe s (project color c (o::w)) ↔ Safe (next s o) (project color c w) := by
      have f : project color c (o::w) = project color c w := by simp [project,e]
      rw [f]; exact unchanged color canFree h o k a c e tail
    rw [Safe]
    constructor
    · rintro ⟨a,p⟩ c
      have l := (ih (stable color canFree h o k a) tail).mp p c
      by_cases e : color (owner o) = c
      · exact (head c e).mpr ⟨a,l⟩
      · exact (rest c e a).mpr l
    · intro p
      have a := ((head _ rfl).mp (p _)).1
      refine ⟨a,(ih (stable color canFree h o k a) tail).mpr (fun c => ?_)⟩
      by_cases e : color (owner o) = c
      · exact ((head c e).mp (p c)).2
      · exact (rest c e a).mp (p c)

/-- Necessity already follows from two commands in distinct blocks. -/
theorem partitionCriterion (s : State I) :
    (∀ w, Admits color canFree w → (Safe s w ↔ Parts color s w)) ↔
      Closed color canFree s := by
  refine ⟨fun test x y h k => ?_,fun h _ => splitSafe color canFree h⟩
  apply Classical.byContradiction
  intro ne
  have ok : Admits color canFree [.free x,.read y] := by simp [Admits,InScope,k]
  have bad := (test _ ok).mpr (by
    intro c
    by_cases a : color x = c
    · have b : color y ≠ c := fun e => ne (a.trans e.symm)
      simp [project,owner,a,b,Safe,enabled,h.1]
    · by_cases b : color y = c <;> simp [project,owner,a,b,Safe,enabled,(swap h).1])
  exact ((liveFree s x y).mp bad.2.1).2 (swap h)
end Blocks

/-- Dead handles are independent, even when their raw addresses coincide. -/
def block (s : State I) (x : I) : Nat ⊕ I :=
  if s.heap (s.ptr x) = none then .inr x else .inl (s.ptr x)

omit [DecidableEq I] in
theorem blockEq (s : State I) (x y : I) :
    block s x = block s y ↔ x = y ∨ Alias s x y := by
  unfold block Alias Live value
  split <;> split <;> simp <;> grind

/-- Finest partition when every block can release. For each partition
the allowed copies are internal to that partition. -/
theorem finest {C : Type} [DecidableEq C] (color : I → C) (s : State I) :
    (∀ w, Admits color (fun _ => True) w → (Safe s w ↔ Parts color s w)) ↔
      ∀ x y, block s x = block s y → color x = color y := by
  rw [partitionCriterion]
  simp only [blockEq,Closed]
  grind

/-! ## Independent register checks with a fixed permission policy
The copy event belongs to both endpoint projections. Its source checks
liveness and its destination resets a bit. No alias identity is passed. -/
section Policy
variable (releaseAt : I → Prop) (copyAt : I → I → Prop)

def Allowed : Op I → Prop
  | .free i => releaseAt i
  | .copy i j => copyAt i j
  | _ => True

def Compatible := ∀ i j, copyAt i j → i ≠ j → ¬ releaseAt i ∧ ¬ releaseAt j

theorem preserve (k : Compatible releaseAt copyAt) {s : State I}
    (h : Closed id releaseAt s) (o : Op I) (p : Allowed releaseAt copyAt o)
    (a : enabled s o) : Closed id releaseAt (next s o) := by
  cases o with
  | copy i j =>
    intro x y q u
    rw [evolve s _ a] at q
    change Alias s (redirect i j x) (redirect i j y) at q
    change releaseAt x at u
    by_cases e : i = j
    · subst j
      have same (z : I) : redirect i i z = z := by unfold redirect; split <;> grind
      rw [same,same] at q
      exact h _ _ q u
    have m := k i j p e
    have xj : x ≠ j := fun t => m.2 (t ▸ u)
    rw [show redirect i j x = x by simp [redirect,xj]] at q
    have eq : x = redirect i j y := h _ _ q u
    unfold redirect at eq
    change x = y
    split at eq
    · exact False.elim (m.1 (eq ▸ u))
    · exact eq
  | _ => exact stable id releaseAt h _ p a

theorem localStep {s : State I} (h : Closed id releaseAt s)
    (o : Op I) (p : Allowed releaseAt copyAt o) (w : List (Op I))
    (u : Independent s (o :: w)) :
    enabled s o ∧ Independent (next s o) w := by
  unfold Independent at *
  cases o with
  | alloc i => exact ⟨trivial,fun j => by rw [allocBit]; exact u j⟩
  | read i => exact ⟨(u i).1 rfl,fun j => (u j).2⟩
  | write i v =>
    have a := (u i).1 rfl
    exact ⟨a,fun j => by rw [liveWrite _ _ _ _ a]; exact (u j).2⟩
  | copy i k =>
    have a := (u i).1 rfl
    exact ⟨a,fun j => by rw [copyBit _ _ _ _ a]; exact (u j).2⟩
  | free i =>
    refine ⟨(u i).1 rfl,fun j => ?_⟩
    have bit : Live (next s (.free i)) j ↔ j ≠ i ∧ Live s j := by
      rw [liveFree]
      exact ⟨fun ⟨a,b⟩ => ⟨fun e => b ⟨a,congrArg s.ptr e⟩,a⟩,
        fun ⟨b,a⟩ => ⟨a,fun q => b (Eq.symm (h i j (swap q) p))⟩⟩
    rw [bit]; exact (u j).2

def Exact (s : State I) := ∀ w, (∀ o ∈ w, Allowed releaseAt copyAt o) →
  (Safe s w ↔ Independent s w)

theorem sufficient {s : State I} (h : Closed id releaseAt s)
    (k : Compatible releaseAt copyAt) : Exact releaseAt copyAt s := by
  intro w ok
  refine ⟨fun a => ((factor s w).mp a).1,?_⟩
  induction w generalizing s with
  | nil => exact fun _ => trivial
  | cons o w ih =>
    intro u
    have p := ok o (by simp)
    obtain ⟨a,b⟩ := localStep releaseAt copyAt h o p w u
    exact ⟨a,ih (preserve releaseAt copyAt k h o p a) (fun t m => ok t (by simp [m])) b⟩

/-- Two events witness initial conflicts. Four suffice to force either
endpoint of a newly created alias to invalidate the other, from any heap. -/
theorem policyCriterion (s : State I) :
    Exact releaseAt copyAt s ↔ Closed id releaseAt s ∧ Compatible releaseAt copyAt := by
  refine ⟨fun test => ⟨?_,?_⟩,fun ⟨h,k⟩ => sufficient releaseAt copyAt h k⟩
  · intro x y h p
    change releaseAt x at p
    change x = y
    apply Classical.byContradiction
    intro ne
    have u : Independent s [.free x,.read y] := by
      intro j
      simp only [single]
      have a := h.1
      have b := (swap h).1
      grind
    have f := (test _ (by simp [Allowed,p])).mpr u
    exact ((liveFree s x y).mp f.2.1).2 (swap h)
  · intro x y e ne
    let t := next (next s (.alloc x)) (.copy x y)
    have q : Alias t x y := by
      simp [t,Alias,Live,value,next,redirect,ne]
    have conflict (i j : I) (a : Alias t j i) (d : i ≠ j)
        (r : i = x ∨ i = y) (l : j = x ∨ j = y) : ¬ releaseAt i := by
      intro p
      have u : Independent s [.alloc x,.copy x y,.free i,.read j] := by
        intro z
        simp only [single]
        grind
      have f := (test _ (by simp [Allowed,p,e])).mpr u
      exact ((liveFree t i j).mp f.2.2.2.1).2 a
    exact ⟨conflict x y (swap q) ne (.inl rfl) (.inr rfl),
      conflict y x q (Ne.symm ne) (.inr rfl) (.inl rfl)⟩
end Policy

/-! ## Temporary sharing and observations -/

/-- After lending a unique handle, the caller may reclaim immediately
when neither incoming handle is needed. Rebinding a name is allowed.
The continuation must already be safe with no inserted free. -/
theorem borrowEnd (s : State I) (i j : I) (w : List (Op I))
    (live : Live s i) (unique : ∀ x, Alias s x i → x = i)
    (ok : Safe (next s (.copy i j)) w) :
    Safe s (.copy i j :: .free i :: w) ↔ ¬ need w i ∧ ¬ need w j := by
  let t := next s (.copy i j)
  have r : redirect i j i = i := by unfold redirect; split <;> rfl
  have a (x : I) : Alias t x i ↔ x = i ∨ x = j := by
    unfold t
    rw [evolve s (.copy i j) live,update,r]
    by_cases e : x = j
    · simp [redirect,e,diag,live]
    · simp only [redirect,e,ite_false,or_false]
      exact ⟨unique _,fun h => h ▸ (diag s i).mpr live⟩
  have u : Live t i := (diag ..).mp ((a i).mpr (.inl rfl))
  rw [Safe,earlyFree w t i ok]
  change Live s i ∧ Live t i ∧ Separate t i (need w) ↔ _
  simp only [live,u,true_and,Separate,a]
  grind

/-- Clients rely on their current contents. Any one of the granted
writers may write either bit. A protected client must be a different
name from the writer. Read/read sharing poses no condition. -/
def StableClients (s : State I) (writer client : I → Prop) :=
  ∀ i, writer i → Live s i → ∀ v j, client j → j ≠ i →
    value (next s (.write i v)) j = value s j

theorem writerCriterion (s : State I) (writer client : I → Prop) :
    StableClients s writer client ↔
      ∀ i j, writer i → client j → Alias s i j → i = j := by
  constructor
  · intro p i j u v a
    have f := (writeValues s i (fun x => client x ∧ x ≠ i) a.1).mp
      (fun b x k => p i u a.1 b x k.1 k.2)
    exact Classical.byContradiction fun ne => f j ⟨v,Ne.symm ne⟩ (swap a)
  · intro p i u a b j v ne
    exact (writeValues s i (fun x => client x ∧ x ≠ i) a).mpr
      (fun x k q => k.2 (p i x u k.1 (swap q)).symm) b j ⟨v,ne⟩

theorem sharedWrite :
    Safe one [.write false true,.read true] ∧
    ¬ StableClients one (fun _ => True) (fun _ => True) := by
  rw [writerCriterion]
  exact ⟨by simp [Safe,enabled,Live,value,next,one],
    fun p => Bool.false_ne_true (p false true trivial trivial ⟨by simp [Live,one,value], rfl⟩)⟩

theorem temporary :
    ¬ Safe two [.copy false true,.free false,.read true] ∧
    Safe two [.copy false true,.read true,.free false,.alloc true,.read true] := by
  simp [Safe,enabled,Live,value,next,redirect,two]

/-! ## Affine release and the additional linear obligation
Track a physical object, even after its last handle is overwritten.
Allocation shifts every existing address, so zero is always fresh. -/
def move (n : Nat) : Op I → Nat
  | .alloc _ => n + 1
  | _ => n

def spent (s : State I) (n : Nat) : Op I → Nat
  | .free i => if n = s.ptr i then 1 else 0
  | _ => 0

def stock (s : State I) (n : Nat) := if s.heap n = none then 0 else 1

theorem balance (s : State I) (n : Nat) (o : Op I) (h : enabled s o) :
    spent s n o + stock (next s o) (move n o) = stock s n := by
  cases o with
  | free i | write i v =>
    change s.heap (s.ptr i) ≠ none at h
    by_cases e : n = s.ptr i <;> simp [spent,move,next,stock,e,h]
  | _ => simp [spent,move,next,stock] <;> rfl

def releases (s : State I) (n : Nat) : List (Op I) → Nat
  | [] => 0
  | o :: w => spent s n o + releases (next s o) (move n o) w

def remaining (s : State I) (n : Nat) : List (Op I) → Nat
  | [] => stock s n
  | o :: w => remaining (next s o) (move n o) w

theorem conservation (s : State I) (n : Nat) (w : List (Op I)) (ok : Safe s w) :
    releases s n w + remaining s n w = stock s n := by
  induction w generalizing s n with
  | nil => simp [releases,remaining]
  | cons o w ih =>
    rw [releases,remaining,Nat.add_assoc,ih _ _ ok.2,balance _ _ _ ok.1]

theorem affine (s : State I) (n : Nat) (w : List (Op I)) (ok : Safe s w) :
    releases s n w ≤ 1 := by
  have h := conservation s n w ok
  unfold stock at h
  split at h <;> omega

/-- Apply to the suffix after any allocation, irrespective of aliases. -/
theorem linearIff (s : State I) (i : I) (w : List (Op I))
    (ok : Safe s (.alloc i :: w)) :
    let t := next s (.alloc i)
    releases t 0 w = 1 ↔ remaining t 0 w = 0 := by
  have h := conservation (next s (.alloc i)) 0 w ok.2
  rw [show stock (next s (.alloc i)) 0 = 1 by rfl] at h
  dsimp only
  omega

/-- Two reads and a lost final reference. Neither repeated access nor
a leak constitutes a failed dereference. -/
theorem leak :
    let s : State Bool := next empty (.alloc false)
    let w : List (Op Bool) := [.read false,.read false,.alloc false]
    Safe s w ∧ releases s 0 w = 0 ∧ remaining s 0 w = 1 := by
  simp [Safe,enabled,Live,value,next,releases,remaining,spent,stock,move]


/-- Even an arbitrary predicate on each local trace (chosen after seeing
the entire initial heap) cannot fix a split alias. Each projection of
the bad trace appears separately in some good trace. -/
theorem anyLocal {C : Type} [DecidableEq C] (color : I → C)
    (canFree : C → Prop) (s : State I) :
    (∃ checkPart : C → List (Op I) → Prop, ∀ w, Admits color canFree w →
      (Safe s w ↔ ∀ c, checkPart c (project color c w))) ↔
    Closed color canFree s := by
  constructor
  · rintro ⟨test,exactly⟩ x y a k
    apply Classical.byContradiction
    intro ne
    have first := (exactly [.free x] (by simp [Admits,InScope,k])).mp ⟨a.1,trivial⟩
    have last := (exactly [.read y] (by simp [Admits,InScope])).mp ⟨(swap a).1,trivial⟩
    have f := (exactly [.free x,.read y] (by simp [Admits,InScope,k])).mpr (by
      intro c
      by_cases h : color x = c
      · have g : color y ≠ c := fun e => ne (h.trans e.symm)
        simpa [project,owner,h,g] using first c
      · simpa [project,owner,h] using last c)
    exact ((liveFree s x y).mp f.2.1).2 (swap a)
  · intro h
    exact ⟨fun _ => Safe s,fun _ ok => splitSafe color canFree h ok⟩

end AliasSafety.Independence
