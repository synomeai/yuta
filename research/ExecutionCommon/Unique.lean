import Live

/-! Uniqueness and consumption without an allocation cutoff. -/
namespace Arena.Uniqueness
open Yuta.Memory Yuta.Memory.Model Arena.Flow Arena.Live Arena.Pop

-- A least closure, not a runtime set. The carrier need not be ordered.
inductive May {α : Type} (root : α → Prop) (edge : α → α → Prop) : α → Prop where
  | seed {i} : root i → May root edge i
  | child {i j} : May root edge i → edge i j → May root edge j

section
variable {α β : Type} {root : α → Prop} {edge : α → α → Prop} {i j : α}

theorem least {S : α → Prop} (roots : ∀ i, root i → S i)
    (fields : ∀ i j, S i → edge i j → S j) (h : May root edge i) : S i := by
  induction h with
  | seed m => exact roots _ m
  | child _ e ih => exact fields _ _ ih e

-- A unique component forces the enclosing value to be unique.
theorem propagate (e : edge i j) (child : ¬May root edge j) :
    ¬ May root edge i := fun parent => child (.child parent e)

theorem rename {r : β → Prop} {g : β → β → Prop} (f : α → β)
    (seed : ∀ i, root i → r (f i)) (step : ∀ i j, edge i j → g (f i) (f j))
    (h : May root edge i) : May r g (f i) :=
  least (S := fun i => May r g (f i)) (fun _ m => .seed (seed _ m))
    (fun _ _ m q => .child m (step _ _ q)) h

theorem invariantNames {r : β → Prop} {g : β → β → Prop} (f : α → β) (inv : β → α)
    (left : ∀ x, inv (f x) = x) (right : ∀ y, f (inv y) = y)
    (seed : ∀ i, root i ↔ r (f i)) (step : ∀ i j, edge i j ↔ g (f i) (f j)) :
    May root edge i ↔ May r g (f i) := by
  refine ⟨rename f (fun _ => (seed _).mp) (fun _ _ => (step _ _).mp),fun h => ?_⟩
  have z := rename (root := r) (edge := g) (r := root) (g := edge) inv
    (fun i m => (seed _).mpr (by simpa only [right] using m))
    (fun i j m => (step _ _).mpr (by simpa only [right] using m)) h
  rwa [left] at z
end

variable {a : History} {c d e : Config} {bs : Blocks} {p : Program} {w : World}
  {share : Nat → Prop} {i j : Nat} {f : Nat → List Nat} {v : Value}

def Root (p : Program) (i : Nat) :=
  ∃ c, Trace p.blocks (start p) c ∧ Slot.mk reuse (.ptr i) ∈ c.stack

def Edge (a : History) (i j : Nat) :=
  ∃ k fs, a[i]? = some (k,fs) ∧ Value.ptr j ∈ vals fs

abbrev Exposed (p : Program) (a : History) := May (Root p) (Edge a)

theorem atPrefixSlots (q : Path share bs c e) (stop : e.code = [])
    (ok : SlotsOK share c.stack) (tr : Trace bs c d) : SlotsOK share d.stack := by
  induction q generalizing d with
  | nil =>
    cases tr with
    | nil => exact ok
    | cons r _ => cases r <;> contradiction
  | cons r slots _ ih =>
    cases tr with
    | nil => exact ok
    | cons step tail =>
      cases Option.some.inj ((tickRule r).symm.trans (tickRule step))
      exact ih stop slots tail

theorem minimal (rec : Records share p w a)
    (q : Path share p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩)
    (h : Exposed p a i) : share i := by
  apply least (S := share) _ _ h
  · rintro i ⟨c,tr,mem⟩
    exact atPrefixSlots q rfl (by simp [SlotsOK,start]) tr _ mem rfl _ rfl
  · rintro i j sh ⟨k,fs,hit,m⟩
    obtain ⟨o,_,_,eq,g⟩ := rec _ _ _ hit
    rw [eq] at m
    obtain ⟨x,hx,ptr⟩ := List.mem_map.mp m
    exact g x hx sh j ptr


theorem records (rec : Records share p w a) : Records (Exposed p a) p w a := by
  intro i k fs hit
  obtain ⟨o,get,shape,eq,_⟩ := rec _ _ _ hit
  refine ⟨o,get,shape,eq,fun x m sh j ptr => May.child sh ⟨k,fs,hit,?_⟩⟩
  rw [eq]
  exact List.mem_map.mpr ⟨x,m,ptr⟩

theorem snoc (tr : Trace bs c d) (r : Rule bs d e) : Trace bs c e := by
  induction tr with
  | nil => exact .cons r .nil
  | cons q _ ih => exact .cons q (ih r)

theorem path (q : Trace p.blocks c e) (pre : Trace p.blocks (start p) c) :
    Path (Exposed p a) p.blocks c e := by
  induction q with
  | nil => exact .nil
  | cons r _ ih =>
    have next := snoc pre r
    refine .cons r (fun x m mode i ptr => .seed ⟨_,next,?_⟩) (ih next)
    rwa [← mode,← ptr]

-- The least sharing policy is exact for the original two obligations.
theorem characterization (rec : Records share p w a)
    (q : Path share p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩) :
    Exposed p a i ↔ ∀ S, Records S p w a →
      Path S p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩ → S i :=
  ⟨fun m _ h r => minimal h r m,fun h => h _ (records rec) (path q.trace .nil)⟩

-- If two stack parts can both reach a private box, the same linear
-- ticket occurs twice. The parts may be arbitrarily nested values.
theorem separate {past xs ys} (law : Law share a f)
    (b : Balance share f c past) (ok : Valid c) (pre : c.history <+: a)
    (eq : c.stack = xs ++ ys)
    (l : ReadsAt c.history xs i) (r : ReadsAt c.history ys i) : share i := by
  apply Classical.byContradiction
  intro priv
  have sub : Law share c.history f :=
    ⟨law.shared,fun _ _ _ h => law.unfoldAt _ _ _ (Flow.atPrefix pre h)⟩
  have low := ok.2
  rw [eq] at low
  obtain ⟨lx,ly⟩ := belowAppend.mp low
  have x := carried sub l priv (fun _ => Live.below ok.1 lx)
  have y := carried sub r priv (fun _ => Live.below ok.1 ly)
  have nd := (List.nodup_append.mp (unique b)).2.1
  rw [eq,Flow.heldAppend] at nd
  exact (List.nodup_append.mp nd).2.2 _ x _ y rfl

-- No continuation, including aliases inside closures, can read the
-- consumed identity at any later state. No second spend is possible.
theorem after {past} (law : Law share e.history f)
    (q : Path share bs c e) (slots : SlotsOK share c.stack)
    (b : Balance share f c past) (ok : Valid c) (used : i ∈ past)
    (stop : e.code = []) (tr : Trace bs c d) :
    ¬Visible d i ∧ i ∉ spend share f d := by
  induction q generalizing past d with
  | nil =>
    cases tr with
    | nil => exact ⟨dead b law ok (List.prefix_refl _) used,by simp [spend,stop]⟩
    | cons r _ => cases r <;> contradiction
  | cons r valid rest ih =>
    have post := balanceStep law r slots rest.grows b
    cases tr with
    | nil =>
      have no := dead b law ok (Path.cons r valid rest).grows used
      have nd := (List.nodup_append.mp (unique post)).1
      exact ⟨no,fun again => (List.nodup_append.mp nd).2.2 _ used _ again rfl⟩
    | cons step tail =>
      cases Option.some.inj ((tickRule r).symm.trans (tickRule step))
      exact ih law valid post (preserve r ok) (List.mem_append.mpr (.inl used)) stop tail


-- Recover the suffix and its balance at *any* intermediate state of
-- the checked derivation, without re-evaluating the term.
theorem suffix (q : Path share bs c e) (stop : e.code = [])
    (law : Law share e.history f) (ok : Valid c) (slots : SlotsOK share c.stack)
    {past} (b : Balance share f c past) (tr : Trace bs c d) :
    Path share bs d e ∧ Valid d ∧ SlotsOK share d.stack ∧ ∃ used, Balance share f d used := by
  induction q generalizing past d with
  | nil =>
    cases tr with
    | nil => exact ⟨.nil,ok,slots,_,b⟩
    | cons r _ => cases r <;> contradiction
  | cons r valid rest ih =>
    cases tr with
    | nil => exact ⟨.cons r valid rest,ok,slots,_,b⟩
    | cons step tail =>
      cases Option.some.inj ((tickRule r).symm.trans (tickRule step))
      exact ih stop law (preserve r ok) valid (balanceStep law r slots rest.grows b) tail

def Discipline (p : Program) (a : History) (f : Nat → List Nat) :=
  ∀ c, Trace p.blocks (start p) c →
    (∀ xs ys i, c.stack = xs ++ ys → ReadsAt c.history xs i →
      ReadsAt c.history ys i → Exposed p a i) ∧
    ∀ d i, Rule p.blocks c d → i ∈ spend (Exposed p a) f c →
      ∀ future, Trace p.blocks d future →
        ¬ Visible future i ∧ i ∉ spend (Exposed p a) f future

theorem checked {d t ty r} (gen : Prepared d t ty r) :
    let p := r.lower.program
    ∃ a v world terms τ f, TypedWorld d.fams.sig world terms τ ∧
      Records (Exposed p a) p world a ∧
      Path (Exposed p a) p.blocks (start p) ⟨a,[⟨linear,v⟩],[]⟩ ∧
      (∀ i, Exposed p a i → shareAt d.fams.sig τ i) ∧
      Law (Exposed p a) a f ∧ Discipline p a f := by
  obtain ⟨a,v,_,_,_,_,_,_,_,_,_,tr,world,terms,τ,typed,rec,q⟩ := Arena.checkedFrom gen
  have ok : Valid (start r.lower.program) := by simp [Valid,start,Ordered,Below,vals]
  obtain ⟨f,law⟩ := derive (invariant tr ok).1 (records rec)
  have full := path (a := a) (p := r.lower.program) tr .nil
  refine ⟨a,v,world,terms,τ,f,typed,records rec,full,fun _ => minimal rec q,law,?_⟩
  intro c tr0
  obtain ⟨tail,valid,slots,past,b⟩ := suffix (past := []) full rfl law ok
    (by simp [SlotsOK]) (by simp [Balance,issued,held,vals]) tr0
  refine ⟨fun _ _ _ => separate law b valid tail.grows,?_⟩
  intro d i step used future later
  have running : c.code ≠ [] := by cases step <;> simp
  cases tail with
  | nil => exact (running rfl).elim
  | cons first next rest =>
    cases Option.some.inj ((tickRule first).symm.trans (tickRule step))
    exact after law rest next (balanceStep law first slots rest.grows b)
      (preserve first valid) (List.mem_append.mpr (.inr used)) rfl later


variable {s : Store} {h : Owner.Memory} {l : Owner.Tickets}

-- The actual generation and the authority to release it change together.
theorem freeOne (ord : Sorted s.next s.rows) (track : Owner.Tracks s h l)
    (mem : Has s i) :
    ∃ g, l i = some g ∧ (h i).gen = g ∧
      Owner.Tracks (Live.release s i) (Research.Ownership.free h i)
        (Research.Ownership.put l i none) ∧
      (Research.Ownership.free h i i).gen = g+1 ∧
      Research.Ownership.put l i none i = none := by
  obtain ⟨g,ticket⟩ := (track.2 i).mp mem
  have gen := (Research.Ownership.current track.1 ticket).1
  exact ⟨g,ticket,gen,Owner.releaseAt track mem (fun _ => hasAfter ord),
    by simp [Research.Ownership.free,Research.Ownership.put,gen],
    by simp [Research.Ownership.put]⟩

-- An arbitrary region can include shared data and need not be a suffix.
-- Its members are supplied, not discovered by a runtime marking pass.
theorem region (ids : List Nat) (cov : Sound c s) :
    Sound c (ids.foldl Live.release s) ↔ ∀ i ∈ ids, ¬ Visible c i := by
  have keep : ∀ (ls : List Nat) (t : Store), Sorted t.next t.rows →
      ∀ i, Has (ls.foldl Live.release t) i ↔ i ∉ ls ∧ Has t i := by
    intro ls
    induction ls with
    | nil => simp
    | cons j js ih =>
      intro t sorted i
      rw [List.foldl_cons,ih _ (removeSorted sorted j),hasAfter sorted]
      simp [and_assoc,and_left_comm]
  constructor
  · intro ok i mem read
    obtain ⟨x,z,_⟩ := (exactGuard ok).lookup i read
    exact ((keep ids s (exactGuard cov).sorted i).mp ⟨x,z⟩).1 mem
  · induction ids generalizing s with
    | nil => exact fun _ => cov
    | cons i ids ih =>
      intro no
      exact ih ((releaseIff cov).mpr (no i (by simp))) (fun j m => no j (by simp [m]))

theorem lifetime (cov : Sound c s) (lt : i < c.history.length)
    (deadNow : ¬ Visible c i) (tr : Trace bs c d) : ¬ Visible d i := by
  have aux : ∀ {x y : Config} {t : Store}, Trace bs x y → Sound x t →
      i < t.next → ¬Has t i → ¬ Visible y i := by
    intro x y t steps
    induction steps generalizing t with
    | nil =>
      intro ok _ absent read
      obtain ⟨_,z,_⟩ := (exactGuard ok).lookup i read
      exact absent ⟨_,z⟩
    | cons r _ ih =>
      intro ok old absent
      obtain ⟨u,change,_,post⟩ := Live.advance r ok
      rcases change with rfl|⟨x,rfl⟩
      · exact ih post old absent
      · apply ih post (Nat.lt_succ_of_lt old)
        simpa [Has,push,Pop.get,Nat.ne_of_gt old] using absent
  exact aux tr ((releaseIff cov).mpr deadNow)
    (by simpa [Live.release,(exactGuard cov).size] using lt)
    (by simp [hasAfter (exactGuard cov).sorted])


-- The same concrete set of row deletions consumes each ticket once.
def returnCells (ids : List Nat) (h : Owner.Memory) := ids.foldl Research.Ownership.free h
def returnRights (ids : List Nat) (l : Owner.Tickets) :=
  ids.foldl (fun a i => Research.Ownership.put a i none) l

theorem freeRegion {ids : List Nat} (cov : Sound c s) (track : Owner.Tracks s h l)
    (distinct : ids.Nodup) (live : ∀ i ∈ ids, Has s i)
    (finished : ∀ i ∈ ids, ¬ Visible c i) :
    Sound c (ids.foldl Live.release s) ∧
    Owner.Tracks (ids.foldl Live.release s) (returnCells ids h) (returnRights ids l) ∧
    ∀ i ∈ ids, ∀ d, Trace bs c d → ¬Visible d i := by
  refine ⟨(region ids cov).mpr finished,?_,?_⟩
  · induction ids generalizing s h l with
    | nil => exact track
    | cons i ids ih =>
      have ord := (exactGuard cov).sorted
      obtain ⟨_,_,_,next,_⟩ := freeOne ord track (live i (by simp))
      obtain ⟨notin,nd⟩ := List.nodup_cons.mp distinct
      apply ih ((releaseIff cov).mpr (finished i (by simp))) next nd
      · intro j m
        exact (hasAfter ord).mpr ⟨by rintro rfl; contradiction,live j (by simp [m])⟩
      · exact fun j m => finished j (by simp [m])
  · intro i m d tr
    obtain ⟨_,hit⟩ := live i m
    have g := exactGuard cov
    exact lifetime cov (g.size ▸ g.sorted.bound hit) (finished i m) tr

#print axioms invariantNames
#print axioms characterization
#print axioms checked
#print axioms freeOne
#print axioms freeRegion
end Arena.Uniqueness
