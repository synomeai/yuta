import Lifetime

/-! Interpret the existing context equations as physical ownership splits. -/
namespace Arena.Partition
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Pop Arena.Flow Arena.Live
open scoped Classical
open Research.Ownership (Join active noneHeld)
open Arena.Conserve (due rights)
variable {share : Nat → Prop} {f : Nat → List Nat} {c d e : Config}
  {a : History} {s t : Store} {past : List Nat} {i : Nat} {h : Owner.Memory}
  {L : Owner.Tickets} {xs ys : List Nat}

-- Restriction of the one current-generation ledger, never a second owner.
noncomputable def pick (L : Owner.Tickets) (ids : List Nat) : Owner.Tickets :=
  fun i => if i ∈ ids then L i else none

theorem split {zs : List Nat} (nd : zs.Nodup) (p : zs.Perm (xs ++ ys)) :
    Join (pick L xs) (pick L ys) (pick L zs) := by
  intro i
  have dis := (List.nodup_append.mp (p.nodup_iff.mp nd)).2.2
  by_cases m : i ∈ xs
  · have no : i ∉ ys := fun h => dis i m i h rfl
    exact .inr (by simp [pick,p.mem_iff,m,no])
  · exact .inl (by simp [pick,p.mem_iff,m])

-- A physical address p decodes to logical cell key p. Arbitrary
-- permutations work, including reversals or interleaved placement.
theorem relocate {X Y : Owner.Tickets} (key : Nat → Nat) (j : Join X Y L) :
    Join (X ∘ key) (Y ∘ key) (L ∘ key) := fun p => j (key p)

-- Restrict the existing ledger using just the bill. No slot mask,
-- program, or additional ownership certificate is an input to this split.
theorem byUsage {r : Rho} (u : Uses) (nd : (rights f r).Nodup) :
    Join (pick L (due f u r)) (pick L (rights f (Conserve.residual u r)))
      (pick L (rights f r)) :=
  split nd (Conserve.budget f u r).symm

theorem context {sig b g σ r u v l m}
    (left : Mask u l) (right : Mask v m)
    (q : Stock sig b g σ r (plus u v) (fun i => l i || m i))
    (nd : (rights f r).Nodup) :
    let total := due f (plus u v) r
    Join (pick L total) (pick L (rights f (burn m (burn l r)))) (pick L (rights f r)) ∧
    Join (pick L (due f u r)) (pick L (due f v (burn l r))) (pick L total) := by
  have all := Conserve.budget f (plus u v) r
  rw [← burn_or,Conserve.burn_eq (fun i => (left i).add (right i)) q]
  exact ⟨byUsage _ nd,split (List.nodup_append.mp (all.nodup_iff.mpr nd)).1
    (Conserve.plusDue left right q)⟩

theorem loan (u : Uses) (r : Rho) :
    pick L (due f (times reuse.weight u) r) = noneHeld := by
  funext i
  simp [Conserve.reuseDue,pick,noneHeld]

-- No outstanding physical row for a private right already spent.
def Exact (share : Nat → Prop) (f : Nat → List Nat) (c : Config) (s : Store)
    (past : List Nat) :=
  Balance share f c past ∧ ∀ i ∈ past, ¬Has s i

theorem privateIff (q : Exact share f c s past) (law : Law share a f)
    (valid : Valid c) (pre : c.history <+: a) (ok : Sound c s) :
    i ∈ held f c.stack ↔ Has s i ∧ ¬share i := by
  constructor
  · intro m
    obtain ⟨x,get,_⟩ := (exactGuard ok).lookup _ (Flow.visible law valid pre m)
    have issuedAt := q.1.mem_iff.mp (List.mem_append.mpr (.inr m))
    exact ⟨⟨_,get⟩,of_decide_eq_true (List.mem_filter.mp issuedAt).2⟩
  · rintro ⟨⟨x,get⟩,priv⟩
    have lt := (exactGuard ok).sorted.bound get
    rw [(exactGuard ok).size] at lt
    have mem : i ∈ issued share c.history.length := by simp [issued,lt,priv]
    exact (List.mem_append.mp (q.1.mem_iff.mpr mem)).resolve_left
      (fun m => q.2 i m ⟨_,get⟩)


noncomputable def common (share : Nat → Prop) (L : Owner.Tickets) : Owner.Tickets :=
  fun i => if share i then L i else none

-- No physical holes or surplus *private* rows, even across a call.
structure Parts (share : Nat → Prop) (f : Nat → List Nat) (c : Config)
    (s : Store) : Prop where
  unique : (held f c.stack).Nodup
  exactRows : ∀ i, i ∈ held f c.stack ↔ Has s i ∧ ¬share i
  privateLive : ∀ i, ¬share i → (Has s i ↔ Visible c i)
  cover : ∀ {h L}, Owner.Tracks s h L →
    Join (pick L (held f c.stack)) (common share L) (active h)

theorem parts (q : Exact share f c s past) (law : Law share a f)
    (valid : Valid c) (pre : c.history <+: a) (ok : Sound c s) :
    Parts share f c s := by
  have eq := fun i => privateIff (i := i) q law valid pre ok
  refine ⟨(List.nodup_append.mp (Flow.unique q.1)).2.1,eq,?_,?_⟩
  · intro i priv
    constructor
    · exact fun has => Flow.visible law valid pre ((eq i).mpr ⟨has,priv⟩)
    · intro read
      obtain ⟨_,get,_⟩ := (exactGuard ok).lookup i read
      exact ⟨_,get⟩
  intro h l track i
  rw [← Owner.same track]
  by_cases sh : share i
  · exact .inl (by simp [pick,common,eq,sh])
  · refine .inr ⟨by simp [common,sh],?_⟩
    cases e : l i with
    | none => simp [pick,e]
    | some g => simp [pick,eq,sh,(track.2 i).mpr ⟨_,e⟩,e]

theorem frame {left right : Stack} (p : Parts share f c s)
    (stack : c.stack = left ++ right) :
    Join (pick L (held f left)) (pick L (held f right)) (pick L (held f c.stack)) :=
  split p.unique (by simp [stack,held,vals])

-- The condition on the input ledger is supplied by the running machine.
theorem input {r : Rho} {rest : Stack} (p : Parts share f c s)
    (stack : c.stack = r.filterMap id ++ rest) :
    (rights f r).Nodup := by
  have nd := p.unique
  rw [stack] at nd
  have pair : (rights f r ++ held f rest).Nodup := by
    simpa [rights,held,vals] using nd
  exact (List.nodup_append.mp pair).1

-- Direct interpretation of two typing derivations under one substitution.
theorem typed {sig b g σ r u v col t tr t' tr' rest}
    (left : Paid col g t tr u) (right : Paid col g t' tr' v)
    (q : Stock sig b g σ r (plus u v) (fun i => tr.reads i || tr'.reads i))
    (p : Parts (shareAt sig b.ty) f c s) (stack : c.stack = r.filterMap id ++ rest)
    (track : Owner.Tracks s h L) :
    Join (pick L (held f c.stack)) (common (shareAt sig b.ty) L) (active h) ∧
    Join (pick L (rights f r)) (pick L (held f rest)) (pick L (held f c.stack)) ∧
    Join (pick L (due f (plus u v) r)) (pick L (rights f (burn tr'.reads (burn tr.reads r))))
      (pick L (rights f r)) ∧
    Join (pick L (due f u r)) (pick L (due f v (burn tr.reads r)))
      (pick L (due f (plus u v) r)) :=
  ⟨p.cover track,frame p stack,
    context left.tracks right.tracks q (input p stack)⟩


-- Caller and result own disjoint regions. Any intersection of their
-- readable supports is backed by just one ticket in the shared region.
theorem overlap {left right : Stack} (p : Parts share f c s)
    (stack : c.stack = left ++ right) (law : Law share a f)
    (valid : Valid c) (pre : c.history <+: a) (ok : Sound c s)
    (track : Owner.Tracks s h L)
    (x : Flow.ReadsAt c.history left i) (y : Flow.ReadsAt c.history right i) :
    pick L (held f left) i = none ∧ pick L (held f right) i = none ∧
      common share L i = some (h i).gen := by
  have both : Flow.ReadsAt c.history c.stack i :=
    stack.symm ▸ Lifetime.readsAppend.mpr (.inl x : _ ∨ Flow.ReadsAt c.history right i)
  have low := valid.2
  rw [stack] at low
  obtain ⟨lx,ly⟩ := belowAppend.mp low
  have sub : Law share c.history f :=
    ⟨law.shared,fun _ _ _ hit => law.unfoldAt _ _ _ (Flow.atPrefix pre hit)⟩
  have sh : share i := by
    apply Classical.byContradiction
    intro priv
    have leftOwn := carried sub x priv (fun _ => Live.below valid.1 lx)
    have rightOwn := carried sub y priv (fun _ => Live.below valid.1 ly)
    have nd := p.unique
    rw [stack] at nd
    have pair : (held f left ++ held f right).Nodup := by simpa [held,vals] using nd
    exact (List.nodup_append.mp pair).2.2 i leftOwn i rightOwn rfl
  have miss : i ∉ held f c.stack := fun mem => ((p.exactRows i).mp mem).2 sh
  rw [stack] at miss
  have no : i ∉ held f left ++ held f right := by simpa [held,vals] using miss
  obtain ⟨_,hit,_⟩ := (exactGuard ok).lookup i both
  obtain ⟨g,z⟩ := (track.2 i).mp ⟨_,hit⟩
  rw [Owner.same track] at z
  unfold Research.Ownership.active at z
  cases hv : (h i).value <;> simp [hv] at z
  simp [pick,common,sh,Owner.same track,Research.Ownership.active,hv,
    (not_or.mp (mt List.mem_append.mpr no)).1,(not_or.mp (mt List.mem_append.mpr no)).2]


-- Reindex a heap by any address permutation. Surjectivity suffices to
-- reflect validity. The concrete layout below also has a left inverse.
theorem placement {X Y : Owner.Tickets} (key inv : Nat → Nat)
    (round : ∀ i, key (inv i) = i) :
    Research.Ownership.Valid (h ∘ key) (X ∘ key) (Y ∘ key) ↔
      Research.Ownership.Valid h X Y := by
  constructor
  · intro q i
    have atP := q (inv i)
    simpa [Function.comp,active,round] using atP
  · intro q p
    exact q (key p)

-- Decompose one ledger into any chosen subcontext and its entire frame.
noncomputable def outside (L : Owner.Tickets) (ids : List Nat) : Owner.Tickets :=
  fun i => if i ∈ ids then none else L i

theorem selected (track : Owner.Tracks s h L) (ids : List Nat) :
    Research.Ownership.Valid h (pick L ids) (outside L ids) := by
  intro i
  rw [← Owner.same track]
  by_cases m : i ∈ ids
  · exact .inr (by simp [pick,outside,m])
  · exact .inl (by simp [pick,outside,m])

-- Ledger lemma for discarding the chosen context, not permission to
-- destroy an operand still in use. RegionRun only spends actual actions.
-- The frame (including every loan) is unchanged throughout.
theorem retireAll {X F : Owner.Tickets}
    (ok : Research.Ownership.Valid h X F) (nd : xs.Nodup)
    (owns : ∀ p, p ∈ xs ↔ ∃ g, X p = some g) :
    Research.Ownership.Valid (Uniqueness.returnCells xs h) noneHeld F := by
  induction xs generalizing h X with
  | nil =>
    have z : X = noneHeld := by
      funext p
      cases e : X p with
      | none => rfl
      | some g => exact False.elim (List.not_mem_nil ((owns p).mpr ⟨g,e⟩))
    exact z ▸ ok
  | cons p ps ih =>
    obtain ⟨g,hg⟩ := (owns p).mp (by simp)
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    apply ih (Research.Ownership.release ok hg) rest
    intro j
    by_cases eq : j = p
    · simp [eq,Research.Ownership.put,no]
    · simpa [Research.Ownership.put,eq] using owns j

theorem destroy {left right : Stack} (p : Parts share f c s)
    (stack : c.stack = left ++ right) (track : Owner.Tracks s h L)
    (addr key : Nat → Nat) (rev : ∀ i, key (addr i) = i) (back : ∀ j, addr (key j) = j)
    (order : xs.Perm ((held f left).map addr)) :
    let localIds := held f left
    Research.Ownership.Valid (Uniqueness.returnCells xs (h ∘ key))
      noneHeld (outside L localIds ∘ key) ∧
    (∀ i ∈ held f right, outside L localIds i = L i) ∧
    (∀ i, share i → outside L localIds i = L i) := by
  have eq : held f c.stack = held f left ++ held f right := by simp [stack,held,vals]
  have nd := p.unique
  rw [eq] at nd
  obtain ⟨uniq,_,dis⟩ := List.nodup_append.mp nd
  have has (i) (m : i ∈ held f left) :=
    (p.exactRows i).mp (eq.symm ▸ List.mem_append.mpr (.inl m))
  refine ⟨?_,?_,?_⟩
  · apply retireAll ((placement key addr rev).mpr (selected track (held f left)))
    · exact order.nodup_iff.mpr (uniq.map addr (fun i j ne e => ne (by simpa [rev] using congrArg key e)))
    · intro j
      rw [order.mem_iff,List.mem_map]
      constructor
      · rintro ⟨i,m,rfl⟩
        simpa [Function.comp,rev,pick,m] using (track.2 i).mp (has i m).1
      · rintro ⟨g,e⟩
        refine ⟨key j,?_,back j⟩
        by_cases m : key j ∈ held f left
        · exact m
        · simp [Function.comp,pick,m] at e
  · intro i m
    have no : i ∉ held f left := fun z => dis i z i m rfl
    simp [outside,no]
  · intro i sh
    have no : i ∉ held f left := fun z => (has i z).2 sh
    simp [outside,no]

#print axioms byUsage
#print axioms typed
#print axioms overlap
#print axioms placement
#print axioms destroy
end Arena.Partition
