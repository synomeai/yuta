import Schedule
import Owned

/-! Lift the argument permutations to the physical generation ledger.
Only incoming rights are fixed. Fresh allocations may differ. -/
namespace Fused.Owned
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Schedule
open Arena.Conserve (due rights)
open Arena.Partition (pick)
variable {f : Nat → List Nat} {r : Rho} {u : Uses} {l m : Yuta.Memory.ReadsAt}

-- No sequential burn in either side of the conclusion.
theorem scheduled {D : Fams} {b : Book} {σ : UK3.Sub} {g : Ctx}
    {js left right : List Job} {c : Config} {s : Store} {rest : Stack}
    {hist : History} {h : Owner.Memory} {ledger : Owner.Tickets}
    (order : js.Perm (left ++ right))
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (trees js).reads)
    (law : Flow.Law (shareAt D.sig b.ty) hist f)
    (parts : Partition.Parts (shareAt D.sig b.ty) f c s)
    (stack : c.stack = r.filterMap id ++ rest)
    (track : Owner.Tracks s h ledger) :
    let localRights := pick ledger (due f (bill js) r)
    let L := pick ledger (due f (bill left) r)
    let R := pick ledger (due f (bill right) r)
    Research.Ownership.Join (pick ledger (Flow.held f c.stack))
      (Partition.common (shareAt D.sig b.ty) ledger) (Research.Ownership.active h) ∧
    Research.Ownership.Join localRights (pick ledger (rights f (burn (trees js).reads r)))
      (pick ledger (rights f r)) ∧
    Research.Ownership.Join L R localRights ∧ Research.Ownership.Join R L localRights := by
  have typed := assemble all
  have q := (Conserve.ofStock typed.tracks st law.shared).2
  have nd := Partition.input parts stack
  have eq := (independent order all st).2 f
  have j := Partition.split (L := ledger) (List.nodup_append.mp (q.nodup_iff.mpr nd)).1 eq
  exact ⟨parts.cover track,Partition.split nd q.symm,j,j.comm⟩

-- Wiring may permute the live results but cannot change the owned cells.
-- This includes a nonempty caller and arbitrary shared descendants.
theorem rewire {a : History} {ops : List Op} {s : Store} {xs ys : Stack}
    {share : Nat → Prop} (perm : xs.Perm ys)
    (sound : Live.Sound ⟨a,xs,ops⟩ s) (p : Partition.Parts share f ⟨a,xs,ops⟩ s) :
    Live.Sound ⟨a,ys,ops⟩ s ∧ Partition.Parts share f ⟨a,ys,ops⟩ s ∧
    ∀ L, pick L (Flow.held f xs) = pick L (Flow.held f ys) := by
  have same : (Flow.held f xs).Perm (Flow.held f ys) :=
    (perm.map Slot.val).flatMap_right _
  have eq (L) : pick L (Flow.held f xs) = pick L (Flow.held f ys) := by
    funext i
    simp only [pick,same.mem_iff]
  have seen (i) : Flow.ReadsAt a xs i ↔ Flow.ReadsAt a ys i :=
    ⟨Lifetime.widen (fun _ => perm.mem_iff.mp),Lifetime.widen (fun _ => perm.mem_iff.mpr)⟩
  obtain ⟨ord,len,lookup⟩ := Live.iff_reads.mp sound
  refine ⟨Live.iff_reads.mpr ⟨ord,len,fun i read => lookup i ((seen i).mpr read)⟩,
    ⟨same.nodup_iff.mp p.unique,fun i => same.mem_iff.symm.trans (p.exactRows i),
      fun i sh => (p.privateLive i sh).trans (seen i),?_⟩,eq⟩
  intro h L track
  exact eq L ▸ (show Research.Ownership.Join (pick L (Flow.held f xs)) _ _ from p.cover track)

theorem restore {js ks : List Job} (perm : js.Perm ks) :
    ∃ wire : List Value → List Value,
      (∀ σ b vs, Answers σ b ks vs → Answers σ b js (wire vs)) ∧
      ∀ vs rest a ops s share f,
        Live.Sound ⟨a,temps vs ++ rest,ops⟩ s →
        Partition.Parts share f ⟨a,temps vs ++ rest,ops⟩ s →
        Live.Sound ⟨a,temps (wire vs) ++ rest,ops⟩ s ∧
        Partition.Parts share f ⟨a,temps (wire vs) ++ rest,ops⟩ s ∧
        ∀ L, pick L (Flow.held f (temps vs ++ rest)) =
          pick L (Flow.held f (temps (wire vs) ++ rest)) := by
  obtain ⟨wire,move,answers⟩ := wiring perm
  exact ⟨wire,answers,fun vs rest _ _ _ _ _ =>
    rewire (((move vs).symm.map (Slot.mk linear)).append_right rest)⟩

-- The same typed split supports arbitrary address predicates. P may
-- describe a prefix bound or exclude one physical address under a layout.
theorem pendingRoots {c : Config} (P : Nat → Prop) {D : Fams} {b : Book} {σ : UK3.Sub} {r : Rho} {g : Ctx}
    {js done todo : List Job} {outputs caller : Stack}
    (order : js.Perm (done ++ todo)) (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (trees js).reads)
    (stack : c.stack = Lifetime.inputs (trees todo).reads (burn (trees done).reads r)
      ++ (outputs ++ caller))
    : (∀ i, Live.Visible c i → P i) ↔
      (∀ j i, Lifetime.Via c.history b σ (burn (trees done).reads r)
        (trees todo).reads j i → P i) ∧
      (∀ i, Flow.ReadsAt c.history outputs i → P i) ∧
      (∀ i, Flow.ReadsAt c.history caller i → P i) := by
  have l := assemble (js := done) (fun j m => all j (order.mem_iff.mpr (List.mem_append_left _ m)))
  have q := assemble (js := todo) (fun j m => all j (order.mem_iff.mpr (List.mem_append_right _ m)))
  obtain ⟨cost,read⟩ := Schedule.invariant order
  obtain ⟨add,uses⟩ := Schedule.split done todo
  rw [cost,add,read,uses] at st
  have rem := st.second l.tracks q.tracks
  simp only [Live.Visible,stack,Lifetime.readsAppend,Lifetime.roots rem]
  constructor
  · intro h
    exact ⟨fun j i v => h i (.inl ⟨j,v⟩),fun i v => h i (.inr (.inl v)),fun i v => h i (.inr (.inr v))⟩
  · rintro ⟨a,b,c⟩ i (⟨j,h⟩|h|h)
    · exact a j i h
    · exact b i h
    · exact c i h

#print axioms scheduled
#print axioms restore
end Fused.Owned
