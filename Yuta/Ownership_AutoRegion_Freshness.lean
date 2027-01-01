import Yuta.Ownership_AutoRegion_Inference

namespace AutoRegion.Infer
open Surface.Machine
variable {a b c : Work}

-- The *actual* takeWhile in scan records exactly the newly allocated prefix,
-- including sites of nested calls but excluding holes reserved for switches.
theorem Grows.delta (g : Grows a b) :
    b.sites = since b a.next ++ a.sites ∧ within a.next (b.next+1) (since b a.next) := by
  obtain ⟨xs,e,gt⟩ := g.added
  have stop : a.sites.takeWhile (· > a.next) = [] := by
    cases h : a.sites with
    | nil => rfl
    | cons x xs =>
      have le := a.bounded x (by simp [h])
      simp [List.takeWhile, Nat.not_lt.mpr le]
  have eq : since b a.next = xs := by
    unfold since
    rw [e,List.takeWhile_append_of_pos (by simpa using gt),stop,List.append_nil]
  rw [eq]
  exact ⟨e, fun i m => ⟨gt i m, Nat.lt_succ_of_le (b.bounded i (by simp [e,m]))⟩⟩

theorem Grows.separate (ab : Grows a b) (bc : Grows b c) :
    ∀ i ∈ since b a.next, ∀ j ∈ since c b.next, i < j := by
  intro i hi j hj
  exact Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (ab.delta.2 i hi).2) (bc.delta.2 j hj).1

theorem Summary.distinct (s : Summary) : s.sites.Nodup :=
  s.increasing.imp fun h => Nat.ne_of_lt h

theorem freshStep (w : Work) (alloc : Bool) :
    (fresh alloc).run w = .ok (w.next+1,⟨advance w alloc, advanceGrows w alloc⟩) ∧
    w.next+1 ∉ w.sites := by
  exact ⟨rfl, fun h => Nat.not_succ_le_self _ (w.bounded _ h)⟩

theorem scanFresh {table params fuel env top code v} {out : {w : Work // Grows a w}}
    (_run : (scan table params fuel env top code).run a = .ok (v,out)) :
    a.next ≤ out.val.next ∧
    out.val.sites = since out.val a.next ++ a.sites ∧
    within a.next (out.val.next+1) (since out.val a.next) :=
  ⟨out.property.le,out.property.delta⟩

-- A literal allocates its own box *after* the fields, even if a field
-- performs further calls. No assumption on the environment or branch sizes.
def Rooted (x : M Val) :=
  ∀ (w : Work) v (endState : {z : Work // Grows w z}),
    x.run w = .ok (v,endState) →
    v.roots = [endState.val.next] ∧ w.next < endState.val.next ∧
      endState.val.next ∈ endState.val.sites

theorem makeRooted (fields : List Val) : Rooted (make fields) := by
  intro w v z e
  change Except.ok (_,⟨advance w true,_⟩) = Except.ok (v,z) at e
  cases e
  exact ⟨rfl,Nat.lt_succ_self _,List.mem_cons_self⟩

theorem thenRooted {α} (x : M α) {k : α → M Val} (last : ∀ v, Rooted (k v)) :
    Rooted (x >>= k) := by
  intro w v z e
  change (do
    let (p,u) ← x.run w
    let (q,b) ← (k p).run u.val
    pure (q,(⟨b.val,u.property.trans b.property⟩ : {z : Work // Grows w z}))) = .ok (v,z) at e
  cases h : x.run w with
  | error msg => rw [h] at e; contradiction
  | ok pair =>
    obtain ⟨p,u⟩ := pair
    rw [h] at e
    change ((k p).run u.val >>= fun b =>
      pure (b.1,(⟨b.2.val,u.property.trans b.2.property⟩ : {z : Work // Grows w z}))) = .ok (v,z) at e
    cases h' : (k p).run u.val with
    | error msg => rw [h'] at e; contradiction
    | ok pair =>
      obtain ⟨q,b⟩ := pair
      rw [h'] at e
      cases e
      obtain ⟨root,lt,mem⟩ := last p _ _ _ h'
      exact ⟨root,Nat.lt_of_le_of_lt u.property.le lt,mem⟩

theorem literalFresh (table params fuel env top code) (direct : literal code = true) :
    Rooted (scan table params fuel env top code) := by
  cases fuel with
  | zero => intro w v z e; contradiction
  | succ n =>
    cases code <;> simp only [literal] at direct <;> try contradiction
    · rw [scan]; exact thenRooted _ makeRooted
    · rw [scan]; exact thenRooted _ fun _ => thenRooted _ fun _ => makeRooted _

-- The base can precede earlier arguments. The final state can follow later
-- ones. The call itself uses finish.next + 1.
theorem literalRange {table params fuel env top code v}
    {out : {w : Work // Grows b w}} (direct : literal code = true)
    (run : (scan table params fuel env top code).run b = .ok (v,out))
    (earlier : Grows a b) (later : Grows out.val c) :
    ∃ dst, v.roots = [dst] ∧ dst ∈ since out.val b.next ∧ a.next < dst ∧ dst < c.next+1 := by
  obtain ⟨root,lt,m⟩ := literalFresh _ _ _ _ _ _ direct _ _ _ run
  refine ⟨_,root,?_,Nat.lt_of_le_of_lt earlier.le lt,Nat.lt_succ_of_le later.le⟩
  rw [out.property.delta.1] at m
  exact (List.mem_append.mp m).resolve_right fun old => Nat.not_le_of_lt lt (b.bounded _ old)

#print axioms literalRange

#print axioms scanFresh
#print axioms Grows.separate
#print axioms Summary.distinct
end AutoRegion.Infer
