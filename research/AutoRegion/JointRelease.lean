import JointUse

namespace AutoRegion.Joint
open Yuta.Term Yuta.Metatheory
open Yuta.Admission
open Surface.Machine (used Value)
open Research.Ownership (Rights Trace free put)
open Authority (erase)
open Authority.Ledger (retire returnAll HoldsAll)
open IssuedMemory (Mem Permits)

variable {h s : Store} {g : List Value} {ps : List Ptr} {u v w : Uses}
  {P : Scope} {m : Mem} {a f : Rights}

-- Specialize the indices at the rule boundary. At runtime only gather
-- the corresponding pointers, skipping unboxed values.
def indices (P : Scope) (v : Uses) :=
  (List.range P.names.length).filter fun i =>
    match P.names[i]? with
    | some (YutaUsage.Mode.pass .linear) => Bridge.support v i
    | _ => false

def gather (is : List Nat) (ps : List Ptr) := is.filterMap fun i => ps[i]?.getD none

theorem index_iff {i : Nat} : i ∈ indices P v ↔ P.names[i]? = some lin ∧ used v i := by
  simp only [indices,List.mem_filter,List.mem_range]
  have test : Bridge.support v i = true ↔ used v i := by simp [Bridge.support,used]
  split
  · rename_i e
    rw [show P.names[i]? = some lin from e]; simp [test,(List.getElem?_eq_some_iff.mp e).choose]
  · rename_i ne
    simp [lin]; exact fun e => (ne e).elim

private theorem selected {z : Nat} :
    z ∈ gather (indices P v) ps ↔ IssuedMemory.Holds P (slots ps) Regions.Ref.slot v z := by
  simp only [gather,List.mem_filterMap,index_iff]
  constructor
  · rintro ⟨i,⟨l,d⟩,e⟩
    exact ⟨i,ref z,l,d,by simp [slots,e],rfl⟩
  · rintro ⟨i,p,l,d,e,rfl⟩
    obtain ⟨j,atJ,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨i,⟨l,d⟩,atJ⟩

-- A list of distinct tickets implements the existing simultaneous return.
theorem dispose {xs : List Nat} (unique : xs.Nodup)
    (own : HoldsAll a (fun z => z ∈ xs)) :
    Trace m a (retire m (fun z => z ∈ xs)) (returnAll a (fun z => z ∈ xs)) := by
  induction xs generalizing a m with
  | nil =>
    have x : retire m (fun z => z ∈ ([] : List Nat)) = m := by funext i; simp [retire]
    have y : returnAll a (fun z => z ∈ ([] : List Nat)) = a := by funext i; simp [returnAll]
    rw [x,y]; exact .done
  | cons z xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨k,t⟩ := own z (by simp)
    have rest : HoldsAll (put a z none) (fun j => j ∈ xs) := by
      intro j mem
      have diff : j ≠ z := by rintro rfl; contradiction
      simpa [put,diff] using own j (List.mem_cons_of_mem z mem)
    have x : retire m (fun i => i ∈ z::xs) = retire (free m z) (fun i => i ∈ xs) := by
      funext i
      by_cases eq : i = z <;> simp [retire,free,put,eq,ne]
    have y : returnAll a (fun i => i ∈ z::xs) = returnAll (put a z none) (fun i => i ∈ xs) := by
      funext i
      by_cases eq : i = z <;> simp [returnAll,put,eq,ne]
    rw [x,y]
    exact .more (.dispose t) (ih nd rest)

-- The address list is the whole runtime output. The graph after release
-- is sparse. Bytes at released offsets may be left untouched until reuse.
structure Released (P : Scope) (ps : List Ptr) (w : Uses) (h : Store) (m : Mem)
    (a f : Rights) (xs : List Nat) : Prop where
  unique : xs.Nodup
  bound : ∀ z ∈ xs, z < h.size
  closed : Authority.Closed (graph h) (fun p => p.slot ∈ xs)
  trace : Trace m a (retire m (· ∈ xs)) (returnAll a (· ∈ xs))
  fit : IssuedMemory.Fits P (slots ps) Regions.Ref.slot w
    (erase (graph h) (fun p => p.slot ∈ xs)) (retire m (· ∈ xs)) (returnAll a (· ∈ xs)) f

variable {xs : List Nat}

theorem preservesOutside (closed : Authority.Closed (graph h) (fun p => p.slot ∈ xs))
    (same : ∀ j : Nat, j ∉ xs → s[j]? = h[j]?) :
    Preserves h s (fun p => ∀ z, p = some z → z ∉ xs) := by
  intro j b load keep
  refine ⟨(same j (keep j rfl)).trans load,?_⟩
  rintro _ mem z rfl
  exact closed (ref j) (payload j b) (by simp [graph,Cells.graph,load]) (keep j rfl) (ref z)
    (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)

theorem Released.keep (r : Released P ps w h m a f xs) (env : RepOn h g ps w)
    (same : ∀ j : Nat, j ∉ xs → s[j]? = h[j]?) : RepOn s g ps w := by
  apply env.move (live := fun p => ∀ z, p = some z → z ∉ xs) (preservesOutside r.closed same)
  intro j d z e hit
  obtain ⟨_,load⟩ := r.fit.live j (ref z) d (by simp [slots,e])
  simp [erase,hit] at load

theorem releaseSplit (fit : Layout P ps u h m a f) (part : u = plus v w)
    (last : ∀ i, P.names[i]? = some lin → Last u i) :
    Released P ps w h m a f (gather (indices P v) ps) := by
  let xs := gather (indices P v) ps
  let gone := fun p : Regions.Ref => p.slot ∈ xs
  have left {i} (d : used v i) : used u i := part.symm ▸ d.left (v := w)
  have right {i} (d : used w i) : used u i := part.symm ▸ d.right (u := v)
  have mine {z} (hit : z ∈ xs) : IssuedMemory.Holds P (slots ps) Regions.Ref.slot u z := by
    obtain ⟨i,p,l,d,e,k⟩ := selected.mp hit
    exact ⟨i,p,l,left d,e,k⟩
  have edge {p n q} (read : graph h p = some n) (mem : q ∈ n.edges) : ¬ gone q :=
    fun hit => fit.fields p n read q mem (mine hit)
  have slot {j q} (d : used w j) (e : slots ps j = some q) : ¬ gone q := by
    intro hit
    obtain ⟨i,p,l,b,k,eq⟩ := selected.mp hit
    have same := fit.privateRoot i p l (left b) k j q (right d) e eq.symm
    subst j
    exact d (last i l _ _ part b).2
  have nd : xs.Nodup := by
    have uniq : (indices P v).Nodup := List.Pairwise.filter _ List.nodup_range
    apply List.pairwise_filterMap.mpr
    apply List.Pairwise.imp_of_mem _ uniq
    intro i j mi mj ne z ei y ej eq
    subst y
    obtain ⟨l,d⟩ := index_iff.mp mi
    exact ne (fit.privateRoot i (ref z) l (left d) (by simp [slots,ei]) j (ref z)
      (left (index_iff.mp mj).2) (by simp [slots,ej]) rfl).symm
  have tr : Trace m a (retire m (· ∈ xs)) (returnAll a (· ∈ xs)) :=
    dispose nd fun z d => (fit.assigned z).mpr (mine d)
  have closed : Authority.Closed (graph h) gone := fun _ _ load _ _ mem => edge load mem
  have outside {p n} (read : erase (graph h) gone p = some n) :
      ¬ gone p ∧ graph h p = some n := by
    by_cases e : gone p
    · simp [erase,e] at read
    · exact ⟨e,(Authority.erasedOutside p e).symm.trans read⟩
  refine ⟨nd,?_,closed,tr,⟨(Research.Ownership.traceValid tr fit.valid).1,?_,
    (Authority.okIff fit.ok).mpr closed,?_,?_,?_,?_⟩⟩
  · intro z hit
    obtain ⟨i,p,_,d,e,rfl⟩ := mine hit
    obtain ⟨_,read⟩ := fit.live i p d e
    unfold Cells.graph at read
    split at read <;> try contradiction
    obtain ⟨_,eq,_⟩ := Option.map_eq_some_iff.mp read
    exact (Array.getElem?_eq_some_iff.mp eq).choose
  · intro z
    change (∃ k, returnAll a (· ∈ xs) z = some k) ↔ _
    by_cases yes : z ∈ xs
    · simp only [returnAll,ite_eq_left yes]
      constructor
      · rintro ⟨_,e⟩; contradiction
      · rintro ⟨i,p,l,d,e,rfl⟩
        exact (slot d e yes).elim
    · simp only [returnAll,ite_eq_right yes]
      rw [fit.assigned z]
      constructor
      · rintro ⟨i,p,l,d,e,rfl⟩
        have no : ¬ used v i := fun b => yes (selected.mpr ⟨i,p,l,b,e,rfl⟩)
        have zero : (v i).get 1 = 0 := Classical.byContradiction no
        exact ⟨i,p,l,fun q => d (by rw [part]; change (v i).get 1 + (w i).get 1 = 0; rw [zero,q]; rfl),e,rfl⟩
      · rintro ⟨i,p,l,d,e,k⟩
        exact ⟨i,p,l,right d,e,k⟩
  · intro p n read
    obtain ⟨ne,old⟩ := outside read
    change (retire m (· ∈ xs) p.slot).value = some n.value
    rw [retire,ite_eq_right (show p.slot ∉ xs from ne)]
    exact fit.stored p n old
  · intro i p d e
    obtain ⟨n,load⟩ := fit.live i p (right d) e
    exact ⟨n,(Authority.erasedOutside p (slot d e)).trans load⟩
  · exact fun i p l d e j q b => fit.privateRoot i p l (right d) e j q (right b)
  · rintro p n read q mem ⟨i,b,l,d,e,k⟩
    exact fit.fields p n (outside read).2 q mem ⟨i,b,l,right d,e,k⟩

-- Apply the same rule after any number of open reductions. Both parts
-- must account for the entire residual bill, including any escaping use.
theorem releaseSubstituted {D : Fams} {is : List Item} {t out : Expr}
    (T : Table D) (built : Built D is) (issued : Issued D (scope is) t)
    (steps : Star ((scope is).at_ t) out)
    (perm : Permits P (IssuedMemory.layout (Yuta.Typing.frame D.sig (scope is).ctx)))
    (registered : Layout P ps (fun _ => 1) h m a f) :
    Yuta.Typing.Types D.sig (scope is).ctx out issued.ty ∧
    ∃ F bill, Bounds D (scope is) F ∧
      Yuta.Typing.Spends (Yuta.Typing.flat D.sig) (scope is).ctx out bill ∧
      Within bill (F issued.cost.den) ∧
      ∀ before after, bill = plus before after →
        Released P ps after h m a f (gather (indices P before) ps) := by
  obtain ⟨ty,F,bill,bounds,sp,le,_,fit,last⟩ :=
    IssuedMemory.transport T built issued steps perm registered
  exact ⟨ty,F,bill,bounds,sp,le,fun _ _ part => releaseSplit fit part last⟩

-- Pick any member, leaving the other offsets free. The edge premise is
-- exactly the one used by Fits.fresh, for the surviving graph.
theorem Released.refill {S : Scope} {d : YutaUsage.D} {x : Value} {b : Box} {z : Nat}
    (r : Released P ps w h m a f xs) (hit : z ∈ xs) (env : RepOn h g ps w)
    (new : Shell h x b) (names : S.names = lin :: P.names) (read : d.get 1 ≠ 0)
    (children : ∀ q ∈ (payload z b).edges, q.slot ∉ xs ∧ a q.slot = none) :
    let base := retire m (· ∈ xs)
    let rights := returnAll a (· ∈ xs)
    ∃ m' a', Research.Ownership.alloc base rights z z = some (m',a') ∧
      RepOn (replace h z b) (x::g) (some z::ps) (Yuta.Metatheory.push d w) ∧
      IssuedMemory.Fits S (slots (some z::ps)) Regions.Ref.slot (Yuta.Metatheory.push d w)
        (erase (graph (replace h z b)) (fun p => p.slot ∈ xs ∧ p.slot ≠ z)) m' a' f := by
  intro base rights
  have empty : (base z).value = none := by simp [base,retire,hit,free,put]
  have step : Research.Ownership.alloc base rights z z =
      some (Research.Ownership.write base z z,put rights z (some (base z).gen)) := by
    simp [Research.Ownership.alloc,empty,Research.Ownership.write]
  have lt := r.bound z hit
  have same (j : Nat) (ne : j ∉ xs) := replace_other h z b j (fun e => ne (e ▸ hit))
  refine ⟨_,_,step,(r.keep env same).cons ?_,?_⟩
  · apply new.place (live := fun p => ∀ i, p = some i → i ∉ xs) _ (preservesOutside r.closed same)
    · rintro _ mem i rfl
      exact (children (ref i) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)).1
    · simp [replace,lt]
  · have graphEq : erase (graph (replace h z b)) (fun p => p.slot ∈ xs ∧ p.slot ≠ z) =
        Regions.add (erase (graph h) (fun p => p.slot ∈ xs)) (ref z) (payload z b) := by
      rw [graph_replace lt]
      funext p
      by_cases eq : p = ref z
      · subst p; simp [erase,Regions.add]
      by_cases e : p.slot = z
      · simp [erase,Regions.add,eq,e,hit]
      · simp [erase,Regions.add,eq,e,Ne.symm e]
    have slotEq : slots (some z :: ps) = IssuedMemory.push (some (ref z)) (slots ps) := by
      funext j; cases j <;> rfl
    rw [graphEq,slotEq]
    apply r.fit.fresh (v := Yuta.Metatheory.push d w) names read step
    intro q mem
    obtain ⟨ne,no⟩ := children q mem
    obtain ⟨p,child,eq⟩ := List.mem_filterMap.mp mem
    cases p with
    | none => contradiction
    | some i =>
      cases eq
      have bound : i < h.size := new.bound _ child
      refine ⟨Nat.le_refl _,⟨payload i h[i],?_⟩,?_⟩
      · rw [Authority.erasedOutside _ ne]; simp [graph,Cells.graph,Array.getElem?_eq_getElem bound]
      · simpa only [returnAll,ite_eq_right ne]

#print axioms releaseSplit
#print axioms releaseSubstituted
#print axioms Released.refill
end AutoRegion.Joint
