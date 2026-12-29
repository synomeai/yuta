import Yuta.Surface.Names
import Yuta.Surface.World
import Std.Data.HashMap.Lemmas
import Init.Data.Queue

/-! Mutual calls in the current world. Keep the breadth-first order of the
forward search. Only vertices reached there can be on a path back. -/
namespace Surface.Names
open Std

abbrev Row := String × List String
abbrev Graph := HashMap String (List String)

theorem get_count (xs : List String) (x : String) : (counts xs).getD x 0 = xs.count x := by
  unfold counts
  generalize xs.length = cap
  induction xs with
  | nil => simp [countsFrom]
  | cons y ys ih =>
    rw [countsFrom,List.count_cons,HashMap.getD_alter]
    split <;> simp_all [← HashMap.getD_eq_getD_getElem?]

theorem mem_counts (x : String) (xs : List String) : x ∈ counts xs ↔ x ∈ xs := by
  unfold counts
  generalize xs.length = cap
  induction xs with
  | nil => simp [countsFrom]
  | cons y ys ih =>
    rw [countsFrom,HashMap.mem_alter,List.mem_cons]
    split <;> simp_all [beq_iff_eq] <;> grind

def pending (q : Queue String) := q.dList ++ q.eList.reverse

theorem pop (q : Queue String) :
    pending q = match q.dequeue? with
      | none => []
      | some (x,r) => x :: pending r := by
  obtain ⟨a,b⟩ := q
  cases b <;> simp [pending,Queue.dequeue?]
  cases a.reverse <;> simp

/-- Multiplicities preserve even the behaviour of walk on repeated names. -/
def explore (next : String → List String) (fuel : Nat) (q : Queue String) (m : Counts) :
    List Row :=
  match _h : q.dequeue? with
  | none => []
  | some (x,r) =>
    if m.getD x 0 == 0 then explore next fuel r m
    else match fuel with
      | 0 => []
      | n+1 =>
        let ys := next x
        (x,ys) :: explore next n (r.enqueueAll ys.reverse) (m.insert x (m.getD x 0 - 1))
termination_by (fuel,(pending q).length)
decreasing_by
  · have e := pop q
    rw [_h] at e
    exact Prod.Lex.right _ (by simp [e])
  · apply Prod.Lex.left; omega

def rows (next : String → List String) (xs : List String) := xs.map fun x => (x,next x)

theorem explore_eq (next : String → List String) (q : Queue String) (xs : List String)
    (m : Counts) (ok : ∀ x, m.getD x 0 = xs.count x) :
    explore next xs.length q m = rows next (walk next (pending q) xs) := by
  rw [explore]
  have e := pop q
  split
  · rename_i h; rw [h] at e; rw [e,walk]; rfl
  rename_i x r h
  rw [h] at e
  change pending q = x :: pending r at e
  rw [e,walk]
  by_cases hx : x ∈ xs
  · have pos := List.count_pos_iff.mpr hx
    rw [dite_eq_left hx,ite_eq_right (by simp [ok]; omega)]
    have step := explore_eq next (r.enqueueAll (next x).reverse) (xs.erase x)
      (m.insert x (m.getD x 0 - 1)) (by
        intro y
        rw [List.count_erase,HashMap.getD_eq_getD_getElem?,HashMap.getElem?_insert]
        by_cases a : x = y
        · subst y; simp [ok]
        · simp [a,← HashMap.getD_eq_getD_getElem?,ok])
    have len := List.length_erase_of_mem hx
    rw [show xs.length = (xs.erase x).length + 1 by have := List.length_pos_of_mem hx; omega]
    simp only [step]
    simp only [pending,Queue.enqueueAll,List.reverse_append,List.reverse_reverse,
      List.append_assoc,rows,List.map_cons]
  · rw [dite_eq_right hx,ite_eq_left (by simp [ok,List.count_eq_zero_of_not_mem hx])]
    exact explore_eq next r xs m ok
termination_by (xs.length,(pending q).length)
decreasing_by
  · apply Prod.Lex.left; rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
  · exact Prod.Lex.right _ (by simp [e])

def search (next : String → List String) (roots domain : List String) : List Row :=
  explore next domain.length {dList := roots} (counts domain)

theorem search_eq (next roots domain) :
    search next roots domain = rows next (walk next roots domain) := by
  unfold search
  rw [explore_eq _ _ _ _ (get_count domain)]
  simp [pending]

def addEdges (x : String) (g : Graph) : List String → Graph
  | [] => g
  | y::ys => addEdges x (g.insert y (x :: g.getD y [])) ys

def transpose : List Row → Graph
  | [] => {}
  | (x,ys)::rs => addEdges x (transpose rs) ys

def back (rs : List Row) : String → List String :=
  let g := transpose rs
  fun y => g.getD y []

theorem add_mem (x z y : String) (g : Graph) (ys : List String) :
    z ∈ (addEdges x g ys).getD y [] ↔ (z = x ∧ y ∈ ys) ∨ z ∈ g.getD y [] := by
  induction ys generalizing g with
  | nil => simp [addEdges]
  | cons a as ih =>
    rw [addEdges,ih]
    simp only [HashMap.getD_eq_getD_getElem?,HashMap.getElem?_insert,List.mem_cons]
    split <;> simp_all only [Option.getD_some,List.mem_cons,beq_iff_eq] <;> grind

theorem back_mem (next xs x y) :
    x ∈ back (rows next xs) y ↔ x ∈ xs ∧ y ∈ next x := by
  unfold back rows
  induction xs with
  | nil => simp [transpose]
  | cons a as ih =>
    simp only [List.map_cons,transpose,add_mem,ih,List.mem_cons]
    grind

def near (next : String → List String) (domain : List String) (x : String) :=
  walk next (next x) domain

theorem in_domain {next domain x y} (h : y ∈ near next domain x) : y ∈ domain := by
  cases (walk_iff ..).mp h <;> assumption

theorem extend {next domain x y z} (a : y ∈ near next domain x) (b : z ∈ near next domain y) :
    z ∈ near next domain x := by
  apply least next (next y) domain (fun t => t ∈ near next domain x) _ _ z b
  · exact fun t ht hd => (closed ..).2 _ a t ht hd
  · exact (closed ..).2

def returning (rs : List Row) (base : String) :=
  let xs := rs.map Prod.fst
  if xs.contains base then
    let g := transpose rs
    (search (fun y => g.getD y []) [base] (counts xs).keys).map Prod.fst
  else []

@[simp] theorem keys_rows (next xs) : (rows next xs).map Prod.fst = xs := by
  simp [rows, Function.comp_def]

theorem returning_iff (next domain base k) (hk : k ∈ near next domain base) :
    k ∈ returning (rows next (near next domain base)) base ↔
      k = base ∨ base ∈ near next domain k := by
  let xs := near next domain base
  let g := back (rows next xs)
  let vs := (counts xs).keys
  have mem (x) : x ∈ vs ↔ x ∈ xs := by simp [vs,mem_counts]
  unfold returning
  simp only [keys_rows,List.contains_iff_mem,search_eq]
  split
  · rename_i hb
    change k ∈ walk g [base] vs ↔ _
    constructor
    · intro p
      refine (least g [base] vs (fun x => x ∈ vs ∧ (x = base ∨ base ∈ near next domain x)) ?_ ?_ k p).2
      · simp
      · intro x hx y hy vy
        obtain ⟨_,edge⟩ := (back_mem ..).mp hy
        have dx : x ∈ domain := in_domain ((mem x).mp hx.1)
        have xy : x ∈ near next domain y := (closed ..).1 _ edge dx
        exact ⟨vy,.inr (hx.2.elim (fun e => e ▸ xy) (extend xy))⟩
    · intro h
      have root : base ∈ walk g [base] vs := (closed ..).1 _ (by simp) ((mem _).mpr hb)
      rcases h with rfl | h
      · exact root
      have lift : ∀ x ∈ near next domain k, x ∈ xs ∧
          (x ∈ walk g [base] vs → k ∈ walk g [base] vs) := by
        apply least next (next k) domain
        · intro x edge dx
          exact ⟨(closed ..).2 _ hk _ edge dx,fun p =>
            (closed ..).2 _ p _ ((back_mem ..).mpr ⟨hk,edge⟩) ((mem _).mpr hk)⟩
        · intro x h y edge dy
          exact ⟨(closed ..).2 _ h.1 _ edge dy,fun p =>
            h.2 ((closed ..).2 _ p _ ((back_mem ..).mpr ⟨h.1,edge⟩) ((mem _).mpr h.1))⟩
      exact (lift _ h).2 root
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    rintro (rfl | e)
    · exact h hk
    · exact h (extend hk e)

def selectMates (base : String) (rs : List Row) (ys : List String) :=
  let seen := counts ys
  (rs.map Prod.fst).filter fun k => k != base && seen.contains k

def mates (next : String → List String) (domain : List String) (base : String) :=
  let roots := next base
  if roots.all (· == base) then [] else
    let rs := search (fun k => if k == base then roots else next k) roots domain
    selectMates base rs (returning rs base)

theorem cached (next : String → List String) (base : String) :
    (fun k => if k == base then next base else next k) = next := by
  funext k; split
  · rename_i e; rw [eq_of_beq e]
  · rfl

theorem mates_eq (next domain base) :
    mates next domain base = (near next domain base).filter
      fun k => k != base && (near next domain k).contains base := by
  unfold mates
  simp only [cached,search_eq]
  split
  · rename_i h
    have h' : ∀ k ∈ near next domain base, k = base := by
      have r := List.all_eq_true.mp h
      apply least next (next base) domain
      · exact fun k hk _ => eq_of_beq (r _ hk)
      · rintro _ rfl k hk _; exact eq_of_beq (r _ hk)
    symm
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    simp [h' k hk]
  · unfold selectMates
    rw [keys_rows]
    apply List.filter_congr
    intro k hk
    by_cases e : k = base
    · simp [e]
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,HashMap.contains_iff_mem,mem_counts,List.contains_iff_mem]
      have ret := returning_iff next domain base k hk
      unfold near at ret
      rw [ret]
      simp [e,near]

/-- The key can survive a change of body during recovery. On a pointer
miss compare the actual reference lists, never just the names. -/
def sourceRefs (e : FnEntry) : List String :=
  let xs := e.source.2.get.val
  if withPtrEq e.decl e.source.1 (fun _ => (Item.fn e.decl).refs == xs)
      (by intro h; simp [xs,h,e.source.2.get.property]) then xs else (Item.fn e.decl).refs

theorem sourceRefs_eq (e : FnEntry) : sourceRefs e = (Item.fn e.decl).refs := by
  simp only [sourceRefs,withPtrEq]
  exact ite_eq_right_iff.mpr fun h => (eq_of_beq h).symm

def indexFrom (cap : Nat) : List (String × FnEntry) → HashMap String FnEntry
  | [] => HashMap.emptyWithCapacity cap
  | (k,e)::xs => (indexFrom cap xs).insert k e

def index (xs : List (String × FnEntry)) := indexFrom xs.length xs

theorem index_eq (xs : List (String × FnEntry)) (k : String) :
    (index xs)[k]? = xs.lookup k := by
  unfold index
  generalize xs.length = cap
  induction xs with
  | nil => simp [indexFrom]
  | cons p xs ih =>
    cases p
    rw [indexFrom,HashMap.getElem?_insert,List.lookup_cons,ih]
    simp only [beq_iff_eq]; grind

private def indexedGroup (w : World) (owner base : String) :=
  let m := index w.fns
  mates (references w.fillers owner (fun k => m[k]?) (fun k => m[k]?.isSome) sourceRefs) (w.fns.map Prod.fst) base

/-- Try the root without materializing the domain or indexing all functions.
Bound the number of linear probes, even in a large import scope. -/
private def isolated (w : World) (owner base : String) : Bool :=
  match w.fns.lookup base with
  | none => true
  | some e =>
    w.fillers.isEmpty && e.scope.length == 1 && (sourceRefs e).length ≤ 8 &&
      (references w.fillers owner (fun k => w.fns.lookup k) (fun k => (w.fns.lookup k).isSome) (fun f => (sourceRefs f).eraseDups) base).all (· == base)

def group (w : World) (owner base : String) :=
  if isolated w owner base then [] else indexedGroup w owner base

theorem sparse_eq : @indexedGroup = @group := by
  funext w owner base
  unfold group
  split
  · rename_i h
    simp only [indexedGroup,mates,index_eq]
    apply ite_eq_left
    unfold isolated at h
    split at h
    · rename_i miss
      simp [references,miss]
    · simp only [Bool.and_eq_true] at h
      have r := h.2
      rename_i e
      simp only [references,e,List.all_eq_true,List.mem_filterMap,List.mem_eraseDups] at r ⊢
      exact r
  · rfl

def original (w : World) (owner base : String) :=
  let next := references w.fillers owner (fun k => w.fns.lookup k)
    (fun k => w.fns.any (·.1 == k)) (fun e => (Item.fn e.decl).refs)
  let reach := near next (w.fns.map Prod.fst)
  (reach base).filter fun k => k != base && (reach k).contains base

theorem group_eq (w owner base) : group w owner base = original w owner base := by
  have has : (fun k => (w.fns.lookup k).isSome) = (fun k => w.fns.any (·.1 == k)) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [List.lookup_isSome_iff,List.any_eq_true,beq_iff_eq]
    grind
  simp only [← sparse_eq,indexedGroup,original,mates_eq,index_eq,has]
  rw [show sourceRefs = (fun e => (Item.fn e.decl).refs) from funext sourceRefs_eq]

private theorem ref_eq (w : World) (owner k : String) :
    references w.fillers owner w.bySource.val.1 (fun k => (w.bySource.val.1 k).isSome) sourceRefs k =
    references w.fillers owner (fun k => w.fns.lookup k) (fun k => (w.fns.lookup k).isSome) sourceRefs k := by
  simp only [w.bySource.property,sources,sourceIndex,Option.isSome_map,references]
  cases w.fns.lookup k with
  | none => rfl
  | some e =>
    simp only [Option.map_some,sourceRefs_eq,FnEntry.sourceOnly]
    congr 1
    funext x
    let reset := fun (p : String × FnEntry) => (p.1,p.2.sourceOnly)
    have h := List.map_findSome? (l := e.scope) (g := reset) (f := fun m =>
      let k := m ++ "." ++ bare m x
      (w.fns.lookup k).map (k,·))
    simp only [Option.map_map,Function.comp_def,reset,FnEntry.sourceOnly] at h ⊢
    rw [← h]
    cases e.scope.findSome? (fun m =>
      let k := m ++ "." ++ bare m x
      (w.fns.lookup k).map (k,·)) <;> rfl

private def sharedGroup (w : World) (owner base : String) :=
  let get := w.bySource.val.1
  let next := references w.fillers owner get (fun k => (get k).isSome) sourceRefs
  let roots := next base
  if roots.all (· == base) then [] else
    let (n,counts) := w.bySource.val.2.1.get
    let rs := explore (fun k => if k == base then roots else next k) n {dList := roots} counts
    selectMates base rs (returning rs base)

theorem sharedGroup_eq : @group = @sharedGroup := by
  funext w owner base
  rw [← sparse_eq]
  simp only [indexedGroup,mates,index_eq,sharedGroup,ref_eq]
  simp only [search,w.bySource.property,sources,sourceIndex,Thunk.get,List.length_map]

private theorem included {get keys fillers owner x y} (hy : y ∈ keys)
    (h : y ∈ references fillers owner get (fun k => (get k).isSome) sourceRefs x) :
    y ∈ possible get keys x := by
  unfold references at h
  unfold possible
  cases he : get x with
  | none => simp [he] at h
  | some e =>
    simp only [he,sourceRefs_eq,List.mem_filterMap] at h
    obtain ⟨z,hz,r⟩ := h
    apply List.mem_flatMap.mpr
    refine ⟨z,hz,?_⟩
    cases hf : e.scope.findSome? (fun m =>
      let a := m ++ "." ++ bare m z
      (get a).map (a,·)) with
    | none => simp [hf] at r
    | some p =>
      rcases p with ⟨a,f⟩
      simp only [hf,bind,Option.bind] at r
      split at r
      · rename_i body
        split at r <;> simp_all
      · rename_i hole
        simp [hole,hy]
        simp [guard] at r
        split at r <;> simp at r
        obtain ⟨⟨m,b⟩,_,hh⟩ := List.exists_of_findSome?_eq_some r
        split at hh <;> simp at hh
        subst y
        exact ⟨b.toList,by simp [List.append_assoc]⟩

private theorem noCycle {next keys} (rank : Counts) (base : String)
    (weak : ∀ x ∈ keys, ∀ y ∈ next x, y ∈ keys → rank.getD y 0 ≤ rank.getD x 0)
    (strict : (next base).all fun y => rank.getD y 0 < rank.getD base 0) :
    mates next keys base = [] := by
  rw [mates_eq,List.filter_eq_nil_iff]
  intro k hk hit
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hit
  have loop := extend hk hit.2
  have lower := least next (next base) keys
    (fun x => x ∈ keys ∧ rank.getD x 0 < rank.getD base 0)
    (fun y hy mem => ⟨mem,of_decide_eq_true (List.all_eq_true.mp strict y hy)⟩)
    (fun x hx y hy mem => ⟨mem,Nat.lt_of_le_of_lt (weak x hx.1 y hy mem) hx.2⟩) base loop
  exact (Nat.lt_irrefl _ lower.2).elim

private def rankedGroup (w : World) (owner base : String) :=
  let get := w.bySource.val.1
  let next := references w.fillers owner get (fun k => (get k).isSome) sourceRefs
  if w.bySource.val.2.1.get.1 ≥ 32 && w.bySource.val.2.2.1.get.any (fun rank =>
      (next base).all fun y => rank.getD y 0 < rank.getD base 0) then []
  else sharedGroup w owner base

theorem rankedGroup_eq : @group = @rankedGroup := by
  funext w owner base
  unfold rankedGroup
  dsimp only
  split
  · rename_i hit
    let get := w.bySource.val.1
    let keys := w.fns.map Prod.fst
    let next := references w.fillers owner get (fun k => (get k).isSome) sourceRefs
    have cert : w.bySource.val.2.2.1.get = ordered get keys := by
      simp only [get,keys,w.bySource.property,sources,sourceIndex,Thunk.get]
    rw [cert] at hit
    cases he : ordered get keys with
    | none => simp [he] at hit
    | some rank =>
      simp only [he,Bool.and_eq_true,Option.any_some] at hit
      have weak : ∀ x ∈ keys, ∀ y ∈ next x, y ∈ keys → rank.getD y 0 ≤ rank.getD x 0 := by
        intro x hx y hy mem
        exact ordered_le he x hx y (included mem hy)
      have e := noCycle rank base weak hit.2
      rw [← sparse_eq]
      simpa only [indexedGroup,index_eq,next,get,keys,funext (ref_eq w owner)] using e
  · exact congrFun (congrFun (congrFun sharedGroup_eq w) owner) base

/-- A plain list lookup would make checking all the edges quadratic.
Reserve ranking for the index installed when loading the declarations. -/
private def chooseGroup (w : World) (owner base : String) :=
  let answer : Bool → {xs // group w owner base = xs} := fun indexed =>
    if indexed then ⟨rankedGroup w owner base,by rw [rankedGroup_eq]⟩
    else ⟨sharedGroup w owner base,by rw [sharedGroup_eq]⟩
  (Quot.lift answer (by
    intro a b _
    exact Subtype.ext ((answer a).property.symm.trans (answer b).property))
    w.bySource.val.2.2.2).val

@[csimp] theorem chooseGroup_eq : @group = @chooseGroup := by
  funext w owner base
  unfold chooseGroup
  exact Subtype.property _

end Surface.Names
