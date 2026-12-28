import Yuta.Kernel.Memory.Construct
namespace Yuta.Memory
open Model Frag
open YutaUsage (Mode)
abbrev Stack := List Slot
def sites (g : Env) := g.filterMap (fun x => x.map Prod.fst)

inductive AtSlot (xs : Stack) : Option (Nat × Mode) → Option Slot → Prop where
  | hole : AtSlot xs none none
  | present : xs[i]? = some x → (x.mode = m ∨ x.mode = .index) →
      AtSlot xs (some (i,m)) (some x)

inductive FitsAt (xs : Stack) : Env → Rho → Prop where
  | nil : FitsAt xs [] []
  | cons : AtSlot xs u z → FitsAt xs g r → FitsAt xs (u::g) (z::r)

structure Layout (g : Env) (r : Rho) (xs : Stack) : Prop where
  fit : FitsAt xs g r
  distinct : (sites g).Nodup

structure Fixed (g : Env) (xs ys : Stack) : Prop where
  size : ys.length = xs.length
  outside : ∀ i, i ∉ sites g → ys[i]? = xs[i]?

variable {g : Env} {r : Rho} {xs ys zs : Stack} {s : Nat → Prop}
  {x y : Slot} {v : Value} {m : Mode} {i j : Nat}

@[simp] theorem sites_nil : sites [] = [] := rfl
@[simp] theorem sites_none : sites (none::g) = sites g := rfl
@[simp] theorem sites_some : sites (some (i,m)::g) = i::sites g := rfl

theorem Fixed.refl : Fixed g xs xs := ⟨rfl,fun _ _ => rfl⟩
theorem Fixed.trans (a : Fixed g xs ys) (b : Fixed g ys zs) : Fixed g xs zs :=
  ⟨b.size.trans a.size,fun i n => (b.outside i n).trans (a.outside i n)⟩

theorem Layout.change (q : Layout g r xs) (eq : ∀ i ∈ sites g, ys[i]? = xs[i]?) :
    Layout g r ys := by
  refine ⟨?_,q.distinct⟩
  have fit := q.fit
  clear q
  induction fit with
  | nil => exact .nil
  | cons a _ ih =>
    cases a with
    | hole => exact .cons .hole (ih eq)
    | present e z =>
      exact .cons (.present ((eq _ (.head _)).trans e) z) (ih (fun i w => eq i (.tail _ w)))

theorem Layout.write (q : Layout g r xs) (hit : r[i]? = some (some x)) (f : Fetch x v y) :
    ∃ m j, g[i]? = some (some (j,m)) ∧ xs[j]? = some x ∧ x.mode = m ∧
      Layout g (r.set i (some y)) (xs.set j y) ∧ Fixed g xs (xs.set j y) := by
  obtain ⟨a,d⟩ := q
  induction a generalizing i with
  | nil => simp at hit
  | @cons u z g r slot rest ih =>
    cases i with
    | zero =>
      simp at hit
      subst z
      cases slot with
      | @present j _ m e mode =>
        have same : x.mode = m := mode.resolve_right (by cases f <;> simp [linear,reuse])
        refine ⟨m,j,rfl,e,same,⟨.cons (.present ?_ ?_) ?_,d⟩,⟨by simp,?_⟩⟩
        · simp [(List.getElem?_eq_some_iff.mp e).choose]
        · cases f <;> simp_all [linear,reuse]
        · have nd := List.nodup_cons.mp d
          exact (Layout.change ⟨rest,nd.2⟩ (fun k n => by
            rw [List.getElem?_set_ne (by rintro rfl; exact nd.1 n)])).fit
        · intro k n
          rw [List.getElem?_set_ne (by rintro rfl; exact n (.head _))]
    | succ i =>
      have nd : (sites g).Nodup := by
        cases slot with
        | hole => exact d
        | present => exact (List.nodup_cons.mp d).2
      obtain ⟨m,j,atJ,get,eq,l,fix⟩ := ih (by simpa using hit) nd
      refine ⟨m,j,atJ,get,eq,⟨.cons ?_ l.fit,d⟩,⟨fix.size,?_⟩⟩
      · cases slot with
        | hole => exact .hole
        | present e z => exact .present ((fix.outside _ (List.nodup_cons.mp d).1).trans e) z
      · intro k n
        exact fix.outside k (fun a => n (by cases slot; exact a; exact .tail _ a))

theorem SlotsOK.append (a : SlotsOK s xs) (b : SlotsOK s ys) : SlotsOK s (xs ++ ys) :=
  fun x m => (List.mem_append.mp m).elim (a x) (b x)
theorem SlotsOK.left (a : SlotsOK s (xs ++ ys)) : SlotsOK s xs :=
  fun _ m => a _ (List.mem_append_left _ m)
theorem SlotsOK.right (a : SlotsOK s (xs ++ ys)) : SlotsOK s ys :=
  fun _ m => a _ (List.mem_append_right _ m)
theorem SlotsOK.cons (a : SlotsOK s xs) (b : Allows s x.mode x.val) : SlotsOK s (x::xs) := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact b
  · exact a _ h
theorem SlotsOK.temp (a : SlotsOK s xs) (v : Value) : SlotsOK s (⟨linear,v⟩::xs) :=
  a.temps [v]
theorem SlotsOK.write (a : SlotsOK s xs) (e : xs[j]? = some x) (f : Fetch x v y) :
    SlotsOK s (xs.set j y) := by
  intro z mem
  rcases List.mem_or_eq_of_mem_set mem with h | rfl
  · exact a _ h
  · cases f with
    | shared => exact a _ (List.mem_of_getElem? e)
    | linearMove => simp [Allows,reuse]

theorem loadRule {bs a tail} (e : xs[j]? = some x) (f : Fetch x v y) :
    Rule bs ⟨a,xs,.load j::tail⟩ ⟨a,⟨linear,v⟩::xs.set j y,tail⟩ := by
  have split : ∃ pre post, xs = pre ++ x :: post ∧ j = pre.length := by
    induction xs generalizing j with
    | nil => simp at e
    | cons u us ih =>
      cases j with
      | zero => simp at e; subst u; exact ⟨[],us,rfl,rfl⟩
      | succ j =>
        obtain ⟨p,q,rfl,rfl⟩ := ih (j := j) e
        exact ⟨u::p,q,rfl,rfl⟩
  obtain ⟨pre,post,rfl,rfl⟩ := split
  rw [List.set_append_right _ _ (by omega),Nat.sub_self,List.set_cons_zero]
  cases f
  · exact .move
  · exact .copy

end Yuta.Memory
