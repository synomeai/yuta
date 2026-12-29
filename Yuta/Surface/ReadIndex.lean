import Yuta.Surface.Resolution
import Yuta.Surface.Resolve

/-! 同名の候補を元の順で残す。先頭の一致だけを使う探索も同じ表から作る。 -/
namespace Surface.Reread.Index
open Std

/-- 関数をそのまま返すと、コンパイラが最後の引数を受け取るまで
表の構築を遅らせることがある。探索を値の中に入れ、一度だけ作る。 -/
structure Search (α : Type) where
  find : String → α

@[noinline] def Search.get (s : Search α) (k : String) : α := s.find k

theorem search (f : String → α) : (Search.mk f).get = f := rfl

@[noinline] def groups (key : α → String) (xs : List α) : Search (List α) :=
  ⟨
     let t := xs.foldr (fun x (t : HashMap String (List α)) =>
       t.insert (key x) (x :: t[key x]?.getD [])) {}
     fun k => t[k]?.getD []⟩

theorem groups_eq (key : α → String) (xs : List α) (k : String) :
    (groups key xs).get k = xs.filter (fun x => key x == k) := by
  induction xs with
  | nil => simp [groups,search]
  | cons a xs ih =>
    simp only [groups,search,List.foldr_cons,HashMap.getElem?_insert,List.filter_cons] at *
    by_cases h : key a = k <;> simp [h,ih]

/-- 同名の項目が複数あっても、列を先頭から調べたときの一件を返す。 -/
def first (key : α → String) (xs : List α) : Search (Option α) :=
  ⟨fun k => xs.find? fun x => key x == k⟩

@[noinline] private def firstByName (key : α → String) (xs : List α) : Search (Option α) :=
  ⟨let g := groups key xs
   fun k => (g.get k).head?⟩

@[csimp] theorem first_eq : @first = @firstByName := by
  funext α key xs
  unfold first firstByName
  congr 1
  funext k
  rw [groups_eq, List.head?_filter]

#print axioms first_eq

@[noinline] def items (m : Module) : Search (Option Item) :=
  ⟨
     let get := groups Item.name (m.items.filter fun i => !(i matches .use ..))
     fun x => (get.get (bare m.name x)).head?⟩

theorem items_eq (m : Module) : (items m).get = itemOf m := by
  funext x
  simp only [items,search,groups_eq,List.filter_filter,List.head?_filter,itemOf,Bool.and_comm]
  rfl

@[noinline] def functions (xs : List Item) : Search (Option FnDecl) :=
  ⟨
     let get := groups FnDecl.name (xs.filterMap fun | .fn d => some d | _ => none)
     fun x => (get.get x).head?⟩

theorem functions_eq (xs : List Item) (x : String) :
    (functions xs).get x = xs.findSome? (Meaning.fnItem x) := by
  simp only [functions,search,groups_eq]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | fn d =>
      cases e : d.name == x <;>
        simp only [List.filterMap_cons,List.filter_cons,List.findSome?_cons,Meaning.fnItem,e] <;>
        first | rfl | exact ih
    | _ => exact ih

@[noinline] def bodies (src : List Module) (home : String) : Search (Option (String × FnDecl)) :=
  match src.find? (·.name == home) with
     | none => ⟨fun _ => none⟩
     | some m =>
       let get := functions m.items
       ⟨fun x => match get.get (bare home x) with
         | some d => if d.body.isSome then some (home,d) else Meaning.filler src home (Meaning.fnItem d.name)
         | none => Meaning.body src home x⟩

theorem bodies_eq (src home) : (bodies src home).get = Meaning.body src home := by
  funext x
  unfold bodies
  cases h : src.find? (·.name == home) with
  | none => simp [search,Meaning.body,Meaning.named,h]
  | some m =>
    simp only [search,functions_eq]
    split
    · rename_i d e
      simp [Meaning.body,Meaning.named,h,e]
    · rfl

#print axioms groups_eq
#print axioms bodies_eq

@[noinline] def lookup (xs : List (String × α)) : Search (Option α) :=
  ⟨
     let get := groups Prod.fst xs
     fun k => (get.get k).head?.map Prod.snd⟩

theorem lookup_eq (xs : List (String × α)) (k) : (lookup xs).get k = xs.lookup k := by
  simp only [lookup,search,groups_eq]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨x,y⟩
    by_cases h : x = k
    · simp [h]
    · simp only [List.filter_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr (Ne.symm h)]
      exact ih

def matchesKey (x k : String) := x == k || x.startsWith (k ++ "[")

@[noinline] def instances (key : α → String) (xs : List α) : Search (List α) :=
  if xs.any (fun x => (key x).toList.contains '[') then
    ⟨fun k => xs.filter fun x => matchesKey (key x) k⟩
  else groups key xs

theorem instances_eq (key : α → String) (xs : List α) (k) :
    (instances key xs).get k = xs.filter (fun x => matchesKey (key x) k) := by
  unfold instances
  split
  · rfl
  · rename_i h
    rw [groups_eq]
    apply List.filter_congr
    intro x i
    unfold matchesKey
    cases e : (key x).startsWith (k ++ "[") with
    | false => simp
    | true =>
      have pref := String.startsWith_string_iff.mp e
      have mem : '[' ∈ (k ++ "[").toList := by
        rw [String.toList_append]
        exact List.mem_append_right _ (by decide)
      exact False.elim (h (List.any_eq_true.mpr ⟨x,i, List.contains_iff_mem.mpr (pref.subset mem)⟩))

#print axioms instances_eq
#print axioms lookup_eq
end Surface.Reread.Index
