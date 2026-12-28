import Yuta.Surface.Mates

namespace Surface.LinkIndex

/-- 既存の列にある名前だけを除く。新しい列の順と重複を保つ。 -/
def fresh {α β : Type} (key : α → String) (name : β → String)
    (old : List α) (xs : List β) : List β :=
  xs.filter fun x => !old.any (fun y => key y == name x)

def indexed {α β : Type} (key : α → String) (name : β → String)
    (old : List α) (xs : List β) : List β :=
  let seen := Names.counts (old.map key)
  xs.filter fun x => !seen.contains (name x)

@[csimp] theorem fresh_eq : @fresh = @indexed := by
  funext α β key name old xs
  unfold fresh indexed
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [Names.mem_counts,List.mem_map]

theorem done_eq (old xs : List (String × FnEntry)) (done : FnEntry → Bool) :
    (xs.filter fun (k,e) => done e && !old.any (·.1 == k)) =
      indexed Prod.fst Prod.fst old (xs.filter (done ·.2)) := by
  rw [← fresh_eq]
  simp [fresh,List.filter_filter, Bool.and_comm]

#print axioms fresh_eq
#print axioms done_eq
end Surface.LinkIndex
namespace Surface.LinkIndex
open Std

private def unique [BEq α] [Hashable α] : List α → List α → HashSet α → List α
  | [],acc,_ => acc.reverse
  | x::xs,acc,seen =>
    if seen.contains x then unique xs acc seen else unique xs (x::acc) (seen.insert x)

def first [BEq α] [Hashable α] (xs : List α) := unique xs [] {}

private theorem unique_eq [BEq α] [Hashable α] [LawfulBEq α] (xs acc : List α) (seen : HashSet α)
    (h : ∀ x, x ∈ seen ↔ x ∈ acc) :
    unique xs acc seen = List.eraseDupsBy.loop (· == ·) xs acc := by
  induction xs generalizing acc seen with
  | nil => rfl
  | cons x xs ih =>
    have e : seen.contains x = acc.any (x == ·) := by
      rw [Bool.eq_iff_iff]
      simp only [HashSet.contains_iff_mem,h,List.any_eq_true,beq_iff_eq]; grind
    rw [unique,List.eraseDupsBy.loop,e]
    cases acc.any (x == ·)
    · exact ih (x::acc) (seen.insert x) (by intro y; simp only [HashSet.mem_insert,h,List.mem_cons]; grind)
    · exact ih _ _ h

theorem first_eq [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) : first xs = xs.eraseDups :=
  unique_eq xs [] {} (by simp)

#print axioms first_eq
end Surface.LinkIndex

namespace Surface.LinkIndex

/-- 各部品の追加時に、今までの充足部の全ての組を比較せずに済ませる。 -/
def distinct [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) := xs.eraseDups

def distinctFast [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) := first xs

@[csimp] theorem distinct_eq : @distinct = @distinctFast := by
  funext α _ _ _ xs
  exact (first_eq xs).symm

#print axioms distinct_eq
end Surface.LinkIndex
