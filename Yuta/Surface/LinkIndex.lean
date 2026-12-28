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
