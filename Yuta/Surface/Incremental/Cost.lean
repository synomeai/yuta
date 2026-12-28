import Yuta.Surface.Incremental.Replay

/-! 一つの照合を一単位、表に残す一行を一単位とする。
宣言は所有者ごとに数える。共通部分に仕様、各部品にその実装と証明を割り当てる。 -/
namespace Surface.Incremental

def declarations (js : List FillingJob) := (js.map fun j => count j.fill).sum

theorem refresh_bound (r : Basis) (old : List (Entry (job r))) (js : List FillingJob) :
    let b := refresh r old js
    b.work.probes ≤ js.length ∧ b.rows.length ≤ b.work.probes ∧
    b.work.checked + b.work.reused ≤ declarations js := by
  induction js generalizing old with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons j js ih =>
    specialize ih old.tail
    simp only [refresh, declarations,List.map_cons,List.sum_cons,List.length_cons] at *
    split <;> simp only [Work.add,List.length_cons,List.length_nil] <;>
      split <;> omega

private theorem add_bound (r : Basis) (rows : List (Entry (job r))) (js : List FillingJob)
    (n : Nat) (hit : Bool) :
    let w := (refresh r rows js).work.add n hit
    w.probes ≤ 1 + js.length ∧ w.checked + w.reused ≤ n + declarations js := by
  have h := refresh_bound r rows js
  cases hit <;> simp only [Work.add, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem split_bound (old : Option Previous) (all : List Module) :
    let w := (split old all).work
    w.probes ≤ 1 + (fillingJobs all).length ∧
    w.checked + w.reused ≤ count (all.filter (·.of.isNone)) + declarations (fillingJobs all) := by
  unfold split
  dsimp only
  split
  · simp [Work.add]
  · exact add_bound _ _ _ _ _

/-- 前回と異なる位置に属する宣言だけを課金する。検査が途中で止まればさらに少ない。 -/
def changed : List FillingJob → List FillingJob → Nat
  | _,[] => 0
  | [],j::js => count j.fill + changed [] js
  | k::ks,j::js => (if k = j then 0 else count j.fill) + changed ks js

theorem refresh_changed (r : Basis) (old : List (Entry (job r))) (js : List FillingJob) :
    (refresh r old js).work.checked ≤ changed (old.map (·.key)) js := by
  induction js generalizing old with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    cases old with
    | nil =>
      specialize ih []
      simp only [List.map_nil] at ih
      simp only [refresh,List.map_nil,changed,List.head?_nil,List.tail_nil,lookup]
      split <;> simp [Work.add] <;> omega
    | cons k ks =>
      specialize ih ks
      simp only [refresh,List.map_cons,changed,List.head?_cons,List.tail_cons]
      split <;> by_cases e : k.key = j <;> simp [Work.add,lookup,e] <;> omega

theorem unchanged (r : Basis) (old : List (Entry (job r))) :
    (refresh r old (old.map (·.key))).work.checked = 0 := by
  have h := refresh_changed r old (old.map (·.key))
  suffices ∀ js, changed js js = 0 by simpa [this] using h
  intro js
  induction js with
  | nil => rfl
  | cons j js ih => simp [changed,ih]

#print axioms add_bound
#print axioms refresh_changed
#print axioms unchanged

#print axioms refresh_bound
#print axioms split_bound

/-- 実際に通った分割の計画に上限を適用する。使った行数が計画とずれた
場合は通常経路へ戻るため、この成功には含まれない。 -/
theorem replay_bound {old ms all ps p} (h : replayParts old ms = .ok (all,ps,p)) :
    ∃ w, load all [] true false = .ok w ∧
      p.probes = w.fns.length ∧
      w.fns.length - p.rows.length =
        (w.fns.filter fun (k,e) => (eligible old (changedNames old w.fns) k e).isNone).length ∧
      w.fns.length - p.transferred = p.fresh + (p.rows.length - p.transferred) ∧
      p.probes + p.rows.length + p.transferred ≤ 3 * w.fns.length := by
  unfold replayParts at h
  dsimp only at h
  split at h
  case isFalse => contradiction
  · cases loadEq : load (oneName ms) [] true false with
    | error e => rw [loadEq] at h; contradiction
    | ok w =>
      rw [loadEq] at h
      dsimp only [bind,Except.bind] at h
      let dirty := changedNames old w.fns
      let q := selectRows old dirty w.fns
      cases runEq : (checkUsing w (fun _ => true) (visit (Std.HashMap.ofList q.rows))).last with
      | error e => rw [runEq] at h; contradiction
      | ok result =>
        obtain ⟨w',trials,n⟩ := result
        simp only [q,dirty] at runEq
        rw [runEq] at h
        dsimp only [bind,Except.bind] at h
        split at h
        case isFalse => contradiction
        · cases h
          have ⟨a,b,c,_⟩ := select_bound old dirty w.fns
          have ⟨_,d,e⟩ := kernel_bound old dirty w.fns
          have fresh : w.fns.length - q.rows.length = q.fresh := by
            rw [← b]
            exact Nat.add_sub_cancel_left _ _
          exact ⟨w,loadEq,a,fresh.trans c,d,e⟩

#print axioms replay_bound
end Surface.Incremental
