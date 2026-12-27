/-! UK-H72 の普通の構成子が変わる拡張。入力の型も変わるので
Proofs.lean の data（同一の型）とは異なる。状態一つ、入力一つの操作だけで検査。 -/
namespace OneRule.Boundary

structure Machine (S A : Type) where
  start : S
  valid : S → Prop
  step : S → A → S
  see : S → A → Bool

variable {S T U A B C : Type}
structure Rule (v : Machine S A) (w : Machine T B) (K : A → B → Prop) where
  R : S → T → Prop
  move : S → T
  root : R v.start w.start
  moved : ∀ s, v.valid s → R s (move s)
  keeps : ∀ s t, R s t → v.valid s ∧ w.valid t
  steps : ∀ s t, R s t → ∀ a b, K a b → R (v.step s a) (w.step t b)
  reads : ∀ s t, R s t → ∀ a b, K a b → v.see s a = w.see t b

variable {v : Machine S A} {w : Machine T B} {z : Machine U C}
  {K : A → B → Prop} {L : B → C → Prop}

/-- 先行履歴が旧版固有でも Valid の保存則が別にあればよい。 -/
theorem localHistory (x : Rule v w K)
    (inv : ∀ s a, v.valid s → v.valid (v.step s a))
    (ls : List A) {a b} (shared : K a b) :
    let s := ls.foldl v.step v.start
    v.see s a = w.see (x.move s) b := by
  have ok (s : S) (h : v.valid s) : v.valid (ls.foldl v.step s) := by
    induction ls generalizing s with
    | nil => exact h
    | cons a _ ih => exact ih _ (inv _ a h)
  exact x.reads _ _ (x.moved _ (ok _ (x.keeps _ _ x.root).1)) _ _ shared

/-- 2 回の移行。中間にも同じ要求を表せる必要がある。 -/
theorem through (x : Rule v w K) (y : Rule w z L)
    {a c} (common : ∃ b, K a b ∧ L b c) :
    v.see v.start a = z.see (y.move (x.move v.start)) c := by
  obtain ⟨b,k,l⟩ := common
  have r := x.moved _ (x.keeps _ _ x.root).1
  have q := y.moved _ (x.keeps _ _ r).2
  exact (x.reads _ _ r _ _ k).trans (y.reads _ _ q _ _ l)

-- Drop.yuta。false は共通の A、true は旧版だけの B。
def acceptA (a : Bool) (_ : Unit) := a = false
def old : Machine Bool Bool := ⟨false, (· = false), fun _ a => a, fun s _ => s⟩
def mid : Machine Unit Unit := ⟨(), fun _ => True, fun _ _ => (), fun _ _ => false⟩
def dropRule : Rule old mid acceptA where
  R s _ := s = false
  move _ := ()
  root := rfl
  moved _ h := h
  keeps _ _ h := ⟨h,trivial⟩
  steps _ _ _ _ _ k := k
  reads _ _ h _ _ _ := h

theorem dropGap :
    let s := old.step old.start true
    ¬ old.valid s ∧ acceptA false () ∧
    old.see s false ≠ mid.see (dropRule.move s) () :=
  ⟨fun h => Bool.noConfusion h, rfl, fun h => Bool.noConfusion h⟩

-- Route.yuta。最初と最後の型は同じ。全状態が Valid。
def endVersion (answer : Bool → Bool) : Machine Unit Bool :=
  ⟨(),fun _ => True, fun _ _ => (),fun _ => answer⟩
def first : Rule (endVersion (fun _ => false)) mid acceptA :=
  ⟨fun _ _ => True, id, trivial, fun _ _ => trivial, fun _ _ _ => ⟨trivial,trivial⟩,
   fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => rfl⟩
def last : Rule mid (endVersion id) (flip acceptA) :=
  ⟨fun _ _ => True, id, trivial, fun _ _ => trivial, fun _ _ _ => ⟨trivial,trivial⟩,
   fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ h => Eq.symm h⟩

theorem routeGap :
    (endVersion (fun _ => false)).see () true ≠
      (endVersion id).see (last.move (first.move ())) true :=
  fun h => Bool.noConfusion h

#print axioms localHistory
#print axioms through
#print axioms dropGap
#print axioms routeGap
end OneRule.Boundary
