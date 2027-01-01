import Yuta.Surface_Optimize

/-! One-step elimination under a continuation. Neither the field count nor
the number and positions of recursive calls are fixed. -/
namespace AutoRegion.Cut
open Surface.Machine Yuta.Term Yuta.Metatheory

abbrev K := Value → E Value

def row (n : Nat) (g : List Value) (arm : Code) (bits : List Bool)
    (xs : List Value) (again : K) : E Value := do
  feed (enter (evalAt n)) again (← evalAt n g arm) (xs.zip bits)

-- A branch of dispatchAt, with the continuation left arbitrary.
theorem cut {n g rs bs k j xs bits arm} (pick : rs[j]? = some bits)
    (atArm : bs[j]? = some arm) (after : K) :
    (dispatchAt (n+1) g rs bs (.node k j xs) >>= after) =
    (row n g arm bits xs (dispatchAt n g rs bs) >>= after) := by
  simp only [dispatchAt,dispatchWith.eq_def strict (n+1),Eval.select,pick,atArm,row,Eval.applyArm]
  rfl

theorem select {n g rs bs k j xs bits arm} (pick : rs[j]? = some bits)
    (atArm : bs[j]? = some arm) :
    dispatchAt (n+1) g rs bs (.node k j xs) =
    row n g arm bits xs (dispatchAt n g rs bs) := by
  simpa using cut (n := n) (g := g) (k := k) (xs := xs) pick atArm pure

-- The erasure has no intrinsic shape index. Demand correct arities only
-- along edges on which the producer actually recurses.
inductive Tree (rs : Routes) : Value → Prop where
  | absent : Tree rs .absent
  | node {k j xs bits} : rs[j]? = some bits → xs.length = bits.length →
      (∀ x, (x,true) ∈ xs.zip bits → Tree rs x) → Tree rs (.node k j xs)

def Composes (p q r : K) (x : Value) := Keeps (p x >>= q) (r x)

-- Row-local proof obligation. Only child results may be assumed.
def Law (g h u : List Value) (j : Nat) (ps qs : List Bool) (a b c : Code) :=
  ∀ (n : Nat) (xs : List Value) (p q r : K), xs.length = ps.length →
    (∀ x, (x,true) ∈ xs.zip ps → Composes p q r x) →
    ∀ next : K, (∀ key ys, next (.node key j ys) = row n h b qs ys q) →
      Keeps (row n g a ps xs p >>= next) (row (n+1) u c qs xs r)

def Laws (g h u : List Value) (ps qs : Routes) (as bs cs : List Code) :=
  ∀ (j : Nat) bits, ps[j]? = some bits →
    ∃ more a b c, qs[j]? = some more ∧ as[j]? = some a ∧ bs[j]? = some b ∧
      cs[j]? = some c ∧ Law g h u j bits more a b c

theorem through {g h u ps qs as bs cs} (laws : Laws g h u ps qs as bs cs)
    {x} (tree : Tree ps x) (n : Nat) :
    Composes (dispatchAt n g ps as) (dispatchAt n h qs bs) (dispatchAt (n+1) u qs cs) x := by
  induction tree generalizing n with
  | absent =>
    cases n with
    | zero => intro _ e; contradiction
    | succ => exact .refl
  | @node k j xs bits pick len _ ih =>
    obtain ⟨more,a,b,c,r,ha,hb,hc,law⟩ := laws _ _ pick
    cases n with
    | zero => intro v ev; contradiction
    | succ n =>
      unfold Composes
      rw [cut pick ha,select r hc]
      exact law n xs _ _ _ len (fun z m => ih z m n) _ (fun _ _ => select r hb)

end AutoRegion.Cut
