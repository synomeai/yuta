import research.B53.Check
namespace B53
inductive Value where
  | skip
  | closure (body : Code) (env : List Value)
  | pair (x y : Value)
  | node (k : Key) (j : YutaRun.Direct.Tag k.decl) (xs : Pos k j → Value)

open YutaRun.Direct (Tag row)
def deliver (o : B52.Op) (absent x y : α) : List α :=
  if o = .down then [absent,y] else [x]

theorem width (o : B52.Op) (a x y : α) : (deliver o a x y).length = o.gap := by
  cases o <;> rfl

theorem grade_one (k : Key) (p : Routes) (c : Tag k.decl → YutaUsage.Q)
    (h : grade k p c = 1) (t : InductiveReview.Tree k.decl α) :
    B52.cost (policy k p) (count ∘ c) t = 1 := by
  unfold grade at h
  split at h
  · contradiction
  split at h
  · exact B52.sufficient _ _ _ (by assumption) _
  · contradiction

-- Erased positions keep a slot, but never get the logical child.
namespace Eval
variable (save : Code → List Value → List Value)
mutual
def run : Nat → List Value → Code → E Value
  | 0,_,_ => .error "fuel"
  | n+1,g,c => do
    match c with
    | .var i => match g[i]? with
      | some v => return v
      | none => throw "scope"
    | .skip => return .skip
    | .lam b => return .closure b (save b g)
    | .app f x => call n (← run n g f) (← run n g x)
    | .pair x y => return .pair (← run n g x) (← run n g y)
    | .split t b =>
      let .pair x y ← run n g t | throw "pair"
      run n (y::x::g) b
    | .node k j xs =>
      return .node k j (← YutaRun.Direct.Elim.collect (B := fun _ : Pos k j => Value)
        fun i => run n g (xs i))
    | .fold k p arms x => visit n k p arms g (← run n g x)
def call : Nat → Value → Value → E Value
  | n+1,.closure b g,x => run n (x::g) b
  | _,_,_ => .error "call or fuel"
def visit : Nat → (k : Key) → Routes → (Tag k.decl → Code) → List Value → Value → E Value
  | n+1,k,p,arms,g,.node u j xs => do
    if h : k = u then
      let bs : Tag u.decl → Code := h ▸ arms
      let mut f ← run n g (bs j)
      for i in List.finRange (row u.decl j).length do
        let o := route u p j i
        let y ← if o = .down then visit n u p bs g (xs i) else pure .skip
        for a in deliver o Value.skip (xs i) y do
          f ← call n f a
      return f
    else throw "foreign family"
  | _,_,_,_,_,_ => .error "fold or fuel"
end
end Eval

abbrev run := Eval.run (fun _ g => g)
abbrev call := Eval.call (fun _ g => g)
abbrev visit := Eval.visit (fun _ g => g)

def quoteData : Nat → Value → E (Term 0)
  | n+1,.node k j xs => do
    return .node k j (← YutaRun.Direct.Elim.collect (B := fun _ : Pos k j => Term 0)
      fun i => quoteData n (xs i))
  | n+1,.pair x y => do return .pack (.univ 0) (← quoteData n x) (← quoteData n y)
  | _,_ => .error "not data or fuel"
end B53

namespace B53
-- A shadow of the environment after successive calls, newest argument first.
def frame (a : α) (x y : B52.Op → Nat → α) : List B52.Op → List α
  | [] => []
  | o::os => frame a x y os ++
    (deliver o a (x o os.length) (y o os.length)).reverse

theorem frameSize (a : α) (x y : B52.Op → Nat → α) (os : List B52.Op) :
    (frame a x y os).length = B52.widthOf os := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [frame,List.length_append,List.length_reverse,width,ih,B52.widthOf]

-- B52.slots uses widthOf suffix. All later arguments (including erased
-- positions) are accounted for; a recursive field exposes only its result.
theorem frameSlot (a : α) (x y : B52.Op → Nat → α) (os : List B52.Op) (o : B52.Op) :
    (frame a x y (o::os))[B52.widthOf os]? =
      some (if o = .down then y o os.length else x o os.length) := by
  rw [frame,List.getElem?_append_right (by rw [frameSize]; omega),frameSize,Nat.sub_self]
  cases o <;> rfl

theorem frameHidden (a : α) (x y : B52.Op → Nat → α) (os : List B52.Op) :
    (frame a x y (.down::os))[B52.widthOf os + 1]? = some a := by
  rw [frame,List.getElem?_append_right (by rw [frameSize]; omega),frameSize]
  simp [deliver]

theorem grade_exact (k : Key) (p : Routes) (c : YutaRun.Direct.Tag k.decl → YutaUsage.Q)
    (h : grade k p c ≠ .many) (t : InductiveReview.Tree k.decl α) :
    B52.cost (policy k p) (count ∘ c) t = count (grade k p c) := by
  by_cases he : grade k p c = 1
  · rw [he]; exact grade_one k p c he t
  unfold grade at *
  split
  · apply B52.sufficient
    intro j
    rename_i z
    simp [Function.comp_apply,z,count,YutaUsage.rank]
  · split <;> simp_all
end B53

namespace B53
theorem one_iff (k : Key) (p : Routes) (c : YutaRun.Direct.Tag k.decl → YutaUsage.Q)
    (seed : InductiveReview.Tree k.decl α) (a : α) :
    grade k p c = 1 ↔ ∀ t : InductiveReview.Tree k.decl α,
      B52.cost (policy k p) (count ∘ c) t = 1 := by
  refine ⟨fun h t => grade_one k p c h t,fun h => ?_⟩
  have hb := (B52.exactCost _ _ _ seed a).mp h
  unfold grade
  split
  · rename_i z
    have empty := B52.sufficient (policy k p) (count ∘ c) 0 (by
      intro j; simp [Function.comp_apply,z,count,YutaUsage.rank]) seed
    rw [h seed] at empty
    contradiction
  · rfl
end B53
