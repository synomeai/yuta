import research.UK3.Judgment
import research.UK25.Projection

namespace UK3.Observation
open UK2 UK25

-- Project a data constructor before evaluating its fields.
def node (d : Env) (go : Expr → E UK25.View) (key : String) (j : Nat)
    (xs : List Expr) : E UK25.View := do
  let f ← family d key
  let some row := f.rows[j]? | throw "tag"
  unless row.fields.length == xs.length do throw "arity"
  let args := retained ((row.fields.zip xs).map fun (b,x) => ((b.binding key).mode,x))
  return .node key j (← args.mapM go)

def pair (go : Expr → E UK25.View) (s x y : Expr) : E UK25.View := do
  match s with
  | .sigma b c _ _ => return .pair (← (visible b x ++ visible c y).mapM go)
  | _ => throw "expected first-order data"

-- At a head redex, follow the ordinary evaluator. At a data boundary,
-- only live arguments are submitted for recursive evaluation. When the
-- head is blocked, delegate to the ordinary evaluator for that subtree.
def early (d : Env) : Nat → Nat → Expr → E UK25.View
  | 0,_,_ => throw conversionExhausted
  | _+1,0,_ => throw "projection budget"
  | n+1,k+1,t => do
    if let some u := step t then return ← early d n (k+1) u
    match t with
    | .intro key j xs => node d (early d n k) key j xs
    | .pack s x y => pair (early d n k) (← norm n s) x y
    | _ => payload d (k+1) (← norm (n+1) t)

variable {d : Env} {n k : Nat}

private theorem through {go out : Expr → E UK25.View}
    (ih : ∀ {x y}, norm n x = .ok y → go x = out y)
    {xs ys} (h : List.mapM (norm n) xs = .ok ys) : xs.mapM go = ys.mapM out := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨b,x,bs,l,rfl⟩ := h
    rw [List.mapM_cons,List.mapM_cons,ih x,rec l]

def args (key : String) (fs : List Field) (xs : List Expr) :=
  retained ((fs.zip xs).map fun (b,x) => ((b.binding key).mode,x))

private theorem keep {xs ys} (h : List.mapM (norm n) xs = .ok ys)
    (key : String) (fs : List Field) :
    xs.length = ys.length ∧ (args key fs xs).mapM (norm n) = .ok (args key fs ys) := by
  induction xs generalizing ys fs with
  | nil => cases h; simp [args,retained]; rfl
  | cons a xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨b,x,bs,l,rfl⟩ := h
    refine ⟨by simp [(rec l fs).1],?_⟩
    cases fs with
    | nil => rfl
    | cons f fs =>
      have tail := (rec l fs).2
      change (visible (f.binding key).mode a ++ args key fs xs).mapM (norm n) =
        .ok (visible (f.binding key).mode b ++ args key fs bs)
      cases e : (f.binding key).mode.live <;> simp [visible,e,List.mapM_cons,x,tail] <;> rfl

private theorem nodeEq {go out : Expr → E UK25.View}
    (ih : ∀ {x y}, norm n x = .ok y → go x = out y)
    {xs ys} (h : List.mapM (norm n) xs = .ok ys) (key j) :
    node d go key j xs = node d out key j ys := by
  unfold node
  congr 1
  funext f
  split
  · rename_i row _
    obtain ⟨sz,l⟩ := keep h key row.fields
    have e := through ih l
    unfold args at e
    simp only [sz,e]
  · rfl

private theorem pairEq {go out : Expr → E UK25.View}
    (ih : ∀ {x y}, norm n x = .ok y → go x = out y)
    {x y x' y'} (h : norm n x = .ok x') (l : norm n y = .ok y') (s) :
    pair go s x y = pair out s x' y' := by
  cases s <;> try rfl
  case sigma b c _ _ =>
    simp only [pair]
    have e : (visible b x ++ visible c y).mapM (norm n) = .ok (visible b x' ++ visible c y') := by
      cases u : b.live <;> cases v : c.live <;>
        simp [visible,u,v,List.mapM_cons,h,l] <;> rfl
    rw [through ih e]

-- One-sided simulation: a successful full normalization suffices.
-- The projected result on either side includes possible projection errors.
theorem earlyEq {t u} (h : norm n t = .ok u) (d : Env) (k : Nat) :
    early d n k t = payload d k u := by
  induction n generalizing k t u with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [early.eq_def]
      cases e : step t with
      | some v =>
        rw [norm.eq_def] at h
        simp only [e] at h ⊢
        exact ih h _
      | none =>
        simp only [e]
        cases t <;> try (rw [h]; rfl)
        case intro key j xs =>
          rw [norm.eq_def] at h
          simp only [e,bindOK,pureOK] at h
          obtain ⟨ys,l,_,rfl,last⟩ := h
          cases last
          exact nodeEq (fun p => ih p k) l key j
        case pack s x y =>
          rw [norm.eq_def] at h
          simp only [e,bindOK,pureOK] at h
          obtain ⟨s',hs,x',hx,y',hy,_,rfl,last⟩ := h
          cases last
          simp only [hs]
          have p := pairEq (fun p => ih p k) hx hy s'
          cases s' <;> exact p

theorem replayEq {a t} (r : Replay d a t) (k) :
    early d r.fuel k (expanded d t) = payload d k r.term :=
  earlyEq r.computed d k

private theorem replayFuel {a t r} (ok : replay d a t n = .ok r) : r.fuel = n := by
  unfold replay at ok
  simp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · split at ok
    · contradiction
    · cases ok; rfl
  · contradiction

private theorem resultFuel {q t r} (ok : evaluate d q t n = .ok r) : r.fuel = n := by
  unfold evaluate at ok
  split at ok
  · split at ok
    · contradiction
    · simp only [bindOK,pureOK] at ok
      obtain ⟨r,h,rfl⟩ := ok
      exact replayFuel h
  · contradiction

theorem observed {a t v} (ok : observe d a t n = .ok v) :
    early d n n (expanded d t) = .ok v := by
  unfold observe at ok
  rw [bindOK] at ok
  obtain ⟨r,e,h⟩ := ok
  have p := replayEq r.toReplay n
  rw [resultFuel e] at p
  exact p.trans h

#print axioms earlyEq
#print axioms observed
end UK3.Observation
