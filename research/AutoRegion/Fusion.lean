import SourceRule
import Cut

/-! Eliminate a known scrutinee before destination passing. The RHS uses
ordinary applications, so no new binder, substitution or runtime primitive
is needed. Only operate on checked, already erased function bodies. -/
namespace AutoRegion.Fusion
open Surface.Machine UK2 UK3

-- Derive the replacement at the dependent term level before reasoning
-- about erased code. Use the kernel's own step and subject reduction.
theorem sourceRow {d g key routes motive arms j xs arm ty}
    (sig : Param.Tidy d)
    (typed : Param.Types d g (.elim key routes motive arms (.intro key j xs)) ty)
    (row : routes[j]? = some (List.replicate xs.length false))
    (chosen : arms[j]? = some arm) :
    step (.elim key routes motive arms (.intro key j xs)) = some (xs.foldl Expr.app arm) ∧
    Param.Types d g (xs.foldl Expr.app arm) ty := by
  have flat : inputs key routes motive arms xs (List.replicate xs.length false) = xs := by
    clear typed row
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [inputs,List.replicate_succ] using congrArg (List.cons x) ih
  have len : (List.replicate xs.length false).length = xs.length := by simp
  have stepEq := UK3.dispatch (id := key) (m := motive) chosen row len
  rw [flat] at stepEq
  exact ⟨stepEq,(SourceRule.contract (K := id) sig typed (fun p => p) stepEq).2⟩

theorem sourcePair {d g s x y motive b ty} (sig : Param.Tidy d)
    (typed : Param.Types d g (.split (.pack s x y) motive b) ty) :
    Param.Types d g (UK2.subst [y,x] b) ty :=
  (SourceRule.contract (K := id) sig typed (fun p => p) rfl).2

theorem more {n m : Nat} (le : n ≤ m) (g c) :
    Keeps (evalAt n g c) (evalAt m g c) :=
  keepsUpto (fun k => (evalNext k).1 g c) le

-- Machine counterpart of Red.iota for a nonrecursive row of arbitrary
-- width. Applying an arm uses every actual once in the original frame.
theorem applyFields {n g xs vs arm f v m k} {again : Value → E Value}
    (fields : List.mapM (evalAt n g) xs = .ok vs)
    (branch : evalAt k g arm = .ok f) (base : n ≤ k)
    (result : feed (enter (evalAt n)) again f (vs.zip (List.replicate xs.length false)) = .ok v)
    (enough : k + xs.length ≤ m) :
    evalAt m g (xs.foldl Code.call arm) = .ok v := by
  induction xs generalizing vs arm f k with
  | nil =>
    simp [pureOK] at fields
    subst vs
    simp [feed,pureOK] at result
    subst v
    exact more enough g arm _ branch
  | cons x xs ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at fields
    obtain ⟨a,hx,rest,hr,rfl⟩ := fields
    simp only [List.length_cons,List.replicate_succ,List.zip_cons_cons,
      feed,Bool.false_eq_true,ite_false,bindOK] at result
    obtain ⟨b,call,tail⟩ := result
    -- The iterated head has one additional layer of application.
    change evalAt m g (xs.foldl Code.call (.call arm x)) = .ok v
    apply ih hr (k := k+1) (f := b) _ (by omega) tail (by simp at enough; omega)
    rw [evalAt.eq_def]
    refine bindOK.mpr ⟨f,branch,bindOK.mpr ⟨a,more base g x a hx,?_⟩⟩
    cases f with
    | fn => exact more base _ _ _ call
    | _ => exact call

-- In a nonrecursive row, the same computation gives either a call spine
-- in the caller (Fusion), or an extended symbolic environment (Cross).
theorem localCall {n g xs vs arm v m} {again : Cut.K}
    (fields : List.mapM (evalAt n g) xs = .ok vs)
    (ev : Cut.row n g arm (List.replicate xs.length false) vs again = .ok v)
    (enough : n + xs.length ≤ m) :
    evalAt m g (xs.foldl Code.call arm) = .ok v := by
  obtain ⟨f,e,r⟩ := bindOK.mp ev
  exact applyFields fields e (Nat.le_refl _) r enough

theorem knownRow {rs arms j xs k arm}
    (route : rs[j]? = some (List.replicate xs.length false))
    (atArm : arms[j]? = some arm) (n g v)
    (ev : evalAt n g (.elim rs arms (.node k j xs)) = .ok v) :
    evalAt (n + (xs.length - 2)) g (xs.foldl Code.call arm) = .ok v := by
  match n with
  | 0 => contradiction
  | 1 => simp [evalAt,bindOK] at ev
  | n+2 =>
    simp only [evalAt.eq_def (n+2),evalAt.eq_def (n+1),bindOK,pureOK] at ev
    obtain ⟨_,⟨vs,fields,rfl⟩,dispatch⟩ := ev
    rw [Cut.select route atArm] at dispatch
    exact localCall fields dispatch (by omega)

-- Red.pair substitutes [right,left]. Two immediate binders install exactly
-- the same slots without copying the expressions or shifting any variables.
theorem splitPair (l r x y b) :
    Optimize.Refines (.split (.pair l r x y) b) (.call (.call (.fn (.fn b)) x) y) := by
  intro n g v ev
  match n with
  | 0 => contradiction
  | 1 => simp [evalAt,bindOK] at ev
  | n+2 =>
    simp only [evalAt.eq_def (n+2),evalAt.eq_def (n+1),bindOK,pureOK] at ev
    obtain ⟨_,⟨a,hx,c,hy,rfl⟩,result⟩ := ev
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [evalAt.eq_def (n+3),evalAt.eq_def (n+2),bindOK]
      exact ⟨Value.fn (a::g) b,⟨Value.fn g (.fn b),by simp [evalAt,pureOK],a,hx,
        by simp [enter,evalAt,pureOK]⟩,c,(evalNext _).1 _ _ _ hy,by
          simp only [enter,evalAt.eq_def (n+2)]; exact result⟩

-- "extra" bounds the extra depth of a single application spine. The node
-- evaluation and dispatch already pay for two layers. At extra = 0 this
-- is a standard same-depth Optimize rule.
def reduce (extra : Nat) : Code → Code
  | .split (.pair _ _ x y) b => .call (.call (.fn (.fn b)) x) y
  | .elim routes arms (.node k j xs) =>
    match routes[j]?,arms[j]? with
    | some bits,some arm =>
      if bits = List.replicate xs.length false ∧ xs.length ≤ extra + 2 then
        xs.foldl Code.call arm
      else .elim routes arms (.node k j xs)
    | _,_ => .elim routes arms (.node k j xs)
  | c => c

def Preserves (d : Nat) (a b : Code) :=
  ∀ n g, Keeps (evalAt n g a) (evalAt (n+d) g b)

theorem reduce_safe (d a) : Preserves d a (reduce d a) := by
  intro n g v ev
  unfold reduce
  split
  · exact more (Nat.le_add_right _ d) _ _ v (splitPair _ _ _ _ _ n g v ev)
  · split
    · split
      · apply more _ g _ v (knownRow _ _ n g v ev)
        all_goals first | assumption | omega | grind
      · exact more (Nat.le_add_right _ d) _ _ v ev
    · exact more (Nat.le_add_right _ d) _ _ v ev
  · exact more (Nat.le_add_right _ d) _ _ v ev

open Optimize (descend)

-- Same traversal as Optimize.descend_safe. A change to a lambda body is
-- legal only at a visible application. No returned closure is rewritten.
theorem descend_more (d : Nat) (f : Code → Code) (h : ∀ a, Preserves d a (f a)) (a) :
    Preserves d a (descend f a) := by
  intro n g
  cases n with
  | zero => exact fun _ e => absurd e nofun
  | succ n =>
    rw [Nat.succ_add]
    have call : ∀ v x, Keeps (enter (evalAt n) v x) (enter (evalAt (n+d)) v x) := by
      intro v x
      cases v with
      | fn => exact more (Nat.le_add_right _ d) _ _
      | _ => exact .refl
    cases a with
    | slot | absent | fn => exact more (by omega) _ _
    | pair =>
      simp only [descend,evalAt.eq_def (n+1),evalAt.eq_def (n+d+1)]
      exact (h _ n g).bind fun _ => (h _ n g).bind fun _ => .refl
    | split =>
      simp only [descend,evalAt.eq_def (n+1),evalAt.eq_def (n+d+1)]
      refine (h _ n g).bind fun v => ?_
      cases v with
      | pair => exact h _ n _
      | _ => exact .refl
    | elim =>
      simp only [descend,evalAt.eq_def (n+1),evalAt.eq_def (n+d+1)]
      exact (h _ n g).bind fun v =>
        keepsUpto (fun k => (evalNext k).2 g _ _ v) (Nat.le_add_right _ d)
    | node k j xs =>
      simp only [descend,evalAt.eq_def (n+1),evalAt.eq_def (n+d+1),List.mapM_map]
      exact (Keeps.mapM (fun c => h c n g) xs).bind fun _ => .refl
    | call u x =>
      simp only [descend,evalAt.eq_def (n+1),evalAt.eq_def (n+d+1)]
      cases u with
      | fn b =>
        cases n with
        | zero => exact fun _ e => absurd e nofun
        | succ m =>
          simp only [Nat.succ_add,evalAt.eq_def (m+1),evalAt.eq_def (m+d+1),pure_bind,enter]
          have hx := h x (m+1) g
          have hb := h b (m+1)
          rw [Nat.succ_add] at hx hb
          exact hx.bind fun v => hb (v::g)
      | _ => exact (h _ n g).bind fun v => (h x n g).bind fun w => call v w

-- Reuse the existing identity/constant and pair-projection rules. They
-- can expose a constructor to its enclosing match. One bottom-up walk.
def pass (d : Nat) : Nat → Code → Code
  | 0,a => a
  | depth+1,a =>
    let inner := Optimize.sweep Optimize.rules (descend (pass d depth) a)
    Optimize.argument.apply (reduce d inner)

theorem pass_safe (d depth a) : Preserves (depth*d) a (pass d depth a) := by
  induction depth generalizing a with
  | zero => simp [Preserves,pass,Keeps.refl]
  | succ depth ih =>
    intro n g v ev
    have child := descend_more _ _ ih a n g v ev
    have inner := Optimize.sweep_safe Optimize.rules _ _ g v child
    have root := reduce_safe d _ _ g v inner
    simp only [Nat.succ_mul,← Nat.add_assoc,pass]
    exact Optimize.argument.safe _ _ g v root

-- Independently of the chosen bounds, two successful runs agree.
theorem agree (d depth a n m g) :
    Agree (evalAt n g a) (evalAt m g (pass d depth a)) := by
  intro v w ev ew
  have r := pass_safe d depth a n g v ev
  exact Except.ok.inj ((more (Nat.le_max_left _ m) _ _ _ r).symm.trans
    (more (Nat.le_max_right (n+depth*d) _) _ _ _ ew))

-- Only a saturated entry is opened. Never rewrite an escaping closure.
def prepare (d depth : Nat) : Nat → Code → Code
  | 0,c => pass d depth c
  | n+1,.fn b => .fn (prepare d depth n b)
  | _,c => c

def invoke (n : Nat) (g xs : List Value) (c : Code) : E Value := do
  feed (enter (evalAt n)) (fun _ => pure .absent) (← evalAt n g c) (xs.map (·,false))

theorem invokeMore {n m : Nat} (le : n ≤ m) (g xs c) :
    Keeps (invoke n g xs c) (invoke m g xs c) := by
  apply (more le g c).bind
  intro f
  refine Keeps.feed ?_ (fun _ => .refl) _ f
  intro v x
  cases v with
  | fn => exact more le _ _
  | _ => exact .refl

theorem prepare_safe (d depth n g xs c) :
    Keeps (invoke n g xs c)
      (invoke (n+depth*d) g xs (prepare d depth xs.length c)) := by
  induction xs generalizing g c with
  | nil =>
    simpa [invoke,feed,prepare] using pass_safe d depth c n g
  | cons x xs ih =>
    cases c with
    | fn b =>
      cases n with
      | zero => intro v h; simp [invoke,evalAt,bindOK] at h
      | succ n =>
        simpa only [invoke,List.length_cons,prepare,List.map_cons,Nat.succ_add,
          evalAt.eq_def (n+1),evalAt.eq_def (n+depth*d+1),pure_bind,feed,
          Bool.false_eq_true,ite_false,enter] using ih (x::g) b
    | _ => exact invokeMore (Nat.le_add_right _ _) g _ _

theorem prepare_agree (d depth n m g xs c) :
    Agree (invoke n g xs c) (invoke m g xs (prepare d depth xs.length c)) := by
  intro v w ev ew
  have r := prepare_safe d depth n g xs c v ev
  exact Except.ok.inj ((invokeMore (Nat.le_max_left _ m) _ _ _ _ r).symm.trans
    (invokeMore (Nat.le_max_right (n+depth*d) _) _ _ _ _ ew))

#print axioms sourceRow
#print axioms sourcePair
#print axioms applyFields
#print axioms splitPair
#print axioms prepare_safe
#print axioms prepare_agree
#print axioms agree
end AutoRegion.Fusion
