import Tests.Native

namespace Surface.Machine.Native
open Yuta.Term
open Emission
open Emission.Closure (Fn Layer)

noncomputable abbrev body := model values

noncomputable def pack : Value → V
  | .absent => .absent
  | .pair l r x y => .pair l r (pack x) (pack y)
  | .node k i xs => .node k i (xs.map pack)
  | .fn g c => .fn (g.map pack) (body c)

theorem bindMap {α β γ δ : Type} {a : E α} {b : E β} {f : α → E γ} {g : β → E δ}
    {project : α → β} {out : γ → δ} (h : a.map project = b)
    (k : ∀ v, (f v).map out = g (project v)) : (a >>= f).map out = (b >>= g) := by
  subst b
  cases a with
  | error => rfl
  | ok v => exact k v

private theorem bindSame {a : E Value} {b : E V} {f : Value → E Value} {g : V → E V}
    (h : a.map pack = b) (k : ∀ v, (f v).map pack = g (pack v)) :
    (a >>= f).map pack = (b >>= g) := bindMap h k

theorem ignores_pack (v : Value) : ignores (pack v) = ShortCircuit.ignores v := by
  cases v with
  | fn g c =>
    rw [pack]
    cases c with
    | slot i => cases i <;> simp only [body,model] <;> rfl
    | node _ _ xs => cases xs <;> simp only [body,model] <;> rfl
    | call f x => cases f <;> simp only [body,model] <;> rfl
    | _ => simp only [body,model] <;> rfl
  | _ => rw [pack]; rfl

private theorem fieldsSame {call : Value → Value → E Value} {call' : V → V → E V}
    {again : Value → E Value} {again' : V → E V}
    (h : ∀ f x, (call f x).map pack = call' (pack f) (pack x))
    (a : ∀ x, (again x).map pack = again' (pack x))
    (f : Value) (xs : List Value) (bits : List Bool) :
    (ShortCircuit.fields call again f xs bits).map pack =
      ShortCircuit.feedWith ignores call' again' (pack f) (xs.map pack) bits := by
  induction xs generalizing f bits with
  | nil => rfl
  | cons x xs ih =>
    cases bits with
    | nil => rfl
    | cons r rs =>
      simp only [List.map_cons,ShortCircuit.fields,ShortCircuit.feedWith,Eval.fields,Eval.field]
      refine bindSame (h f x) fun u => ?_
      cases r
      · exact ih u rs
      · simp only [ite_true]
        refine bindSame ?_ fun y => bindSame (h u y) fun z => ih z rs
        rw [ignores_pack]
        split
        · exact congrArg Except.ok pack.eq_1
        · exact a x

private def Same (n : Nat) := ∀ g c,
  (ShortCircuit.evalAt n g c).map pack = run n (g.map pack) (body c)

private theorem enterSame {n} (h : Same n) (f x : Value) :
    (enter (ShortCircuit.evalAt n) f x).map pack = enter (run n) (pack f) (pack x) := by
  cases f with
  | fn g b => rw [pack]; exact h (x::g) b
  | _ => rw [pack]; exact congrArg Except.ok pack.eq_1

private theorem argsSame {n} (h : Same n) (g : List Value) (xs : List Code) :
    (xs.mapM (ShortCircuit.evalAt n g)).map (List.map pack) =
      (xs.map body).mapM (run n (g.map pack)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,← h,← ih]
    cases ShortCircuit.evalAt n g x <;> cases xs.mapM (ShortCircuit.evalAt n g) <;> rfl

private theorem call_eq (n : Nat) (g : G) (f x : Fn) :
    eval (n+1) g (.call f x) = Eval.binary (run n g) (enter (run n)) f x := by
  rw [eval]
  unfold Eval.binary run
  cases e : openBody f <;> try rfl
  cases n with
  | zero => rfl
  | succ n => rfl

private theorem body_call (f x : Code) :
    openBody (body (.call f x)) = .call (body f) (body x) := by cases f <;> simp only [body,model] <;> rfl

theorem simulation (n : Nat) : Same n ∧ ∀ g rs bs v,
    (ShortCircuit.dispatchAt n g rs bs v).map pack =
      dispatch n (g.map pack) rs (bs.map body) (pack v) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨go,arm⟩ := ih
    constructor
    · intro g c
      rw [ShortCircuit.evalAt,evalWith.eq_def ShortCircuit.fields (n+1)]
      cases c <;> simp only [Code.layer,run,body,model]
      case absent => exact congrArg Except.ok pack.eq_1
      case slot i =>
        have eq := lookupSlot_map pack g .absent i
        rw [pack.eq_1] at eq
        exact congrArg Except.ok eq.symm
      case fn b => exact congrArg Except.ok (pack.eq_4 ..)
      case call f x =>
        rw [openBody, show (model values (.call f x)).apply [] = _ from body_call f x,call_eq]
        exact bindSame (go g f) fun u => bindSame (go g x) (enterSame go u)
      case pair l r x y =>
        exact bindSame (go g x) fun a => bindSame (go g y) fun b =>
          congrArg Except.ok (pack.eq_2 ..)
      case split x b =>
        refine bindSame (go g x) fun v => ?_
        cases v with
        | pair _ _ a z => rw [pack]; exact go (z::a::g) b
        | _ => rw [pack]; exact congrArg Except.ok pack.eq_1
      case node k i xs =>
        refine bindMap (argsSame go g xs) fun vs => ?_
        exact congrArg Except.ok (pack.eq_3 ..)
      case elim rs bs x => exact bindSame (go g x) (arm g rs bs)
    · intro g rs bs v
      cases v with
      | node k i xs =>
        simp only [ShortCircuit.dispatchAt,dispatchWith.eq_def ShortCircuit.fields (n+1),pack,dispatch,
          Eval.select,List.getElem?_map]
        cases rs[i]? <;> cases bs[i]? <;> try exact congrArg Except.ok pack.eq_1
        exact bindSame (go g _) fun f => fieldsSame (enterSame go) (arm g rs bs) f xs _
      | _ => rw [pack]; exact congrArg Except.ok pack.eq_1

theorem ready (f : Fragment) (n : Nat) (g : List Value) :
    (ShortCircuit.evalAt n g f.code).map pack = run n (g.map pack) (f.build values) := by
  rw [f.correct]; exact (simulation n).1 g _

end Surface.Machine.Native
