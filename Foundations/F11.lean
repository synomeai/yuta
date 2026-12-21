import Foundations.F10

namespace Yuta.F11
open Research K76 K80 K7 Mixed
variable {I : Type} {J : Interface I} {i : I} {S V : I → Type} {E Z : Type}
  {c : J.Cmd i} {k : ∀ r : J.Reply c, Comp J V (J.next c r)}

-- Static checking quantifies over the response. A dynamic step supplies
-- the particular response, event and new state all from the same transition.
theorem resume (h : Handler J S V E Z) (cost : Cost J n)
    (post : ∀ j, V j → Demand n → Prop)
    (all : Every cost post (.ask c k))
    (step : h.step c s = some ⟨r,event,next⟩) :
    Every cost (fun j x d => post j x (plus (cost c r) d)) (k r) ∧
    run h (.ask c k) s = (run h (k r) next).map (prepend event) := by
  refine ⟨all.2 r,?_⟩
  rw [K76.run,step]

-- The resource claim for a selected branch follows from the universal
-- one even when the cost of supplying the reply depends on that reply.
theorem residual (G : Mixed.Env n) (cost : Cost J n)
    (all : Every cost (fun _ _ v => OK G v) (.ask c k)) (r : J.Reply c) :
    Every cost (fun _ _ d => OK G (plus (cost c r) d)) (k r) :=
  all.2 r

-- Where a typed K7 reply representation exists, ordinary substitution
-- specializes the body. This is a typing result only.
theorem plugReply {Γ : Ctx n} {A : Term n} {t T : Term (n+1)}
    (body : Has (.bind Γ b A) t T) (encode : J.Reply c → Term n)
    (typed : ∀ r, Has Γ (encode r) A) (r : J.Reply c) :
    Has Γ (inst t (encode r)) (inst T (encode r)) :=
  body.subst (plug (typed r))

open F9
theorem noPrediction : ¬∃ x : Bool, ∀ flag : Bool,
    (run (echo flag) poll ()).map Prod.snd = some x := by
  rintro ⟨x,h⟩
  have a : some false = some x := h false
  have b : some true = some x := h true
  exact Bool.false_ne_true (Option.some.inj (a.trans b.symm))

def twice : Comp bit (fun _ => Bool × Bool) () :=
  .ask () fun a => .ask () fun b => .ret (a,b)
def toggle : Handler bit (fun _ => Bool) (fun _ => Bool × Bool) Bool (Bool × Bool) where
  step _ s := some ⟨s,s,!s⟩
  finish x _ := x

theorem variableAnswer :
    run toggle twice false = some ([false,true],false,true) ∧
    ¬ ∃ x : Bool, (run toggle twice false).map Prod.snd = some (x,x) := by
  refine ⟨rfl,?_⟩
  rintro ⟨x,h⟩
  cases x <;> contradiction

-- Selecting an inexpensive response is not a proof for the other path.
def spend : Cost bit 1 := fun _ r _ => if (show Bool from r) then 1 else 0
def linear : Mixed.Env 1 := fun _ => .linear
theorem incomplete : ¬ Every spend (fun _ _ v => OK linear v) poll := by
  intro h
  have bad : OK linear (plus (spend (i := ()) () false) nilD) := h.2 false
  have e := bad.1 0 0
  contradiction
end Yuta.F11

namespace Yuta.F11
open Research K76 K80 Mixed
variable {I : Type} {J : Interface I} {S V : I → Type} {E Z : Type}

-- Instrument exactly the transition that provided the answer. Replaying
-- the operation to measure its cost would be a different interaction.
def meter (h : Handler J S V E Z) (cost : Cost J n) :
    Handler J S V (E × Demand n) Z where
  step c s := do
    let ⟨r,e,t⟩ ← h.step c s
    return ⟨r,(e,cost c r),t⟩
  finish := h.finish

def total : List (E × Demand n) → Demand n
  | [] => nilD
  | (_,v)::xs => plus v (total xs)

theorem measured (h : Handler J S V E Z) (cost : Cost J n)
    (p : Comp J V i) (s : S i) (post : ∀ j, V j → Demand n → Prop)
    (all : Every cost post p) (ok : run h p s = some (tr,z)) :
    ∃ log j, ∃ (x : V j) (t : S j),
      run (meter h cost) p s = some (log,z) ∧ log.map Prod.fst = tr ∧
      h.finish x t = z ∧ post j x (total log) := by
  induction p generalizing tr post with
  | ret x =>
    rw [run] at ok
    cases ok
    exact ⟨[],_,x,s,rfl,rfl,rfl,all⟩
  | ask c k ih =>
    rw [run] at ok
    cases step : h.step c s with
    | none => rw [step] at ok; contradiction
    | some u =>
      obtain ⟨r,e,t⟩ := u
      rw [step] at ok
      change (run h (k r) t).map (prepend e) = _ at ok
      cases next : run h (k r) t with
      | none => rw [next] at ok; contradiction
      | some result =>
        obtain ⟨tail,y⟩ := result
        rw [next] at ok
        cases ok
        obtain ⟨log,j,x,state,runEq,events,fin,safe⟩ :=
          ih r t (fun j x d => post j x (plus (cost c r) d)) (all.2 r) next
        refine ⟨(e,cost c r)::log,j,x,state,?_,by simp [events],fin,safe⟩
        rw [run]
        simp only [meter,step] at *
        change (run _ _ _).map (prepend (e,cost c r)) = _
        rw [runEq]; rfl
end Yuta.F11
