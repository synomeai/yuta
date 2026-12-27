import Yuta.Surface.ReadLambda

namespace Surface.Reread.Judgement
open UK2 UK3
open Derivation (Plug)

variable {S : Scope} {L J : String → Prop} {θ η : SigMap} {v : View} {c d : Case}
  {n : Nat} {t r : Expr}

theorem Redex.observed (h : Begin S L θ v c) (a : Advance S L θ c J η d)
    (e : Redex S L θ v c t J η r) :
    ∃ C, ∃ f : Waiting, ∃ x y X B, Plug C ∧ t = C (.app (.global f.name) x) ∧
      r = C y ∧ Observed S θ f x X B (η.act y) := by
  obtain ⟨C,f,x,y,k,m,X,B,p,rfl,rfl,i,ty,arg,res⟩ := e
  exact ⟨_,_,_,_,_,_,p,rfl,rfl,res.observed h i ty arg a⟩

theorem Redex.wrap {C : Expr → Expr} (e : Redex S L θ v c t J η r)
    (p : ∀ D, Plug D → Plug (fun u => C (D u))) :
    Redex S L θ v c (C t) J η (C r) := by
  obtain ⟨D,f,x,y,k,m,X,B,q,rfl,rfl,rest⟩ := e
  exact ⟨_,f,x,y,k,m,X,B,p D q,rfl,rfl,rest⟩

abbrev Head (S : Scope) (L : String → Prop) (θ : SigMap) (v : View) (c : Case) (t : Expr) :
    Post (Option Expr) := fun J η r => ∀ y, r = some y → Redex S L θ v c t J η y

theorem wrapHead (h : Run S L θ v c (goesOn n t) (Head S L θ v c t)) (C : Expr → Expr)
    (p : ∀ D, Plug D → Plug (fun u => C (D u))) :
    Run S L θ v c (do return (← goesOn n t).map C) (Head S L θ v c (C t)) := by
  refine h.bind fun r _ _ _ a post => .pure a.stage ?_
  intro y eq
  cases r <;> cases eq
  exact (post _ rfl).wrap p

private theorem onCall {key x f} (ih : CalledRule S n) (h : Begin S L θ v c)
    (dom : Focused S L θ v c (.app (.global key) x))
    (hit : c.waiting.find? (·.name == key) = some f) :
    Run S L θ v c (do return some (← called n f x)) (Head S L θ v c (.app (.global key) x)) := by
  by_cases pi : ∃ k b A B, settle f.type v c = .ok (.pi k b A B,c)
  · obtain ⟨k,m,X,B,ty⟩ := pi
    have arg := dom .head hit ty
    have i := List.mem_of_find?_eq_some hit
    have hitName := List.find?_some hit
    have eq : f.name = key := eq_of_beq hitName
    subst key
    refine (ih h f x k m X B i ty arg).bind fun y _ _ _ a post => .pure a.stage ?_
    intro r eq
    cases eq
    exact ⟨id,f,x,y,k,m,X,B,.hole,rfl,rfl,i,ty,arg,post⟩
  have fail : Run S L θ v c (called n f x) (fun _ _ _ => False) := by
    cases n with
    | zero => exact True.intro
    | succ n =>
      unfold called
      split
      · refine Run.quiet (Quiet.settle _) fun a q => ?_
        split
        · rename_i k b A B
          exfalso
          apply pi
          refine ⟨k,b,A,B,?_⟩
          change ofE (settleIn v.w.defs c.facts f.type) v c = _
          rw [q]; rfl
        · exact True.intro
      · exact True.intro
  exact fail.bind fun _ _ _ _ _ no => no.elim

theorem fundamentalGoesOn (call : CalledRule S n) (ih : GoesOnRule S n) :
    GoesOnRule S (n+1) := by
  intro L θ v c h t dom
  rw [goesOn.eq_def]
  cases t <;> dsimp only <;> try exact .pure h.toStage (fun _ e => by cases e)
  case app f x =>
    have rest := wrapHead (ih h f (fun p => dom (.app p))) (fun y => y.app x) (fun _ p => .app p)
    split
    · refine Run.quiet Quiet.get fun _ eq => ?_
      subst eq
      split
      · rename_i hit
        exact onCall call h dom hit
      · exact rest
    · exact rest
  case elim k i m bs x =>
    exact wrapHead (ih h x (fun p => dom (.elim p))) (.elim k i m bs ·) (fun _ p => .elim p)
  case split x m b =>
    exact wrapHead (ih h x (fun p => dom (.split p))) (.split · m b) (fun _ p => .split p)

theorem fundamentalReached (step : GoesOnRule S n) (ih : ReachedRule S n) :
    ReachedRule S (n+1) := by
  intro L θ v c h t path
  rw [reached]
  refine Run.quiet (Quiet.settle _) fun u q => ?_
  have g := h.localHere.good
  have eq := settleSame g.right.names.closed g.right.defs g.facts q
  refine Run.quiet (Quiet.waits _) fun w e => ?_
  cases w
  · exact .pure h.toStage (.done eq (.refl _ _) (fun _ i => i))
  obtain ⟨dom,next⟩ := path u q e.symm
  refine (step h u dom).bindRun fun r d J η run a val => ?_
  cases r with
  | none => exact .pure a.stage (.done eq a.ext a.grow.sub)
  | some r =>
    have red := val _ rfl
    exact (ih (a.begin_ h) r (next r d J η run a red)).weaken
      (fun _ _ _ tail => .step eq red a tail)

#print axioms Redex.observed
#print axioms fundamentalGoesOn
#print axioms fundamentalReached
end Surface.Reread.Judgement
