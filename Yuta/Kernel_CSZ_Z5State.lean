import Yuta.Kernel_CSZ_Z5

namespace Z5Type.State
open Yuta.Foundation
variable {S A B : Type}
abbrev Cmd (S A : Type) := S → Option (A × S)
abbrev wp (c : Cmd S A) (Q : A → S → Prop) := OutcomeWP.pre c (Function.uncurry Q)
def seq (c : Cmd S A) (f : A → Cmd S B) : Cmd S B :=
  fun s => (c s).bind (Function.uncurry f)
theorem wpSeq (c : Cmd S A) (f : A → Cmd S B) (Q : B → S → Prop) (s : S) :
    wp (seq c f) Q s ↔ wp c (fun a => wp (f a) Q) s :=
  OutcomeWP.bind c (Function.uncurry f) (Function.uncurry Q) s

-- Same transition both as a specification of an existing command and
-- as an executable function on the admissible states.
abbrev Legal (P : S → Prop) (Q : S → A → S → Prop) (c : Cmd S A) :=
  ∀ s, P s → wp c (Q s) s
abbrev Program (P : S → Prop) (Q : S → A → S → Prop) :=
  (s : {x // P x}) → {r : A × S // Q s.val r.1 r.2}
variable {P : S → Prop} {Q : S → A → S → Prop}

theorem legal_iff (c : Cmd S A) :
    Legal P Q c ↔ (Z5.Contract.mk P (fun s => Function.uncurry (Q s))).ok
      (fun s r => c s = some r) :=
  ⟨fun h s hs => (OutcomeWP.relational c _ s).mp (h s hs),
   fun h s hs => (OutcomeWP.relational c _ s).mpr (h s hs)⟩

-- Executable extraction from the command, with no classical choice.
def extract (c : Cmd S A) (h : Legal P Q c) : Program P Q := fun s =>
  have ok := (legal_iff c).mp h _ s.property
  have runs : (c s.val).isSome = true := by
    obtain ⟨r,e⟩ := ok.1
    exact congrArg Option.isSome e
  ⟨_,ok.2 _ (Option.some_get runs).symm⟩

theorem agrees (c : Cmd S A) (h : Legal P Q c) (s : {x // P x}) :
    c s.val = some (extract c h s).val := (Option.some_get _).symm

theorem corresponds (c : Cmd S A) :
    Legal P Q c ↔ ∃ p : Program P Q, ∀ s, c s.val = some (p s).val := by
  constructor
  · exact fun h => ⟨extract c h,agrees c h⟩
  · rintro ⟨p,e⟩ s hs
    let x : {x // P x} := ⟨s,hs⟩
    exact ⟨_,e x,(p x).property⟩

theorem replace (c d : Cmd S A) :
    (∀ Q : S → A → S → Prop, Legal P Q c → Legal P Q d) ↔
    (Legal P (fun _ _ _ => True) c → ∀ s, P s → d s = c s) := by
  constructor
  · intro h hc s hs
    have e : Legal P (fun x a t => c x = some (a,t)) c :=
      fun x hx => ⟨_,agrees c hc ⟨x,hx⟩,agrees c hc ⟨x,hx⟩⟩
    obtain ⟨_,l,r⟩ := h _ e s hs
    exact l.trans r.symm
  · intro h R hc s hs
    have total : Legal P (fun _ _ _ => True) c :=
      fun x hx => ⟨_,agrees c hc ⟨x,hx⟩,trivial⟩
    obtain ⟨r,e,q⟩ := hc s hs
    exact ⟨r,(h total s hs).trans e,q⟩

-- Changing the unmentioned frame can satisfy a weaker state predicate.
abbrev Mem := Bool × Bool
def write (s : Mem) : Option (Unit × Mem) := some ((),true,s.2)
def smash (_ : Mem) : Option (Unit × Mem) := some ((),true,false)
def localPost (_ : Mem) (_ : Unit) (t : Mem) := t.1 = true
theorem frame :
    let framed := fun (s : Mem) (a : Unit) (t : Mem) => localPost s a t ∧ t.2 = s.2
    Legal (fun _ => True) localPost smash ∧ Legal (fun _ => True) framed write ∧
    ¬ Legal (fun _ => True) framed smash := by
  intro framed
  refine ⟨fun _ _ => ⟨_,rfl,rfl⟩,fun _ _ => ⟨_,rfl,rfl,rfl⟩,?_⟩
  intro h
  obtain ⟨⟨a,t⟩,e,_,k⟩ := h (false,true) trivial
  cases e; contradiction

#print axioms agrees
end Z5Type.State
