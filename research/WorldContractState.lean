import research.WorldContractEvidence
import research.WorldHistoryCompose
import research.CheckerUsageMatrix
import research.ResourcesDemandAnalysis
import research.PrinciplesOrigins
namespace Z5Type.State
variable {S A B : Type}
abbrev Cmd (S A : Type) := S → Option (A × S)
def wp (c : Cmd S A) (Q : A → S → Prop) (s : S) :=
  ∃ a t, c s = some (a,t) ∧ Q a t
def seq (c : Cmd S A) (f : A → Cmd S B) : Cmd S B :=
  fun s => (c s).bind fun r => f r.1 r.2
theorem wpSeq (c : Cmd S A) (f : A → Cmd S B) (Q : B → S → Prop) (s : S) :
    wp (seq c f) Q s ↔ wp c (fun a => wp (f a) Q) s := by
  constructor
  · rintro ⟨b,t,e,q⟩
    unfold seq at e
    cases h : c s with
    | none => rw [h] at e; contradiction
    | some r => rw [h] at e; exact ⟨r.1,r.2,h,b,t,e,q⟩
  · rintro ⟨a,u,h,b,t,e,q⟩
    exact ⟨b,t,by unfold seq; rw [h]; exact e,q⟩

-- Same transition both as a specification of an existing command and
-- as an executable function on the admissible states.
abbrev Legal (P : S → Prop) (Q : S → A → S → Prop) (c : Cmd S A) :=
  ∀ s, P s → wp c (Q s) s
abbrev Program (P : S → Prop) (Q : S → A → S → Prop) :=
  (s : {x // P x}) → {r : A × S // Q s.val r.1 r.2}
variable {P : S → Prop} {Q : S → A → S → Prop}

-- Executable extraction from the command, with no classical choice.
def extract (c : Cmd S A) (h : Legal P Q c) : Program P Q := fun s =>
  match e : c s.val with
  | none => False.elim (by
      obtain ⟨_,_,k,_⟩ := h _ s.property
      rw [e] at k; contradiction)
  | some r => ⟨r,by
      obtain ⟨a,t,k,q⟩ := h _ s.property
      have eq := Option.some.inj (e.symm.trans k)
      rw [eq]; exact q⟩

theorem agrees (c : Cmd S A) (h : Legal P Q c) (s : {x // P x}) :
    c s.val = some (extract c h s).val := by
  unfold extract
  split
  · obtain ⟨_,_,k,_⟩ := h _ s.property
    simp_all
  · assumption

theorem corresponds (c : Cmd S A) :
    Legal P Q c ↔ ∃ p : Program P Q, ∀ s, c s.val = some (p s).val := by
  constructor
  · exact fun h => ⟨extract c h,agrees c h⟩
  · rintro ⟨p,e⟩ s hs
    let x : {x // P x} := ⟨s,hs⟩
    exact ⟨_,_,e x,(p x).property⟩

theorem replace (c d : Cmd S A) :
    (∀ Q : S → A → S → Prop, Legal P Q c → Legal P Q d) ↔
    (Legal P (fun _ _ _ => True) c → ∀ s, P s → d s = c s) := by
  constructor
  · intro h hc s hs
    have e : Legal P (fun x a t => c x = some (a,t)) c := by
      intro x hx
      obtain ⟨a,t,k,_⟩ := hc x hx
      exact ⟨a,t,k,k⟩
    obtain ⟨_,_,l,r⟩ := h _ e s hs
    exact l.trans r.symm
  · intro h R hc s hs
    have total : Legal P (fun _ _ _ => True) c := by
      intro x hx
      obtain ⟨a,t,k,_⟩ := hc x hx
      exact ⟨a,t,k,trivial⟩
    unfold wp
    rw [h total s hs]
    exact hc s hs

-- Changing the unmentioned frame can satisfy a weaker state predicate.
abbrev Mem := Bool × Bool
def write (s : Mem) : Option (Unit × Mem) := some ((),true,s.2)
def smash (_ : Mem) : Option (Unit × Mem) := some ((),true,false)
def localPost (_ : Mem) (_ : Unit) (t : Mem) := t.1 = true
def framed (s : Mem) (a : Unit) (t : Mem) := localPost s a t ∧ t.2 = s.2
theorem frame :
    Legal (fun _ => True) localPost smash ∧ Legal (fun _ => True) framed write ∧
    ¬ Legal (fun _ => True) framed smash := by
  refine ⟨fun _ _ => ⟨_,_,rfl,rfl⟩,fun _ _ => ⟨_,_,rfl,rfl,rfl⟩,?_⟩
  intro h
  obtain ⟨a,t,e,_,k⟩ := h (false,true) trivial
  cases e; contradiction

#print axioms agrees
end Z5Type.State
