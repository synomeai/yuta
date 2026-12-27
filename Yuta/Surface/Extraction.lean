import Yuta.Surface.Preservation
import Yuta.Surface.Paths

/-! Connecting a complete comparison to a closed source derivation. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open _root_.Param (Sig)

variable {s : Sig} {M : Marks} {all : List Module} {L : String → Prop}
  {v : View} {c : Case} {θ : SigMap} {home : String} {K : Nat}

def language (s : Sig) (M : Marks) (v : View) (θ : SigMap) : Language :=
  ⟨s,M,fun x t a => ∃ f, Names v x f ∧ t = θ.act (.global f.key) ∧ a = θ.act f.ty⟩

def inputs (θ : SigMap) (Γ : Context) : Context :=
  Γ.map fun (x,t,a) => (x,θ.act t,θ.act a)

def facts (θ : SigMap) (fs : Facts) : Facts :=
  fs.map fun (x,y) => (θ.act x,θ.act y)

theorem factsTrue {fs} (h : Holds θ fs) : TrueAt (facts θ fs) := by
  intro p mem
  obtain ⟨q,i,rfl⟩ := List.mem_map.mp mem
  exact h q i

theorem globals (h : Knows s M all home K θ v) :
    Globals (language s M v θ) all home K := by
  rintro x t a ⟨f,nm,rfl,rfl⟩ p ts N J w le ev
  exact (h x f nm).2 p ts N J w le ev

theorem values {ρ Γ} (h : Reread.Env s M all K θ ρ Γ) :
    Values (language s M v θ) all K ρ (inputs θ Γ) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih

/-- No evaluation hypothesis or semantic conclusion about the source. -/
def Extracts (s : Sig) (M : Marks) (fragment : View → Syn → Expr → Prop) : Prop :=
  ∀ {v c L θ p name e a t y}, Here s M L θ v c → c.waiting = [] →
    IsTy s (One θ) L a → In L 0 t →
    everywhere 256 (sameBody p name e a t) v c = .ok y → fragment v e a →
    Reads (language s M v θ) (facts θ c.facts) (inputs θ v.vars) e (θ.act t) (θ.act a)

theorem Extracts.bodies {fragment} (h : Extracts s M fragment) : BodyRule s M all fragment := by
  intro v c L θ p name e a t y home K N ρ w H st ka kt ok frag seen ev
  exact (h H st ka kt ok frag).sound (factsTrue H.good.facts)
    (globals seen.knows) (values seen.env) ev

/-- A successful one-step comparison supplies a source term and the comparison
with its representative. A split only needs a covering family of continuations.
The relation I records which closed inputs a case describes. -/
structure Steps (D : Language) (Γ : Context) (e : Syn) (t a : Expr)
    (x : R Unit) (v : View) (I : Case → Facts → Prop) : Prop where
  returned : ∀ {c Φ r}, I c Φ → x v c = .ok r →
    ∃ u, Reads D Φ Γ e u a ∧ Same D Φ a t u
  absurd : ∀ {c Φ ws}, I c Φ → x v c = .error (.never ws) → ¬ TrueAt Φ
  opened : ∀ {c Φ u b ws ss d}, I c Φ → x v c = .error (.open_ u b ws) →
    shapes u b v (c.keep ws) = .ok (ss,d) →
    (∀ y ∈ ss, y v (c.keep ws) = .error .impossible ∨ ∃ z, y v (c.keep ws) = .ok ((),z)) →
    Cover Φ (fun Ψ => ∃ y ∈ ss, ∃ z, y v (c.keep ws) = .ok ((),z) ∧
      I {z with next := c.next} (Ψ ++ Φ))

theorem Steps.extract {D Γ e t a x I Φ n r}
    (step : Steps D Γ e t a x v I) (init : I c Φ)
    (ok : everywhere n x v c = .ok r) : Reads D Φ Γ e t a := by
  have tree := everywhereCovers ok
  clear ok
  induction tree generalizing Φ with
  | holds run =>
    obtain ⟨u,body,cmp⟩ := step.returned init run
    exact .compare body cmp
  | never run => exact .impossible (step.absurd init run)
  | opened run plan good _ ih =>
    refine .split (step.opened init run plan good) ?_
    rintro Ψ ⟨y,i,z,h,next⟩
    exact ih y i z h next

#print axioms Steps.extract
#print axioms Extracts.bodies


theorem Same.ofMeets {D : Language} {Φ a t u} (h : Meets D.sig a t u) :
    Same D Φ a t u := by
  induction h with
  | same e => exact .equal (.compute e)
  | each e _ ih => exact .each (.compute e) ih

attribute [local irreducible] deep

/-- The comparison side of a returned leaf. Even when the final case
contains private entries, it suffices that they are unused by the result
and by the facts. No interpretation of those entries is required. -/
theorem returned {p name e a t y Φ}
    (ok : sameBody p name e a t v c = .ok y)
    (H : Here s M L θ v c) (ka : IsTy s (One θ) L a) (kt : In L 0 t)
    (read : ∀ {r d}, check deep e a v c = .ok (r,d) →
      Unused d r ∧ In L 0 r ∧
      Reads (language s M v θ) Φ (inputs θ v.vars) e (θ.act r) (θ.act a)) :
    ∃ u, Reads (language s M v θ) Φ (inputs θ v.vars) e u (θ.act a) ∧
      Same (language s M v θ) Φ (θ.act a) (θ.act t) u := by
  unfold sameBody at ok
  obtain ⟨r,d,q,last⟩ := runBind.mp ok
  obtain ⟨free,kr,deriv⟩ := read q
  obtain ⟨b,f,cmp,done⟩ := runBind.mp last
  split at done
  · rename_i yes
    subst b
    have grow := (keep deep).check _ _ _ _ _ _ q
    have later : Later c {c with next := d.next} :=
      ⟨⟨[],rfl⟩,fun _ i => i,grow.next,rfl,rfl,rfl,fun _ i => .inl i,fun h => ⟨h.live,h.entries,h.table⟩⟩
    refine ⟨_,deriv,Same.ofMeets ?_⟩
    exact (free.comparison cmp).sound (c := {c with next := d.next}) rfl grow.facts
      (H.made.back later rfl) (H.good.back H.made later rfl) kt kr ka.live (ka.mean θ rfl)
  · exact (((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ =>
      Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).1 _ _ done).2.elim

/-- A typed scrutinee covers the alternatives of the actual retry.
The case used to type it may have a different table. Only the observable
families, field counter and equations must agree. -/
theorem openedCover {c₀ d : Case} {ws ss u b Φ}
    (D : _root_.Param.Declared s) (full : s.holes = [])
    (m : Made L v c₀) (g : Good L θ s v c₀)
    (proj : Derivation.atSplit c₀ = Derivation.atSplit c)
    (ku : In L 0 u) (kb : In L 0 b) (j : OneContext.Moves.El s.fams (θ.act u) (θ.act b))
    (plan : shapes u b v (c.keep ws) = .ok (ss,d))
    (fine : ∀ y ∈ ss, y v (c.keep ws) = .error .impossible ∨ ∃ z, y v (c.keep ws) = .ok ((),z)) :
    Cover Φ (fun Ψ => ∃ y ∈ ss, ∃ z, y v (c.keep ws) = .ok ((),z) ∧
      ∃ e L' η, Derivation.atSplit e = Derivation.atSplit z ∧
        (∀ k, L k → L' k) ∧ Ext L θ η ∧ Made L' v e ∧ Good L' η s v e ∧
        Ψ = facts η e.facts) := by
  intro valid
  obtain ⟨_,p,ok,child⟩ := Derivation.planOfShapes plan fine c₀ proj
  obtain ⟨y,i,e,L',η,q,sub,ext,me,ge,_⟩ := shapesCover D full m g ku kb j p ok
  obtain ⟨r,k,z,run,same⟩ := child y i e q
  refine ⟨_,⟨r,k,z,run,e,L',η,same.symm,sub,ext,me,ge,rfl⟩,?_⟩
  intro f mem
  exact (List.mem_append.mp mem).elim (factsTrue ge.facts f) (valid f)

#print axioms returned
#print axioms openedCover

end Surface.Reread.Judgement
