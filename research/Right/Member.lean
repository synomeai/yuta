import research.Right.Claims

/-! Pointwise comparison also establishes membership. Unlike At it
does not assume that an arbitrary kernel argument has a source value. -/
namespace Right.Direct
open Surface Surface.Reread
open UK2 (Expr)
open UK3 (In)
open _root_.Param (Sig Declared)
open OneContext.Moves (El Ty Shut Ev)

variable {s : Sig} {M : Marks} {L : String → Prop} {θ : SigMap} {c : Case}
  {own : View} {t a : Expr}

section
open OneContext.Many OneContext.Moves
attribute [-instance] OneContext.Many.byComputing
attribute [local instance] OneContext.Moves.byClosing

theorem memberPi {k b X B} (h : Ty s.fams (.pi k b X B))
    (w : ∀ x, Shut x → El s.fams x X → El s.fams (.app t x) (UK2.subst [x] B)) :
    El s.fams t (.pi k b X B) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨P',R,d,_,q,rfl⟩ := p.ofPi nothingGood (k := k) (b := b)
    (a := fun _ => X) (e := fun _ => B) (.refl _)
  refine ⟨_,p,fun x m Q r => ?_⟩
  have m' : El s.fams (x ()) X := ⟨P',d,m⟩
  have j := (w _ (shutClose (x ())) m'.close).move (openClose _ _).symm
  exact (j.swap ((Same.refl (fun _ => t)).app (closeSame (x ())).symm)).at_ (q _ _ r)
end

theorem memberMeets {u} (h : Reread.Meets s a t u) (m : El s.fams u a) : El s.fams t a := by
  induction h with
  | same e => exact m.even e.symm
  | each e _ ih =>
    have i := m.conv e
    exact (memberPi i.ty fun x sh j => ih x sh j (i.app j)).conv e.symm

/-- Turn the comparison of a local function at fresh parameters into
membership of a proposed implementation. Only its body must be plain. -/
theorem enterMember (D : Declared s) (full : s.holes = []) {p name b} (no : noFn b = true) :
    ∀ {xs a t vars c L θ y}, Here s M L θ own c → Here s M L θ {own with vars} c →
      c.waiting = [] → IsTy s (One θ) L a → In L 0 t →
      enter p name own b xs a t vars own c = .ok y → Is s (One θ) L t a := by
  intro xs
  induction xs with
  | nil =>
    intro a t vars c L θ y _ H st ka kt q
    have q : everywhere 256 (sameBody p name b a t) {own with vars} c = .ok y := q
    obtain ⟨e,r,d,L',θ',q',z,w,x,m',g',fams,meets⟩ :=
      compared D full q st H.made H.good kt ka.live (ka.mean θ rfl) (Calm.rests no _ _)
    have H' : Here s M L' θ' {own with vars} e :=
      ⟨m',g',by rw [fams]; exact H.marked.on x.fam⟩
    have k' : IsTy s (One θ') L' a :=
      ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
    have j := (ValueIs.at ((reads D full deep).check _ _ m' (k'.on toNow)) H' k'.live q' z).mean θ' rfl
    rw [x.act ka.live] at j
    exact ⟨kt,ka.live,fun _ h => by cases h; exact memberMeets meets j⟩
  | cons n₁ xs ih =>
    intro a t vars c L θ y Hu H st ka kt q
    unfold enter at q
    obtain ⟨a',ka',ea,q⟩ := settleAt_ Hu ka.live q
    split at q
    · rename_i k₁ m₁ X B
      obtain ⟨_,_,p₁,q₁⟩ := runBind.mp q
      rw [runFresh] at p₁; cases p₁
      have kP := ka.one ka' ea
      obtain ⟨kX,_⟩ := kP.dom H.closed
      refine ⟨kt,ka.live,fun η e => ?_⟩
      cases e
      refine El.conv ?_ ea.symm
      have ty := kP.mean θ rfl
      rw [SigMap.act] at ty ⊢
      refine memberPi ty fun u' sh j => ?_
      have x := extSet H.made θ u'
      have at_ : (SigMap.set θ (freshName c.next) u').act (.global (freshName c.next)) = u' := by rw [SigMap.act,setHere]
      have sub : ∀ k, L k → More L c k := fun _ => .inl
      have H₁ := H.more kX.live sh j
      have tB : (SigMap.set θ (freshName c.next) u').act (UK2.subst [.global (freshName c.next)] B) = UK2.subst [u'] (θ.act B) := by
        rw [SigMap.actSub (H₁.closed _ rfl),List.map_cons,List.map_nil,at_,x.act ka'.2]
      have vs : Vars s (One (SigMap.set θ (freshName c.next) u')) (More L c) [(n₁,.global (freshName c.next),X)] :=
        oneVar ⟨.inr rfl,kX.live.mono sub,fun _ e => by cases e; rw [at_,x.act kX.live]; exact j⟩
      have r := (ih (Hu.more kX.live sh j) (H₁.within vs) st
        ⟨liveSub (seen := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩,
          fun _ e => by cases e; rw [tB]; exact ty.ofPi.2 _ j⟩
        (show In (More L c) 0 (.app t (.global (freshName c.next))) from ⟨kt.mono sub,.inr rfl⟩) q₁).mean _ rfl
      rwa [tB,SigMap.act,at_,x.act kt] at r
    · cases q
#print axioms enterMember
end Right.Direct
