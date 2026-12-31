import Tests.SourceProof.Values

namespace Right.Transport11
open Surface Surface.Reread Yuta.Term Yuta.Admission.Moves
open _root_.Yuta.Typing (Sig)

variable {s : Sig} {M : Marks} {ms : List Surface.Spec} {X Y B C : Expr}

def Transfers (s : Sig) (M : Marks) (ms : List Surface.Spec) (X Y : Expr) :=
  ∀ {K w t}, At s M ms K w t X → At s M ms K w t Y

def Includes (s : Sig) (Y X : Expr) :=
  ∀ u, Shut u → El s.fams u Y → El s.fams u X

theorem Transfers.proof (h : Transfers s M ms X Y) (p : Proofs s M X) : Proofs s M Y := by
  have q : At s M ms 0 .proof (.univ 0) Y := h (.proof p)
  rw [At.eq] at q
  cases q with | proof y => exact y

/-- At a function, the new test arguments must be available at the
old type. No equality of the two index expressions is needed. -/
theorem Transfers.pi {k m} (dom : Transfers s M ms Y X) (mem : Includes s Y X)
    (cod : ∀ u, Shut u → El s.fams u Y →
      Transfers s M ms (Yuta.Term.subst [u] B) (Yuta.Term.subst [u] C)) :
    Transfers s M ms (.pi k m X B) (.pi k m Y C) := by
  intro K w t h
  rcases h.ofPi with ⟨rfl,p⟩ | ⟨home,ρ,ps,body,rfl⟩
  · exact .proof (.pi (.refl _) fun u sh j =>
      Transfers.proof (cod u sh j) (p.ofPi sh (mem u sh j)))
  · rw [At.eq]
    refine .fn (.refl _) ?_
    intro k' m' A E e J n lt w u r sh j input ok
    obtain ⟨dy,ce⟩ := e.ofPi
    have y := j.conv dy.symm
    have test := dom (input.conv (.refl _) dy)
    have out := h.app lt sh (mem u sh y) test ok
    exact (cod u sh y out).conv (.refl _) (ce.inst (.refl _)).symm

theorem Transfers.sigma {m n} (dom : Transfers s M ms X Y) (mem : Includes s Y X)
    (cod : ∀ u, Transfers s M ms (Yuta.Term.subst [u] B) (Yuta.Term.subst [u] C)) :
    Transfers s M ms (.sigma m n X B) (.sigma m n Y C) := by
  intro K w t h
  rw [At.eq] at h
  cases h with
  | proof p =>
    obtain ⟨a,b⟩ := p.ofSigma
    exact .proof (.sigma (.refl _) (dom.proof a) fun u sh j =>
      Transfers.proof (cod u) (b u sh (mem u sh j)))
  | fn e => exact e.symm.piSigma.elim
  | con e => exact e.sigmaFam.elim
  | pair e p a b =>
    obtain ⟨dx,bc⟩ := e.ofSigma
    rw [← At.eq] at a b
    exact (At.pair (dom (a.conv (.refl _) dx))
      (cod _ (b.conv (.refl _) (bc.inst (.refl _))))).conv p (.refl _)

/-- Only the parameters are used for the types of constructor fields. -/
theorem Transfers.fam {k xs ys f} (found : s.find k = some f)
    (pars : Yuta.Admission.Many.Each Ev (ys.take f.params) (xs.take f.params)) :
    Transfers s M ms (.fam k xs) (.fam k ys) := by
  intro K w t h
  rw [At.eq] at h ⊢
  cases h with
  | proof p => exact .proof (.eq (.refl _) p.ofFam)
  | pair e => exact e.symm.sigmaFam.elim
  | fn e => exact e.symm.piFam.elim
  | con e a c g r fields =>
    obtain ⟨rfl,all⟩ := e.ofFam
    cases found.symm.trans g
    exact .con (.refl _) a c g r (Rels.conv (F := Gives s M ms K) (fun h e e' => h.conv e e') fields
      (Yuta.Admission.Many.Each.trans (E := Ev) (fun p q => p.trans q) pars (all.take _)).reverse (.refl Ev.refl _))

#print axioms Transfers.fam
/-- Keeping the un-erased common reduct is sufficient, even with
dependent types. Erasing the annotations before joining is weaker. -/
theorem common (D : _root_.Yuta.Typing.Declared s) {t u w K}
    (j : _root_.Yuta.Typing.Types s [] t X) (l : _root_.Yuta.Typing.Types s [] u Y) (eq : Yuta.Metatheory.Join t u) :
    At s M ms K w t X ↔ At s M ms K w u Y := by
  have e : Ev t u := Even.of (Yuta.Admission.Many.eraseJoin eq)
  obtain ⟨_,p,q⟩ := eq
  have ty : Ev X Y := Even.of (Yuta.Admission.Many.eraseJoin (Yuta.Typing.typeUnique
    (Yuta.Typing.multiType D.tidy j p) (Yuta.Typing.multiType D.tidy l q)))
  exact ⟨fun h => h.conv e.symm ty.symm,fun h => h.conv e ty⟩

#print axioms common
#print axioms Transfers.pi
#print axioms Transfers.sigma
end Right.Transport11
