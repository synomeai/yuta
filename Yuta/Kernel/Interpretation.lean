import Yuta.Kernel.FamilyMeaning

/-! Types as sets of strongly normalizing terms, with families that have
parameters. A family type is read through the readings of its fields. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-- The family whose fields are being checked: a type with given members. -/
structure Hole where
  valid : List Expr → Prop := fun _ => False
  data : List Expr → Pred := fun _ => SN

structure Hole.Good (H : Hole) : Prop where
  candidate : ∀ xs, Candidate (H.data xs)
  stable : ∀ {xs ys}, Meet xs ys → H.data xs = H.data ys
  par : ∀ {xs ys}, H.valid xs → Pars xs ys → H.valid ys

theorem noHole : Hole.Good {} := ⟨fun _ => strongCandidate,fun _ => rfl,fun h => h.elim⟩

inductive FamilyMeaning (T : Table) (H : Hole) : FamilyRule where
  | hole : H.valid xs → FamilyMeaning T H (fun _ _ => False) self xs (H.data xs)
  | declared : T.find key = some f → key ≠ self → Tame I → Shape f.params I key f.shape xs →
      FamilyMeaning T H I key xs (Data f.params I key f.shape xs)

abbrev Interp (T : Table) (H : Hole) := Interpretation (FamilyMeaning T H)

section
variable {T : Table} {H K : Hole} {S S' : Nat → Pred} {ok ok' : Nat → Prop} {A B a e : Expr} {P Q : Pred}

theorem Interp.hole {xs} (v : H.valid xs) : Interp T H S ok (.fam self xs) (H.data xs) :=
  .read _ (.hole v) fun _ _ e => e.elim

theorem Interp.fam {key f xs} (I : ReadingOf Expr) (a : T.find key = some f) (b : key ≠ self) (c : Tame I)
    (d : ∀ A P, I A P → Interp T H S ok A P) (s : Shape f.params I key f.shape xs) :
    Interp T H S ok (.fam key xs) (Data f.params I key f.shape xs) :=
  .read I (.declared a b c s) d

theorem Hole.Good.stableRule (good : H.Good) : (FamilyMeaning T H).Stable := by
  intro I k xs ys P f r
  cases f with
  | hole v => rw [good.stable (Pars.meet r)]; exact .hole (good.par v r)
  | declared a b c s => rw [dataStable (Pars.meet r)]; exact .declared a b c (Shape.par c s r)

theorem Interp.mono (h : Interp T H S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k)
    (z : ∀ xs, H.valid xs → K.valid xs ∧ H.data xs = K.data xs) : Interp T K S' ok' A P := by
  apply h.map w
  intro I k xs Q f
  cases f with
  | hole v => rw [(z _ v).2]; exact .hole (z _ v).1
  | declared a b c s => exact .declared a b c s

theorem Interp.par (good : H.Good) (h : Interp T H S ok A P) (r : Par A B) : Interp T H S ok B P :=
  h.parallel good.stableRule r

theorem Interp.star (good : H.Good) (h : Interp T H S ok A P) (r : Star A B) : Interp T H S ok B P :=
  h.steps good.stableRule r

theorem Interp.join (good : H.Good) (h : Interp T H S ok A P) (r : Join A B) : Interp T H S ok B P :=
  h.convert good.stableRule r

theorem Interp.ofHole (good : H.Good) {xs} (h : Interp T H S ok (.fam self xs) P) :
    P = H.data xs ∧ ∃ ys, Meet xs ys ∧ H.valid ys := by
  generalize eq : Expr.fam self xs = A at h
  induction h generalizing xs with
  | given g => cases g with | inert i => subst eq; simp [Yuta.Metatheory.inert] at i
  | univ | pi | sigma => cases eq
  | read _ rule =>
    cases eq
    cases rule with
    | hole h => exact ⟨rfl,_,.refl _,h⟩
    | declared _ b => exact absurd rfl b
  | step r _ ih =>
    subst eq
    have j := r.par
    cases j with
    | fam p =>
      obtain ⟨e,ys,m,v⟩ := ih rfl
      exact ⟨e.trans (good.stable (Pars.meet p)).symm,ys,(Pars.meet p).trans m,v⟩

theorem Interp.ofFam {key xs} (ne : key ≠ self) (h : Interp T H S ok (.fam key xs) P) :
    ∃ f I ys, T.find key = some f ∧ Tame I ∧ (∀ A P, I A P → Interp T H S ok A P) ∧ Meet xs ys ∧
      Shape f.params I key f.shape ys ∧ P = Data f.params I key f.shape xs := by
  generalize eq : Expr.fam key xs = A at h
  induction h generalizing xs with
  | given g => cases g with | inert i => subst eq; simp [Yuta.Metatheory.inert] at i
  | univ | pi | sigma => cases eq
  | read I rule d =>
    cases eq
    cases rule with
    | hole => exact absurd rfl ne
    | declared a _ c s => exact ⟨_,I,_,a,c,d,.refl _,s,rfl⟩
  | step r _ ih =>
    subst eq
    have j := r.par
    cases j with
    | fam p =>
      obtain ⟨f,I,ys,a,c,d,m,s,e⟩ := ih rfl
      exact ⟨f,I,ys,a,c,d,(Pars.meet p).trans m,s,e.trans (dataStable (Pars.meet p)).symm⟩

theorem Interp.unique (good : H.Good) (h : Interp T H S ok A P) (k : Interp T H S ok A Q) : P = Q := by
  refine Interpretation.deterministic (F := FamilyMeaning T H) good.stableRule ?_ h k
  intro I key xs P Q f ih k
  cases f with
  | hole => exact (Interp.ofHole good k).1.symm
  | declared a ne c s =>
    obtain ⟨f',J,ys,a',c',d',m,s',rfl⟩ := Interp.ofFam ne k
    cases a.symm.trans a'
    obtain ⟨ps,F,g⟩ := s
    obtain ⟨qs,G,g'⟩ := s'
    have e := (m.symm.take _).trans g.1
    funext t
    exact propext ⟨Data.agree c c' (fun p q => ih _ _ p _ (d' _ _ q)) F G (e.symm.trans g'.1) g.1,
      Data.agree c' c (fun p q => (ih _ _ q _ (d' _ _ p)).symm) G F (g'.1.symm.trans e) ((m.take _).trans g'.1)⟩

theorem Interp.agree (good : H.Good) (h : Interp T H S ok A P) (k : Interp T H S ok B Q) (j : Join A B) : P = Q :=
  (h.join good j).unique good k

theorem Interp.candidate (good : H.Good) (h : Interp T H S ok A P) (c : ∀ k, ok k → Candidate (S k)) :
    Candidate P := by
  refine h.reducible ?_ (fun x r y => Interp.unique good (Interp.par good x r) y) c
  intro I key xs P f
  cases f with
  | hole => exact good.candidate _
  | declared => exact dataCandidate _

end

/-- Level `n` holds the types built from levels below `n`. No level knows the hole. -/
abbrev Level (T : Table) := FamilyRule.level (FamilyMeaning T {})

theorem levelIff {T : Table} {n A} : Level T n A ↔ SN A ∧ ∃ Q, Interp T {} (Level T) (· < n) A Q :=
  FamilyRule.levelIff

theorem levelCandidate {T : Table} (n) : Candidate (Level T n) :=
  FamilyRule.levelCandidate (F := FamilyMeaning T {}) noHole.stableRule n

abbrev Means (T : Table) (H : Hole) := Interp T H (Level T) (fun _ => True)
/-- Types of fields and indices: `Type 0`, and no hole. -/
abbrev Small (T : Table) := Interp T {} (Level T) (· < 0)

theorem Means.candidate {T H} (good : Hole.Good H) {A P} (h : Means T H A P) : Candidate P :=
  Interp.candidate good h fun k _ => levelCandidate k

theorem noneValid {K : Hole} : ∀ xs, Hole.valid {} xs → K.valid xs ∧ Hole.data {} xs = K.data xs := fun _ h => h.elim

theorem Small.lift {T H A P} (h : Small T A P) : Means T H A P := h.mono (fun _ _ => ⟨trivial,rfl⟩) noneValid
theorem Small.at {T A P} (h : Small T A P) (n) : Interp T {} (Level T) (· < n) A P :=
  h.mono (fun _ e => absurd e (Nat.not_lt_zero _)) noneValid

theorem smallTame {T : Table} : Tame (Small T) :=
  ⟨fun h j => h.join noHole j,fun h k => h.unique noHole k,fun h => h.candidate noHole fun k _ => levelCandidate k⟩

theorem Level.means {T : Table} {H n A} (h : Level T n A) : SN A ∧ ∃ P, Means T H A P ∧
    ∀ m, n ≤ m → Interp T {} (Level T) (· < m) A P := by
  obtain ⟨s,P,p⟩ := levelIff.mp h
  exact ⟨s,P,p.mono (fun _ _ => ⟨trivial,rfl⟩) noneValid,
    fun m le => p.mono (fun k (l : k < n) => ⟨Nat.lt_of_lt_of_le l le,rfl⟩) noneValid⟩

/-- A family type whose fields have small readings has exactly the members read there. -/
theorem famSmall {T : Table} {key f xs} (a : T.find key = some f) (ne : key ≠ self)
    (s : Shape f.params (Small T) key f.shape xs) : Small T (.fam key xs) (Data f.params (Small T) key f.shape xs) :=
  .fam (Small T) a ne smallTame (fun _ _ h => h) s
end Yuta.Typing
