import YutaCore.Context
import YutaCore.Conversion

/-! Type synthesis as a relation, independent of any checker. Typed and
AtType are auxiliary judgments. See Formation for the well-formed boundary. -/
namespace YutaCore
open YutaUsage

-- Only expose a head or compare via a common reduct, never cast on demand.
inductive Typed : {n : Nat} → Ctx n → Term n → Term n → Prop where
  | univ : Typed Γ (.univ i) (.univ (i+1))
  | var (i) : Typed Γ (.var i) (lookup Γ i)
  | pi : Typed Γ A S → Path S (.univ i) → Typed (.bind Γ b A) B T → Path T (.univ j) →
      Typed Γ (.pi k b A B) (.univ (max i j))
  | sigma : Typed Γ A S → Path S (.univ i) → Typed (.bind Γ b A) B T → Path T (.univ j) →
      Typed Γ (.sigma b c A B) (.univ (max i j))
  | lam : Typed Γ A S → Path S (.univ i) → Typed (.bind Γ b A) t B →
      Typed Γ (.lam k b A t) (.pi k b A B)
  | app : Typed Γ f F → Path F (.pi k b A B) → Typed Γ x X → Join X A →
      Typed Γ (.app f x) (inst B x)
  | pack : Typed Γ S U → Path U (.univ i) → Path S (.sigma b c A B) →
      Typed Γ x X → Join X A → Typed Γ y Y → Join Y (inst B x) →
      Typed Γ (.pack S x y) S
  | split : Typed Γ r R → Path R (.sigma b c A B) →
      Typed (.bind Γ (.pass .linear) (.sigma b c A B)) M U → Path U (.univ i) →
      Typed (.bind (.bind Γ b A) c B) t T → Join T (expose (.sigma b c A B) M) →
      Typed Γ (.split r M t) (inst M r)

variable {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {σ : Sub n m}
  {t A x y : Term n} {B : Term (n+1)}

theorem Typed.rename (h : Typed Γ t A) {ρ : Ren n m} (w : Preserves Γ Δ ρ) :
    Typed Δ (ren ρ t) (ren ρ A) := by
  induction h generalizing m with
  | univ => exact .univ
  | var => rw [← w.ty]; exact .var _
  | pi _ i _ j l r => exact .pi (l w) (i.rename _) (r (w.lifted _ _)) (j.rename _)
  | sigma _ i _ j l r => exact .sigma (l w) (i.rename _) (r (w.lifted _ _)) (j.rename _)
  | lam _ i _ l r => exact .lam (l w) (i.rename _) (r (w.lifted _ _))
  | app _ p _ j l r => rw [ren_inst]; exact .app (l w) (p.rename _) (r w) (j.rename _)
  | pack _ i p _ j _ k s l r =>
    refine .pack (s w) (i.rename _) (p.rename _) (l w) (j.rename _) (r w) ?_
    simpa only [ren_inst] using k.rename ρ
  | split _ p _ i _ j r u v =>
    rw [ren_inst]
    refine .split (r w) (p.rename _) (u (w.lifted _ _)) (i.rename _) (v ((w.lifted _ _).lifted _ _)) ?_
    simpa only [ren_expose,ren] using j.rename (up (up ρ))

def AtType (Γ : Ctx n) (t A : Term n) := ∃ T, Typed Γ t T ∧ Join T A
def Maps (Γ : Ctx n) (Δ : Ctx m) (σ : Sub n m) :=
  ∀ i, AtType Δ (σ i) (sub σ (lookup Γ i))

theorem Maps.lift (h : Maps Γ Δ σ) (u : Mode) {C : Term m} (e : Path (sub σ A) C) :
    Maps (.bind Γ u A) (.bind Δ u C) (under σ) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change AtType _ (.var 0) (sub (under σ) (wk A))
    rw [sub_wk]; exact ⟨_,.var _,(e.rename Fin.succ).join.flip⟩
  | succ i =>
    change AtType _ (wk (σ i)) (sub (under σ) (wk (lookup Γ i)))
    obtain ⟨_,p,q⟩ := h i
    rw [sub_wk]; exact ⟨_,p.rename (weaken _ _ _),q.rename Fin.succ⟩

theorem Typed.substitute (h : Typed Γ t A) (w : Maps Γ Δ σ) :
    AtType Δ (sub σ t) (sub σ A) := by
  induction h generalizing m with
  | univ => exact ⟨_,.univ,Path.refl.join⟩
  | var i => exact w i
  | pi _ i _ j l r =>
    obtain ⟨_,a,b⟩ := l w
    obtain ⟨_,c,d⟩ := r (w.lift _ .refl)
    exact ⟨_,.pi a (b.universe (i.subst _)) c (d.universe (j.subst _)),Path.refl.join⟩
  | sigma _ i _ j l r =>
    obtain ⟨_,a,b⟩ := l w
    obtain ⟨_,c,d⟩ := r (w.lift _ .refl)
    exact ⟨_,.sigma a (b.universe (i.subst _)) c (d.universe (j.subst _)),Path.refl.join⟩
  | lam _ i _ l r =>
    obtain ⟨_,a,b⟩ := l w
    obtain ⟨_,c,_,p,q⟩ := r (w.lift _ .refl)
    exact ⟨_,.lam a (b.universe (i.subst _)) c,_,.pi .refl p,.pi .refl q⟩
  | app _ p _ j l r =>
    obtain ⟨_,f,hf⟩ := l w
    obtain ⟨_,x,hx⟩ := r w
    obtain ⟨_,z,g⟩ := hf.trans (p.subst σ).join
    obtain ⟨_,_,rfl,u,v⟩ := piHead g
    rw [sub_inst]
    exact ⟨_,.app f z x ((hx.trans (j.replace σ)).trans u.join),(v.subst _).join.flip⟩
  | pack _ i p _ j _ k s l r =>
    obtain ⟨_,a,b⟩ := s w
    obtain ⟨_,x,hx⟩ := l w
    obtain ⟨_,y,hy⟩ := r w
    have e := hy.trans (k.replace σ)
    rw [sub_inst] at e
    exact ⟨_,.pack a (b.universe (i.subst _)) (p.subst σ) x (hx.trans (j.replace σ)) y e,Path.refl.join⟩
  | split _ p _ i _ j r u v =>
    obtain ⟨_,pair,hp⟩ := r w
    obtain ⟨_,z,g⟩ := hp.trans (p.subst σ).join
    obtain ⟨_,_,rfl,l,k⟩ := sigmaHead g
    obtain ⟨_,a,b⟩ := u (w.lift _ g)
    obtain ⟨_,c,d⟩ := v ((w.lift _ l).lift _ k)
    have e := d.trans (j.replace (under (under σ)))
    rw [sub_expose] at e
    rw [sub_inst]
    refine ⟨_,.split pair z a (b.universe (i.subst _)) c (e.trans ?_),Path.refl.join⟩
    exact (Path.slot (.pack ((g.rename Fin.succ).rename Fin.succ) .refl .refl) _ _).join

theorem oneMap (h : AtType Γ x A) : Maps (.bind Γ u A) Γ (single x) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change AtType Γ x (inst (wk A) x)
    rwa [inst_wk]
  | succ i =>
    change AtType Γ (.var i) (inst (wk (lookup Γ i)) x)
    rw [inst_wk]; exact ⟨_,.var _,Path.refl.join⟩

theorem pairMap (l : AtType Γ x A) (r : AtType Γ y (inst B x)) :
    Maps (.bind (.bind Γ u A) v B) Γ (both x y) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change AtType Γ y (unpack (wk B) x y)
    rwa [both_wk]
  | succ j =>
    change AtType Γ (single x j) (unpack (wk (lookup (.bind Γ u A) j)) x y)
    rw [both_wk]; exact oneMap l j

theorem Typed.beta (h : Typed Γ (.app (.lam k u A B) x) t) :
    AtType Γ (inst B x) t := by
  cases h with
  | app f p a e =>
    cases f with
    | lam _ _ body =>
      obtain ⟨rfl,rfl,l,r⟩ := p.join.piParts
      obtain ⟨_,ty,eq⟩ := body.substitute (oneMap ⟨_,a,e.trans l.flip⟩)
      exact ⟨_,ty,eq.trans (r.replace _)⟩

theorem Typed.openPair {S : Term n} {M : Term (n+1)} {body : Term (n+2)}
    (h : Typed Γ (.split (.pack S x y) M body) t) :
    AtType Γ (unpack body x y) t := by
  cases h with
  | split pair p _ _ r e =>
    cases pair with
    | pack _ _ q a l b k =>
      obtain ⟨rfl,rfl,u,v⟩ := (confluence q p).sigmaParts
      obtain ⟨_,ty,eq⟩ := r.substitute
        (pairMap ⟨_,a,l.trans u⟩ ⟨_,b,k.trans (v.replace (single x))⟩)
      have j := eq.trans (e.replace (both x y))
      change Join _ (unpack (expose _ M) x y) at j
      rw [unpack_expose] at j
      exact ⟨_,ty,j.trans ((Path.pack p .refl .refl).slot Term.var M).join.flip⟩


-- Type-only composition. Permission to duplicate the substitution is separate.
theorem Maps.compose {Θ : Ctx p} {τ : Sub m p} (l : Maps Γ Δ σ) (r : Maps Δ Θ τ) :
    Maps Γ Θ (sub τ ∘ σ) := by
  intro i
  obtain ⟨_,a,j⟩ := l i
  obtain ⟨_,b,k⟩ := a.substitute r
  rw [← sub_sub]
  exact ⟨_,b,k.trans (j.replace τ)⟩

section
variable {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {σ : Sub n m}
  {t T A : Term n} {B : Term (n+1)}


-- A client relying on an exposed contract still sees the same head after
-- substitution. No assumption about the shape of the specialized domain.
theorem piStable (ty : Typed Γ t T) (head : Path T (.pi k b A B)) (s : Maps Γ Δ σ) :
    ∃ U X Y, Typed Δ (sub σ t) U ∧ Path U (.pi k b X Y) ∧
      Path (sub σ A) X ∧ Path (sub (under σ) B) Y := by
  obtain ⟨U,h,r⟩ := ty.substitute s
  obtain ⟨_,u,v⟩ := r.trans (head.subst σ).join
  obtain ⟨_,_,rfl,l,q⟩ := piHead v
  exact ⟨_,_,_,h,u,l,q⟩

theorem sigmaStable (ty : Typed Γ t T) (head : Path T (.sigma b c A B)) (s : Maps Γ Δ σ) :
    ∃ U X Y, Typed Δ (sub σ t) U ∧ Path U (.sigma b c X Y) ∧
      Path (sub σ A) X ∧ Path (sub (under σ) B) Y := by
  obtain ⟨U,h,r⟩ := ty.substitute s
  obtain ⟨_,u,v⟩ := r.trans (head.subst σ).join
  obtain ⟨_,_,rfl,l,q⟩ := sigmaHead v
  exact ⟨_,_,_,h,u,l,q⟩

end

section
variable {g : Ctx n}

private theorem sameLevel {a b : Term n} {i j : Nat}
    (p : Path a (.univ i)) (q : Path b (.univ j)) (u : Join a b) : i = j := by
  have z := (p.join.flip.trans u).universe q
  have k := z.steps
  suffices e : (Term.univ i : Term n) = .univ j by cases e; rfl
  generalize v : Term.univ (n := n) j = t at k ⊢
  clear v
  generalize e : Term.univ (n := n) i = u at k
  induction k with
  | refl => rfl
  | cons step _ ih => cases e; cases step; exact ih rfl

theorem unique {t a b : Term n} (x : Typed g t a) (y : Typed g t b) : Join a b := by
  induction x with
  | lam _ _ _ _ ih =>
    cases y with
    | lam _ _ z =>
      obtain ⟨_,l,r⟩ := ih z
      exact ⟨_,.pi .refl l,.pi .refl r⟩
  | app _ u _ _ ih _ =>
    cases y with
    | app z v _ _ =>
      have e := (u.join.flip.trans (ih z)).trans v.join
      exact e.piParts.2.2.2.replace _
  | pi _ p _ q ih jh =>
    cases y with
    | pi x r z u =>
      rw [sameLevel p r (ih x),sameLevel q u (jh z)]
      exact Path.refl.join
  | sigma _ p _ q ih jh =>
    cases y with
    | sigma x r z u =>
      rw [sameLevel p r (ih x),sameLevel q u (jh z)]
      exact Path.refl.join
  | _ => cases y; exact Path.refl.join

end

end YutaCore
