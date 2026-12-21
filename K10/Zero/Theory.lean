import K10.Zero.Syntax

/- The conversion and typed substitution proofs are specialized from
   K7.Conversion, Confluence and Substitution. They concern typing only. -/
namespace Yuta.K10.Z.Conv

-- Directed beta computation, including congruence under both split binders.
inductive Path : {n : Nat} → Term n → Term n → Prop where
  | refl : Path t t
  | trans : Path t u → Path u v → Path t v
  | pi : Path A A' → Path B B' → Path (.pi k b A B) (.pi k b A' B')
  | lam : Path A A' → Path t t' → Path (.lam k b A t) (.lam k b A' t')
  | app : Path f f' → Path x x' → Path (.app f x) (.app f' x')
  | sigma : Path A A' → Path B B' → Path (.sigma b c A B) (.sigma b c A' B')
  | pack : Path S S' → Path x x' → Path y y' → Path (.pack S x y) (.pack S' x' y')
  | split : Path r r' → Path M M' → Path t t' → Path (.split r M t) (.split r' M' t')
  | beta : Path (.app (.lam k b A t) x) (inst t x)
  | openPair : Path (.split (.pack S x y) M t) (unpack t x y)

section
variable {n m : Nat} {t T : Term n} {Γ : Ctx n}

theorem Path.subst (h : Path t T) (σ : Sub n m) : Path (sub σ t) (sub σ T) := by
  induction h generalizing m with
  | refl => exact .refl
  | trans _ _ l r => exact .trans (l σ) (r σ)
  | pi _ _ a b => exact .pi (a σ) (b (under σ))
  | lam _ _ a b => exact .lam (a σ) (b (under σ))
  | app _ _ a b => exact .app (a σ) (b σ)
  | sigma _ _ a b => exact .sigma (a σ) (b (under σ))
  | pack _ _ _ a b c => exact .pack (a σ) (b σ) (c σ)
  | split _ _ _ r a b => exact .split (r σ) (a (under σ)) (b (under (under σ)))
  | beta => rw [sub_inst]; exact .beta
  | openPair => rw [sub_unpack]; exact .openPair

theorem reduces (fuel : Nat) (a : Term n) : Path a (reduce fuel a) := by
  induction fuel generalizing n with
  | zero => exact .refl
  | succ f ih =>
    cases a with
    | univ | var => exact .refl
    | pi => exact .pi (ih _) (ih _)
    | lam => exact .lam (ih _) (ih _)
    | sigma => exact .sigma (ih _) (ih _)
    | pack => exact .pack (ih _) (ih _) (ih _)
    | app g x =>
      apply Path.trans (.app (ih g) (ih x))
      rw [reduce]
      split
      · rename_i h; rw [h]; exact .trans .beta (ih _)
      · exact .refl
    | split r M t =>
      apply Path.trans (.split (ih r) .refl .refl)
      rw [reduce]
      split
      · rename_i h; rw [h]; exact .trans .openPair (ih _)
      · exact .split .refl (ih _) (ih _)

def Join (a b : Term n) := ∃ z, Path a z ∧ Path b z

end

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

variable {n : Nat} {t T : Term n} {Γ : Ctx n} {view : View}
def Computes (view : View) := ∀ {n} (a : Term n), Path a (view a)

theorem viewed (v : Computes view) {a : Option (Term n)}
    (e : (view <$> a) = some t) : ∃ u, a = some u ∧ Path u t := by
  cases a with
  | none => contradiction
  | some u => cases e; exact ⟨_,rfl,v u⟩

theorem meets (v : Computes view) (e : view t = view T) : Join t T :=
  ⟨view t,v t,by rw [e]; exact v T⟩

private theorem guarded {p : Prop} [Decidable p] {u v : Term n}
    (e : (if p then some u else none) = some v) : p ∧ u = v := by
  split at e <;> simp_all

theorem sound (v : Computes view) (e : inferWith view Γ t = some T) : Typed Γ t T := by
  induction t with
  | univ => cases e; exact .univ
  | var => cases e; exact .var _
  | pi _ _ _ _ a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨_,i,p⟩ := viewed v l
    obtain ⟨_,j,q⟩ := viewed v r
    cases e; exact .pi (a i) p (b j) q
  | sigma _ _ _ _ a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨_,i,p⟩ := viewed v l
    obtain ⟨_,j,q⟩ := viewed v r
    cases e; exact .sigma (a i) p (b j) q
  | lam _ _ _ _ a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨_,i,p⟩ := viewed v l
    cases e; exact .lam (a i) p (b r)
  | app _ x a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i l r
    obtain ⟨F,i,p⟩ := viewed v l
    obtain ⟨eq,rfl⟩ := guarded e
    obtain ⟨_,h,q⟩ := viewed v r
    rw [eq] at q
    exact .app (a i) p (b h) ⟨_,q,v _⟩
  | pack S x y a b c =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i head u l r
    obtain ⟨_,i,p⟩ := viewed v u
    obtain ⟨⟨ex,ey⟩,rfl⟩ := guarded e
    have path : Path S (view S) := v S
    rw [head] at path
    exact .pack (a i) p path (b l) (meets v ex) (c r) (meets v ey)
  | split _ _ _ r a b =>
    rw [inferWith] at e
    split at e <;> try contradiction
    rename_i hr
    dsimp only at e
    split at e <;> try contradiction
    rename_i hm ht
    obtain ⟨_,i,p⟩ := viewed v hr
    obtain ⟨_,j,q⟩ := viewed v hm
    obtain ⟨eq,rfl⟩ := guarded e
    exact .split (r i) p (a j) q (b ht) (meets v eq)

end Yuta.K10.Z.Conv


/-! Parallel beta reduction for scoped terms. No termination axiom. -/
namespace Yuta.K10.Z.Conv

inductive Par : {n : Nat} → Term n → Term n → Prop where
  | univ : Par (.univ i) (.univ i)
  | var : Par (.var i) (.var i)
  | pi : Par a b → Par t s → Par (.pi k u a t) (.pi k u b s)
  | lam : Par a b → Par t s → Par (.lam k u a t) (.lam k u b s)
  | app : Par f g → Par x y → Par (.app f x) (.app g y)
  | sigma : Par a b → Par t s → Par (.sigma u v a t) (.sigma u v b s)
  | pack : Par S T → Par a b → Par x y → Par (.pack S a x) (.pack T b y)
  | split : Par r z → Par M N → Par t s → Par (.split r M t) (.split z N s)
  | openPair : Par t s → Par a b → Par x y → Par (.split (.pack S a x) M t) (unpack s b y)
  | beta : Par t s → Par x y → Par (.app (.lam k u a t) x) (inst s y)

variable {n m : Nat} {a b c x y : Term n} {σ τ : Sub n m}

theorem Par.refl (a : Term n) : Par a a := by induction a <;> constructor <;> assumption

theorem ren_unpack (ρ : Ren n m) (t : Term (n+2)) (u v : Term n) :
    ren ρ (unpack t u v) = unpack (ren (up (up ρ)) t) (ren ρ u) (ren ρ v) := by
  unfold unpack; rw [ren_sub,sub_ren]
  apply congrArg (fun f => sub f t)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem Par.renamed (p : Par a b) (ρ : Ren n m) : Par (ren ρ a) (ren ρ b) := by
  induction p generalizing m with
  | beta _ _ l r => rw [ren_inst]; exact .beta (l _) (r _)
  | openPair _ _ _ t l r => rw [ren_unpack]; exact .openPair (t _) (l _) (r _)
  | _ => simp only [ren]; constructor <;> apply_assumption

theorem parLift (h : ∀ i, Par (σ i) (τ i)) (i : Fin (n+1)) :
    Par (under σ i) (under τ i) := by
  cases i using Fin.cases with
  | zero => exact .var
  | succ i => exact (h i).renamed Fin.succ

theorem Par.subst (p : Par a b) (h : ∀ i, Par (σ i) (τ i)) :
    Par (sub σ a) (sub τ b) := by
  induction p generalizing m with
  | var => exact h _
  | univ => exact .univ
  | pi _ _ l r => exact .pi (l h) (r (parLift h))
  | lam _ _ l r => exact .lam (l h) (r (parLift h))
  | app _ _ l r => exact .app (l h) (r h)
  | sigma _ _ l r => exact .sigma (l h) (r (parLift h))
  | pack _ _ _ s l r => exact .pack (s h) (l h) (r h)
  | split _ _ _ z mot t => exact .split (z h) (mot (parLift h)) (t (parLift (parLift h)))
  | openPair _ _ _ t l r =>
    rw [sub_unpack]; exact .openPair (t (parLift (parLift h))) (l h) (r h)
  | beta _ _ l r => rw [sub_inst]; exact .beta (l (parLift h)) (r h)

theorem Par.plug {t s : Term (n+1)} (p : Par t s) (q : Par x y) :
    Par (inst t x) (inst s y) := by
  apply p.subst
  intro i
  cases i using Fin.cases with
  | zero => exact q
  | succ => exact .var

theorem Par.plugTwo {t s : Term (n+2)} (p : Par t s) (l : Par a b) (r : Par x y) :
    Par (unpack t a x) (unpack s b y) := by
  apply p.subst
  intro i
  cases i using Fin.cases with
  | zero => exact r
  | succ i =>
    cases i using Fin.cases with
    | zero => exact l
    | succ => exact .var

theorem diamond (p : Par a b) (q : Par a c) : ∃ z, Par b z ∧ Par c z := by
  induction p with
  | univ | var => exact ⟨_,q,.refl _⟩
  | pi _ _ l r | lam _ _ l r | sigma _ _ l r =>
    cases q
    obtain ⟨_,i,j⟩ := l (by assumption)
    obtain ⟨_,k,m⟩ := r (by assumption)
    exact ⟨_,by constructor <;> first | exact i | exact k,by constructor <;> assumption⟩
  | app lf _ l r =>
    cases q with
    | app f x =>
      obtain ⟨_,i,j⟩ := l f
      obtain ⟨_,k,m⟩ := r x
      exact ⟨_,.app i k,.app j m⟩
    | beta t x =>
      cases lf
      obtain ⟨_,i,j⟩ := l (.lam (.refl _) t)
      obtain ⟨_,k,m⟩ := r x
      cases j with
      | lam _ v =>
        cases i with
        | lam _ o => exact ⟨_,.beta o k,v.plug m⟩
  | beta _ _ l r =>
    cases q with
    | beta t x =>
      obtain ⟨_,i,j⟩ := l t
      obtain ⟨_,k,m⟩ := r x
      exact ⟨_,i.plug k,j.plug m⟩
    | app f x =>
      cases f with
      | lam _ t =>
        obtain ⟨_,i,j⟩ := l t
        obtain ⟨_,k,m⟩ := r x
        exact ⟨_,i.plug k,.beta j m⟩

  | pack _ _ _ s l r =>
    cases q with
    | pack u v w =>
      obtain ⟨_,i,j⟩ := s u
      obtain ⟨_,k,m⟩ := l v
      obtain ⟨_,o,t⟩ := r w
      exact ⟨_,.pack i k o,.pack j m t⟩
  | split pair _ _ z s t =>
    cases q with
    | split u v w =>
      obtain ⟨_,i,j⟩ := z u
      obtain ⟨_,k,m⟩ := s v
      obtain ⟨_,o,p⟩ := t w
      exact ⟨_,.split i k o,.split j m p⟩
    | openPair w l r =>
      cases pair
      obtain ⟨_,i,j⟩ := z (.pack (.refl _) l r)
      obtain ⟨_,o,p⟩ := t w
      cases j with
      | pack _ a b =>
        cases i with
        | pack _ c d => exact ⟨_,.openPair o c d,p.plugTwo a b⟩
  | openPair _ _ _ t l r =>
    cases q with
    | openPair w a b =>
      obtain ⟨_,i,j⟩ := t w
      obtain ⟨_,k,m⟩ := l a
      obtain ⟨_,o,p⟩ := r b
      exact ⟨_,i.plugTwo k o,j.plugTwo m p⟩
    | split pair _ w =>
      cases pair with
      | pack _ a b =>
        obtain ⟨_,i,j⟩ := t w
        obtain ⟨_,k,m⟩ := l a
        obtain ⟨_,o,p⟩ := r b
        exact ⟨_,i.plugTwo k o,.openPair j m p⟩

inductive Steps : Term n → Term n → Prop where
  | refl {a : Term n} : Steps a a
  | cons {a b c : Term n} : Par a b → Steps b c → Steps a c

theorem Steps.trans (p : Steps a b) (q : Steps b c) : Steps a c := by
  induction p with
  | refl => exact q
  | cons l _ ih => exact .cons l (ih q)

theorem Steps.map (p : Steps a b) (f : Term n → Term m)
    (lift : ∀ {u v}, Par u v → Par (f u) (f v)) : Steps (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | cons l _ ih => exact .cons (lift l) ih

theorem Path.steps (p : Path a b) : Steps a b := by
  induction p with
  | refl => exact .refl
  | trans _ _ l r => exact l.trans r
  | beta => exact .cons (.beta (.refl _) (.refl _)) .refl
  | openPair => exact .cons (.openPair (.refl _) (.refl _) (.refl _)) .refl
  | pi _ _ l r =>
    apply Steps.trans (l.map (fun x => .pi _ _ x _) (fun h => .pi h (.refl _)))
    exact r.map (fun x => .pi _ _ _ x) (fun h => .pi (.refl _) h)
  | lam _ _ l r =>
    apply Steps.trans (l.map (fun x => .lam _ _ x _) (fun h => .lam h (.refl _)))
    exact r.map (fun x => .lam _ _ _ x) (fun h => .lam (.refl _) h)
  | app _ _ l r =>
    apply Steps.trans (l.map (fun x => .app x _) (fun h => .app h (.refl _)))
    exact r.map (fun x => .app _ x) (fun h => .app (.refl _) h)
  | sigma _ _ l r =>
    apply Steps.trans (l.map (fun x => .sigma _ _ x _) (fun h => .sigma h (.refl _)))
    exact r.map (fun x => .sigma _ _ _ x) (fun h => .sigma (.refl _) h)
  | pack _ _ _ l r s =>
    apply Steps.trans (l.map (fun x => .pack x _ _) (fun h => .pack h (.refl _) (.refl _)))
    apply Steps.trans (r.map (fun x => .pack _ x _) (fun h => .pack (.refl _) h (.refl _)))
    exact s.map (fun x => .pack _ _ x) (fun h => .pack (.refl _) (.refl _) h)
  | split _ _ _ l r s =>
    apply Steps.trans (l.map (fun x => .split x _ _) (fun h => .split h (.refl _) (.refl _)))
    apply Steps.trans (r.map (fun x => .split _ x _) (fun h => .split (.refl _) h (.refl _)))
    exact s.map (fun x => .split _ _ x) (fun h => .split (.refl _) (.refl _) h)

theorem Par.path (p : Par a b) : Path a b := by
  induction p with
  | var | univ => exact .refl
  | pi _ _ l r => exact .pi l r
  | lam _ _ l r => exact .lam l r
  | app _ _ l r => exact .app l r
  | sigma _ _ l r => exact .sigma l r
  | pack _ _ _ s l r => exact .pack s l r
  | split _ _ _ z s t => exact .split z s t
  | beta _ _ l r => exact .trans (.app (.lam .refl l) r) .beta
  | openPair _ _ _ t l r => exact .trans (.split (.pack .refl l r) .refl t) .openPair

theorem strip (p : Steps a b) (q : Par a c) : ∃ z, Par b z ∧ Steps c z := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,l,r⟩ := diamond h q
    obtain ⟨_,s,t⟩ := ih l
    exact ⟨_,s,.cons r t⟩

theorem Steps.path (s : Steps a b) : Path a b := by
  induction s with
  | refl => exact .refl
  | cons h _ ih => exact .trans h.path ih

theorem confluence (p : Path a b) (q : Path a c) : Join b c := by
  have l := p.steps
  have r := q.steps
  clear p q
  induction l generalizing c with
  | refl => exact ⟨_,r.path,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,u,v⟩ := strip r h
    obtain ⟨_,s,t⟩ := ih v
    exact ⟨_,s,u.path.trans t⟩

theorem Join.trans (p : Join a b) (q : Join b c) : Join a c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,s,t⟩ := q
  obtain ⟨_,i,j⟩ := confluence r s
  exact ⟨_,l.trans i,t.trans j⟩

theorem sigmaHead {A : Term n} {B : Term (n+1)} (p : Path (.sigma k u A B) a) :
    ∃ X Y, a = .sigma k u X Y ∧ Path A X ∧ Path B Y := by
  have s := p.steps
  clear p
  generalize eq : Term.sigma k u A B = t at s
  induction s generalizing A B with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | cons h _ ih =>
    cases eq
    cases h with
    | sigma x y =>
      obtain ⟨_,_,e,l,r⟩ := ih rfl
      exact ⟨_,_,e,x.path.trans l,y.path.trans r⟩

theorem Join.sigmaParts {B D : Term (n+1)}
    (p : Join (.sigma k u a B) (.sigma j v b D)) :
    k = j ∧ u = v ∧ Join a b ∧ Join B D := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,_,e,x,y⟩ := sigmaHead l
  obtain ⟨_,_,h,z,w⟩ := sigmaHead r
  cases e.symm.trans h
  exact ⟨rfl,rfl,⟨_,x,z⟩,⟨_,y,w⟩⟩

theorem piHead {A : Term n} {B : Term (n+1)} (p : Path (.pi k u A B) a) :
    ∃ X Y, a = .pi k u X Y ∧ Path A X ∧ Path B Y := by
  have s := p.steps
  clear p
  generalize eq : Term.pi k u A B = t at s
  induction s generalizing A B with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | cons h _ ih =>
    cases eq
    cases h with
    | pi x y =>
      obtain ⟨_,_,e,l,r⟩ := ih rfl
      exact ⟨_,_,e,x.path.trans l,y.path.trans r⟩

theorem Join.piParts {B D : Term (n+1)}
    (p : Join (.pi k u a B) (.pi j v b D)) :
    k = j ∧ u = v ∧ Join a b ∧ Join B D := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,_,e,x,y⟩ := piHead l
  obtain ⟨_,_,h,z,w⟩ := piHead r
  cases e.symm.trans h
  exact ⟨rfl,rfl,⟨_,x,z⟩,⟨_,y,w⟩⟩

theorem piNeSigma {B D : Term (n+1)} : ¬ Join (.pi k u a B) (.sigma j v b D) := by
  rintro ⟨_,l,r⟩
  obtain ⟨_,_,e,_⟩ := piHead l
  obtain ⟨_,_,h,_⟩ := sigmaHead r
  cases e.symm.trans h

theorem sharePath (p : Path a b) (ok : shareable a = true) : shareable b = true := by
  induction p with
  | trans _ _ l r => exact r (l ok)
  | @pi _ _ _ _ _ k _ _ _ _ _ => cases k <;> exact ok
  | _ => first | exact ok | contradiction

def CanShare (a : Term n) := ∃ z, Path a z ∧ shareable z = true

theorem moveShare (p : Join a b) (ok : CanShare a) : CanShare b := by
  obtain ⟨_,x,y⟩ := p
  obtain ⟨_,u,h⟩ := ok
  obtain ⟨_,l,r⟩ := confluence x u
  exact ⟨_,y.trans l,sharePath r h⟩

end Yuta.K10.Z.Conv


namespace Yuta.K10.Z.Conv
variable {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {σ : Sub n m}
  {a b t A x y : Term n} {B : Term (n+1)}

theorem Path.rename (h : Path a b) (ρ : Ren n m) : Path (ren ρ a) (ren ρ b) := by
  have s := h.steps
  clear h
  induction s with
  | refl => exact .refl
  | cons p _ ih => exact (p.renamed ρ).path.trans ih

theorem Path.slot (h : Path a b) (tail : Fin m → Term n) (body : Term (m+1)) :
    Path (sub (Fin.cases a tail) body) (sub (Fin.cases b tail) body) := by
  have s := h.steps
  clear h
  induction s with
  | refl => exact .refl
  | cons p _ ih =>
    refine Path.trans (Par.subst (.refl body) ?_).path ih
    intro i
    cases i using Fin.cases with
    | zero => exact p
    | succ => exact .refl _

theorem Join.flip (h : Join a b) : Join b a := by
  obtain ⟨_,l,r⟩ := h; exact ⟨_,r,l⟩
theorem Join.replace (h : Join a b) (s : Sub n m) : Join (sub s a) (sub s b) := by
  obtain ⟨_,l,r⟩ := h; exact ⟨_,l.subst s,r.subst s⟩
theorem Join.rename (h : Join a b) (ρ : Ren n m) : Join (ren ρ a) (ren ρ b) := by
  obtain ⟨_,l,r⟩ := h; exact ⟨_,l.rename ρ,r.rename ρ⟩
theorem Path.join (h : Path a b) : Join a b := ⟨_,h,.refl⟩

theorem Join.universe (h : Join a b) (u : Path b (.univ i)) : Path a (.univ i) := by
  obtain ⟨z,p,q⟩ := h.trans u.join
  have s := q.steps
  clear q
  suffices z = .univ i by rwa [this] at p
  generalize e : Term.univ (n := n) i = v at s
  clear p
  induction s with
  | refl => rfl
  | cons f _ ih => cases e; cases f; exact ih rfl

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

end Yuta.K10.Z.Conv

namespace Yuta.K10.Z.Conv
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
end Yuta.K10.Z.Conv
