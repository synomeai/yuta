import research.B53.Syntax
namespace B53
inductive Par : {n : Nat} → Term n → Term n → Prop where
  | univ : Par (.univ i) (.univ i)
  | var : Par (.var i) (.var i)
  | pi : Par a b → Par t s → Par (.pi k u a t) (.pi k u b s)
  | lam : Par a b → Par t s → Par (.lam k u a t) (.lam k u b s)
  | app : Par f g → Par x y → Par (.app f x) (.app g y)
  | sigma : Par a b → Par t s → Par (.sigma u v a t) (.sigma u v b s)
  | pack : Par S T → Par a b → Par x y → Par (.pack S a x) (.pack T b y)
  | split : Par r z → Par M N → Par t s → Par (.split r M t) (.split z N s)
  | ref : Par (.ref k) (.ref k)
  | node {k : Key} {j : YutaRun.Direct.Tag k.decl} {xs ys : Pos k j → Term n} : (∀ i, Par (xs i) (ys i)) → Par (.node k j xs) (.node k j ys)
  | elim {k : Key} {f g : YutaRun.Direct.Tag k.decl → Term n} : Par M N → (∀ i, Par (f i) (g i)) → Par x y → Par (.elim k p M f x) (.elim k p N g y)
  | descend {k : Key} {j : YutaRun.Direct.Tag k.decl} {f g : YutaRun.Direct.Tag k.decl → Term n} {xs ys : Pos k j → Term n} : Par M N → (∀ i, Par (f i) (g i)) → (∀ i, Par (xs i) (ys i)) →
      Par (.elim k p M f (.node k j xs)) (step k p j N g ys)
  | openPair : Par t s → Par a b → Par x y → Par (.split (.pack S a x) M t) (unpack s b y)
  | beta : Par t s → Par x y → Par (.app (.lam k u a t) x) (inst s y)

variable {n m : Nat} {a b c x y : Term n} {σ τ : Sub n m}

theorem Par.refl (a : Term n) : Par a a := by induction a <;> constructor <;> assumption

theorem Par.renamed (p : Par a b) (ρ : Ren n m) : Par (ren ρ a) (ren ρ b) := by
  induction p generalizing m with
  | beta _ _ l r => rw [ren_inst]; exact .beta (l _) (r _)
  | openPair _ _ _ t l r => rw [ren_unpack]; exact .openPair (t _) (l _) (r _)
  | descend _ _ _ a b c =>
    rw [ren_step]; exact .descend (a _) (fun i => b i _) (fun i => c i _)
  | node _ f => exact .node fun i => f i _
  | elim _ _ _ a b c => exact .elim (a _) (fun i => b i _) (c _)
  | _ => simp only [ren]; constructor <;> apply_assumption

theorem parLift (h : ∀ i, Par (σ i) (τ i)) (i : Fin (n+1)) :
    Par (under σ i) (under τ i) := by
  cases i using Fin.cases with
  | zero => exact .var
  | succ i => exact (h i).renamed Fin.succ

theorem Par.subst (p : Par a b) (h : ∀ i, Par (σ i) (τ i)) :
    Par (sub σ a) (sub τ b) := by
  induction p generalizing m with
  | ref => exact .ref
  | node _ f => exact .node fun i => f i h
  | elim _ _ _ a b c => exact .elim (a h) (fun i => b i h) (c h)
  | descend _ _ _ a b c =>
    rw [sub_step]; exact .descend (a h) (fun i => b i h) (fun i => c i h)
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

theorem parallelStep {k : Key} {p : Routes} {j : YutaRun.Direct.Tag k.decl}
    {M N : Term n} {f g : YutaRun.Direct.Tag k.decl → Term n} {xs ys : Pos k j → Term n}
    (a : Par M N) (b : ∀ i, Par (f i) (g i)) (c : ∀ i, Par (xs i) (ys i)) :
    Par (step k p j M f xs) (step k p j N g ys) := by
  suffices ∀ is u v, Par u v → Par (feed k p j M f xs u is) (feed k p j N g ys v is)
    from this _ _ _ (b j)
  intro is
  induction is with
  | nil => exact fun _ _ h => h
  | cons i is ih =>
    intro u v h
    simp only [feed]
    split
    · exact ih _ _ (.app (.app h (c i)) (.elim a b (c i)))
    · exact ih _ _ (.app h (c i))

theorem together {I : Type} {u v w : I → Term n}
    (h : ∀ i, ∀ {z}, Par (u i) z → ∃ t, Par (v i) t ∧ Par z t)
    (q : ∀ i, Par (u i) (w i)) :
    ∃ t : I → Term n, (∀ i, Par (v i) (t i)) ∧ ∀ i, Par (w i) (t i) := by
  let c := fun i => h i (q i)
  exact ⟨fun i => Classical.choose (c i),fun i => (Classical.choose_spec (c i)).1,
    fun i => (Classical.choose_spec (c i)).2⟩

theorem diamond (p : Par a b) (q : Par a c) : ∃ z, Par b z ∧ Par c z := by
  induction p with
  | node _ h =>
    cases q with
    | node u =>
      obtain ⟨_,x,y⟩ := together @h u
      exact ⟨_,.node x,.node y⟩
  | elim _ _ arg a b c =>
    cases q with
    | elim m f v =>
      obtain ⟨_,i,j⟩ := a m
      obtain ⟨_,l,r⟩ := together @b f
      obtain ⟨_,x,y⟩ := c v
      exact ⟨_,.elim i l x,.elim j r y⟩
    | descend m f xs =>
      cases arg
      obtain ⟨_,i,j⟩ := a m
      obtain ⟨_,l,r⟩ := together @b f
      obtain ⟨_,x,y⟩ := c (.node xs)
      cases x with
      | node u =>
        cases y with
        | node v => exact ⟨_,.descend i l u,parallelStep j r v⟩
  | descend _ _ _ a b c =>
    cases q with
    | descend m f xs =>
      obtain ⟨_,i,j⟩ := a m
      obtain ⟨_,l,r⟩ := together @b f
      obtain ⟨_,x,y⟩ := together @c xs
      exact ⟨_,parallelStep i l x,parallelStep j r y⟩
    | elim m f v =>
      cases v with
      | node xs =>
        obtain ⟨_,i,j⟩ := a m
        obtain ⟨_,l,r⟩ := together @b f
        obtain ⟨_,x,y⟩ := together @c xs
        exact ⟨_,parallelStep i l x,.descend j r y⟩
  | ref | univ | var => exact ⟨_,q,.refl _⟩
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

theorem strip (p : Steps a b) (q : Par a c) : ∃ z, Par b z ∧ Steps c z := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,l,r⟩ := diamond h q
    obtain ⟨_,s,t⟩ := ih l
    exact ⟨_,s,.cons r t⟩


def Join (a b : Term n) := ∃ z, Steps a z ∧ Steps b z
theorem confluence (l : Steps a b) (r : Steps a c) : Join b c := by
  induction l generalizing c with
  | refl => exact ⟨_,r,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,u,v⟩ := strip r h
    obtain ⟨_,s,t⟩ := ih v
    exact ⟨_,s,(Steps.cons u .refl).trans t⟩

theorem Steps.substitute (h : Steps a b) (s : Sub n m) :
    Steps (sub s a) (sub s b) := by
  induction h with
  | refl => exact .refl
  | cons p _ ih => exact .cons (p.subst (fun _ => .refl _)) ih

theorem Join.substitute (h : Join a b) (s : Sub n m) : Join (sub s a) (sub s b) := by
  obtain ⟨_,l,r⟩ := h
  exact ⟨_,l.substitute s,r.substitute s⟩
end B53

namespace B53
theorem fixedRef {t : Term n} (p : Steps (.ref k) t) : t = .ref k := by
  generalize e : Term.ref (n := n) k = x at p
  induction p with
  | refl => rfl
  | cons h _ ih => subst_vars; cases h; exact ih rfl

theorem separated {k j : Key} (p : Join (.ref k : Term n) (.ref j)) : k = j := by
  obtain ⟨_,x,y⟩ := p
  exact Term.ref.inj ((fixedRef x).symm.trans (fixedRef y))
end B53
