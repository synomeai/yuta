import research.B51.Syntax
namespace B51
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
  | base : Par (.base k) (.base k)
  | node : Par a b → Par l p → Par r q → Par (.node k a l r) (.node k b p q)
  | elim : Par M N → Par z w → Par s t → Par x y → Par (.elim k M z s x) (.elim k N w t y)
  | stop : Par z w → Par (.elim k M z s (.base k)) w
  | descend : Par M N → Par z w → Par s t → Par a b → Par l p → Par r q →
      Par (.elim k M z s (.node k a l r)) (step k N w t b p q)
  | openPair : Par t s → Par a b → Par x y → Par (.split (.pack S a x) M t) (unpack s b y)
  | beta : Par t s → Par x y → Par (.app (.lam k u a t) x) (inst s y)

variable {n m : Nat} {a b c x y : Term n} {σ τ : Sub n m}

theorem Par.refl (a : Term n) : Par a a := by induction a <;> constructor <;> assumption

theorem Par.renamed (p : Par a b) (ρ : Ren n m) : Par (ren ρ a) (ren ρ b) := by
  induction p generalizing m with
  | beta _ _ l r => rw [ren_inst]; exact .beta (l _) (r _)
  | openPair _ _ _ t l r => rw [ren_unpack]; exact .openPair (t _) (l _) (r _)
  | descend _ _ _ _ _ _ a b c d e f =>
    rw [ren_step]; exact .descend (a _) (b _) (c _) (d _) (e _) (f _)
  | stop _ h => exact .stop (h _)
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
  | base => exact .base
  | node _ _ _ a b c => exact .node (a h) (b h) (c h)
  | elim _ _ _ _ a b c d => exact .elim (a h) (b h) (c h) (d h)
  | stop _ a => exact .stop (a h)
  | descend _ _ _ _ _ _ a b c d e f =>
    rw [sub_step]; exact .descend (a h) (b h) (c h) (d h) (e h) (f h)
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

theorem parallelStep {M N z w s t a b l p r q : Term n} {k : Key}
    (u : Par M N) (v : Par z w) (h : Par s t) (x : Par a b) (y : Par l p) (o : Par r q) :
    Par (step k M z s a l r) (step k N w t b p q) := by
  cases k with
  | mk slot shape =>
    cases shape with
    | unit => exact v
    | unary => exact .app (.app h y) (.elim u v h y)
    | chain => exact .app (.app (.app h x) y) (.elim u v h y)
    | binary => exact .app (.app (.app (.app (.app h x) y) o) (.elim u v h y)) (.elim u v h o)

theorem diamond (p : Par a b) (q : Par a c) : ∃ z, Par b z ∧ Par c z := by
  induction p with
  | node _ _ _ l m r =>
    cases q with
    | node a b c =>
      obtain ⟨_,i,j⟩ := l a
      obtain ⟨_,u,v⟩ := m b
      obtain ⟨_,x,y⟩ := r c
      exact ⟨_,.node i u x,.node j v y⟩
  | stop _ ih =>
    cases q with
    | stop z => exact ih z
    | elim _ z _ x =>
      cases x
      obtain ⟨_,u,v⟩ := ih z
      exact ⟨_,u,.stop v⟩
  | elim _ _ _ arg m z s x =>
    cases q with
    | stop w =>
      cases arg
      obtain ⟨_,u,v⟩ := z w
      exact ⟨_,.stop u,v⟩
    | elim a b c d =>
      obtain ⟨_,i,j⟩ := m a
      obtain ⟨_,u,v⟩ := z b
      obtain ⟨_,l,r⟩ := s c
      obtain ⟨_,p,t⟩ := x d
      exact ⟨_,.elim i u l p,.elim j v r t⟩
    | descend a b c d e f =>
      cases arg
      obtain ⟨_,i,j⟩ := m a
      obtain ⟨_,u,v⟩ := z b
      obtain ⟨_,l,r⟩ := s c
      obtain ⟨_,p,t⟩ := x (.node d e f)
      cases t with
      | node g h o =>
        cases p with
        | node A B C => exact ⟨_,.descend i u l A B C,parallelStep j v r g h o⟩
  | descend _ _ _ _ _ _ m z s a b c =>
    cases q with
    | descend M Z S A B C =>
      obtain ⟨_,i,j⟩ := m M
      obtain ⟨_,u,v⟩ := z Z
      obtain ⟨_,l,r⟩ := s S
      obtain ⟨_,p,t⟩ := a A
      obtain ⟨_,g,h⟩ := b B
      obtain ⟨_,o,w⟩ := c C
      exact ⟨_,parallelStep i u l p g o,parallelStep j v r t h w⟩
    | elim M Z S X =>
      cases X with
      | node A B C =>
        obtain ⟨_,i,j⟩ := m M
        obtain ⟨_,u,v⟩ := z Z
        obtain ⟨_,l,r⟩ := s S
        obtain ⟨_,p,t⟩ := a A
        obtain ⟨_,g,h⟩ := b B
        obtain ⟨_,o,w⟩ := c C
        exact ⟨_,parallelStep i u l p g o,.descend j v r t h w⟩
  | ref | base | univ | var => exact ⟨_,q,.refl _⟩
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
end B51

namespace B51
theorem fixedRef {t : Term n} (p : Steps (.ref k) t) : t = .ref k := by
  generalize e : Term.ref (n := n) k = x at p
  induction p with
  | refl => rfl
  | cons h _ ih => subst_vars; cases h; exact ih rfl

theorem separated {k j : Key} (p : Join (.ref k : Term n) (.ref j)) : k = j := by
  obtain ⟨_,x,y⟩ := p
  exact Term.ref.inj ((fixedRef x).symm.trans (fixedRef y))
end B51
