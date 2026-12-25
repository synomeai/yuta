import research.UK3.Parallel
import research.UK2.Normalization

/-! `UK2.compute` returns a normal form that the reduction rules reach. By
confluence it is the one that `UK2.norm` returns, so comparing types with it
means the same thing. -/
namespace UK3.Compute
open UK2 Expr UK2.Val

private theorem bindOK {α β : Type} {u : E α} {f : α → E β} {b : β} :
    (u >>= f) = .ok b ↔ ∃ a, u = .ok a ∧ f a = .ok b := by
  cases u <;> simp [Bind.bind,Except.bind]
private theorem pureOK {α : Type} {a b : α} : (pure a : E α) = .ok b ↔ a = b :=
  Except.ok.injEq a b |>.to_iff

/-! ### Substitutions -/

def push (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

theorem beta (s : Sub) (x t : Expr) : UK2.subst [x] (run (up s) t) = run (push s x) t := by
  rw [← runPlug,runRun]
  congr 1
  funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i =>
    rw [Function.comp_apply,up,runPlug]
    exact (cancel [x] 0 (s i)).trans (lift_zero _)

theorem two (s : Sub) (x y t : Expr) :
    UK2.subst [y,x] (run (up (up s)) t) = run (push (push s x) y) t := by
  rw [← runPlug,runRun]
  congr 1
  funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i =>
    cases i with
    | zero => simp [up,lift,mapVars,plug,push]
    | succ i =>
      rw [Function.comp_apply,up,up,lift_add,runPlug]
      exact (cancel [y,x] 0 (s i)).trans (lift_zero _)

def raise : Sub := fun i => .var (i+1)
theorem raised (t) : run raise t = lift 1 t := congrFun (runShift 1) t

theorem upFun (r s : Sub) : run (up r) ∘ up s = up (run r ∘ s) := by
  funext i
  cases i with
  | zero => simp [up]
  | succ i => simp only [Function.comp_apply,up]; exact runLift r 1 (s i)

theorem upComp (r s : Sub) (t) : run (up r) (run (up s) t) = run (up (run r ∘ s)) t := by
  rw [runRun,upFun]

/-! ### The term that a value stands for -/

mutual
def term (N : Nat) : Val → Expr
  | .free i => .var (N+i)
  | .level l => .var (N-1-l)
  | .global k => .global k
  | .univ l => .univ l
  | .fn g k b a t => run (scope N g) (.lam k b a t)
  | .pi g k b a t => run (scope N g) (.pi k b a t)
  | .sigma g b c a t => run (scope N g) (.sigma b c a t)
  | .fam k xs => .fam k (terms N xs)
  | .node k j xs => .intro k j (terms N xs)
  | .pair s x y => .pack (term N s) (term N x) (term N y)
  | .app f x => .app (term N f) (term N x)
  | .split x g m t => .split (term N x) (run (up (scope N g)) m) (run (up (up (scope N g))) t)
  | .elim g k p m bs x => .elim k p (run (scope N g) m) (bs.map (run (scope N g))) (term N x)
def terms (N : Nat) : List Val → List Expr
  | [] => []
  | v::vs => term N v :: terms N vs
def scope (N : Nat) : List Val → Sub
  | [] => fun i => .var (N+i)
  | v::g => fun | 0 => term N v | i+1 => scope N g i
end

def isFn : Val → Bool | .fn .. => true | _ => false
def isPair : Val → Bool | .pair .. => true | _ => false
def waits (k : String) (p : List (List Bool)) (bs : List Expr) : Val → Prop
  | .node l j xs => arm k l p bs j xs.length = none
  | _ => True

/- Levels are bound, and what waits has a reason to. -/
mutual
def Fine (N : Nat) : Val → Prop
  | .level l => l < N
  | .free _ | .global _ | .univ _ => True
  | .fn g _ _ _ _ | .pi g _ _ _ _ | .sigma g _ _ _ _ => FineAll N g
  | .fam _ xs | .node _ _ xs => FineAll N xs
  | .pair s x y => Fine N s ∧ Fine N x ∧ Fine N y
  | .app f x => Fine N f ∧ Fine N x ∧ isFn f = false
  | .split x g _ _ => Fine N x ∧ FineAll N g ∧ isPair x = false
  | .elim g k p _ bs x => Fine N x ∧ FineAll N g ∧ waits k p bs x
def FineAll (N : Nat) : List Val → Prop
  | [] => True
  | v::vs => Fine N v ∧ FineAll N vs
end

theorem scopePush (N v g) : scope N (v::g) = push (scope N g) (term N v) := by
  funext i; cases i <;> simp [scope,push]

theorem termsMap (N xs) : terms N xs = xs.map (term N) := by
  induction xs <;> simp_all [terms]

theorem scopeAt (N) (g : List Val) (i) :
    term N ((g[i]?).getD (.free (i-g.length))) = scope N g i := by
  induction g generalizing i with
  | nil => simp [scope,term]
  | cons v g ih =>
    cases i with
    | zero => simp [scope]
    | succ i => simpa [scope] using ih i

theorem fineAt {N} {g : List Val} (h : FineAll N g) (i) :
    Fine N ((g[i]?).getD (.free (i-g.length))) := by
  induction g generalizing i with
  | nil => simp [Fine]
  | cons v g ih =>
    simp only [FineAll] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using ih h.2 i

theorem scopeNil : run (scope 0 []) = id := by
  have h : scope 0 [] = plug [] := by funext i; simp [scope,plug]
  rw [h,runPlug,runEmpty]

/-- Opening a binder weakens what a value stands for. -/
theorem weaken (N : Nat) (v : Val) : Fine N v → Fine (N+1) v ∧ term (N+1) v = run raise (term N v) := by
  induction v using Val.rec (motive_2 := fun g => FineAll N g → FineAll (N+1) g ∧
      terms (N+1) g = (terms N g).map (run raise) ∧ scope (N+1) g = run raise ∘ scope N g) with
  | free i => intro _; simp [Fine,term,raise]; omega
  | level l => intro h; simp only [Fine] at h; simp [Fine,term,raise]; omega
  | global | univ => intro _; simp [Fine,term]
  | fn | pi | sigma =>
    rename_i ih; intro h; simp only [Fine] at h
    obtain ⟨a,_,c⟩ := ih h
    exact ⟨by simpa only [Fine] using a,by simp only [term,c]; rw [runRun]⟩
  | fam | node =>
    rename_i ih; intro h; simp only [Fine] at h
    obtain ⟨a,b,_⟩ := ih h
    exact ⟨by simpa only [Fine] using a,by simp only [term,b,runFam,runIntro]⟩
  | pair _ _ _ a b c =>
    intro h; simp only [Fine] at h
    obtain ⟨a,a'⟩ := a h.1; obtain ⟨b,b'⟩ := b h.2.1; obtain ⟨c,c'⟩ := c h.2.2
    exact ⟨by simp only [Fine]; exact ⟨a,b,c⟩,by simp only [term,a',b',c',runPack]⟩
  | app _ _ a b =>
    intro h; simp only [Fine] at h
    obtain ⟨a,a'⟩ := a h.1; obtain ⟨b,b'⟩ := b h.2.1
    exact ⟨by simp only [Fine]; exact ⟨a,b,h.2.2⟩,by simp only [term,a',b',runApp]⟩
  | split _ _ _ _ a b =>
    intro h; simp only [Fine] at h
    obtain ⟨a,a'⟩ := a h.1; obtain ⟨b,_,b'⟩ := b h.2.1
    refine ⟨by simp only [Fine]; exact ⟨a,b,h.2.2⟩,?_⟩
    simp only [term,a',b',runSplit]
    rw [upComp,upComp,upFun]
  | elim _ _ _ _ _ _ b a =>
    intro h; simp only [Fine] at h
    obtain ⟨a,a'⟩ := a h.1; obtain ⟨b,_,b'⟩ := b h.2.1
    refine ⟨by simp only [Fine]; exact ⟨a,b,h.2.2⟩,?_⟩
    simp only [term,a',b',runElim,List.map_map]
    rw [runRun]
    congr 1
    apply List.map_congr_left
    intro x _
    exact (runRun _ _ _).symm
  | nil => exact ⟨trivial,rfl,by funext i; simp [scope,raise]; omega⟩
  | cons v g a b =>
    rename_i h; simp only [FineAll] at h
    obtain ⟨a,a'⟩ := a h.1; obtain ⟨b,b',c⟩ := b h.2
    refine ⟨by simp only [FineAll]; exact ⟨a,b⟩,by simp only [terms,a',b',List.map_cons],?_⟩
    funext i
    cases i with
    | zero => simp [scope,a']
    | succ i => simp [scope,c]

/-! ### Evaluation -/

/-- What `eval` returns is well formed, and the kernel reaches it. -/
def Good (N : Nat) (t : Expr) (r : E Val) := ∀ v, r = .ok v → Fine N v ∧ Star t (term N v)

theorem starApp {f f' x x'} (p : Star f f') (q : Star x x') : Star (.app f x) (.app f' x') :=
  (p.map (.app · x) (fun h => .app h (.same _))).trans (q.map (.app f' ·) (fun h => .app (.same _) h))

inductive Stars : List Expr → List Expr → Prop where
  | nil : Stars [] []
  | cons : Star x y → Stars xs ys → Stars (x::xs) (y::ys)

theorem Stars.under {xs ys} (h : Stars xs ys) (f : List Expr → Expr)
    (k : ∀ {us vs}, Pars us vs → Par (f us) (f vs)) : Star (f xs) (f ys) := by
  induction h generalizing f with
  | nil => exact .refl
  | @cons x y xs ys a _ ih =>
    exact (a.map (fun w => f (w::xs)) (fun r => k (.cons r (.same _)))).trans
      (ih (fun ws => f (y::ws)) (fun r => k (.cons (.same _) r)))

theorem starPack {s s' x x' y y'} (a : Star s s') (b : Star x x') (c : Star y y') :
    Star (.pack s x y) (.pack s' x' y') :=
  ((a.map (.pack · x y) (fun h => .pack h (.same _) (.same _))).trans
    (b.map (.pack s' · y) (fun h => .pack (.same _) h (.same _)))).trans
    (c.map (.pack s' x' ·) (fun h => .pack (.same _) (.same _) h))

theorem starSplit {x x' m m' t t'} (a : Star x x') (b : Star m m') (c : Star t t') :
    Star (.split x m t) (.split x' m' t') :=
  ((a.map (.split · m t) (fun h => .split h (.same _) (.same _))).trans
    (b.map (.split x' · t) (fun h => .split (.same _) h (.same _)))).trans
    (c.map (.split x' m' ·) (fun h => .split (.same _) (.same _) h))

theorem starElim {k p m m' bs bs' x x'} (a : Star m m') (b : Stars bs bs') (c : Star x x') :
    Star (.elim k p m bs x) (.elim k p m' bs' x') :=
  ((a.map (.elim k p · bs x) (fun h => .elim h (.same _) (.same _))).trans
    (b.under (.elim k p m' · x) (fun h => .elim (.same _) h (.same _)))).trans
    (c.map (.elim k p m' bs' ·) (fun h => .elim (.same _) (.same _) h))

theorem eachGood {N g} {go : Expr → E Val} (ih : ∀ t, Good N (run (scope N g) t) (go t))
    (xs vs) (h : each go xs = .ok vs) :
    FineAll N vs ∧ vs.length = xs.length ∧ Stars (xs.map (run (scope N g))) (terms N vs) := by
  induction xs generalizing vs with
  | nil => simp only [each,pureOK] at h; subst vs; exact ⟨trivial,rfl,.nil⟩
  | cons x xs rec =>
    simp only [each,bindOK,pureOK] at h
    obtain ⟨v,a,ws,b,rfl⟩ := h
    obtain ⟨f,s⟩ := ih x v a
    obtain ⟨g,l,r⟩ := rec _ b
    exact ⟨by simp only [FineAll]; exact ⟨f,g⟩,by simp [l],.cons s r⟩

theorem callGood {N} {ev : List Val → Expr → E Val}
    (ih : ∀ g, FineAll N g → ∀ t, Good N (run (scope N g) t) (ev g t))
    (f x) (hf : Fine N f) (hx : Fine N x) : Good N (.app (term N f) (term N x)) (call ev f x) := by
  intro v h
  cases f with
  | fn g k b a t =>
    simp only [call] at h
    simp only [Fine] at hf
    obtain ⟨z,s⟩ := ih (x::g) (by simp only [FineAll]; exact ⟨hx,hf⟩) t v h
    rw [scopePush,← beta] at s
    simp only [term,runLam]
    exact ⟨z,.cons (.beta (.same _) (.same _)) s⟩
  | _ =>
    simp only [call,pureOK] at h
    subst v
    exact ⟨by rw [Fine]; exact ⟨hf,hx,rfl⟩,by simp only [term]; exact .refl⟩

theorem feedGood {N key p m bs} {ap : Val → Val → E Val} {again : Val → E Val}
    (hc : ∀ f x, Fine N f → Fine N x → Good N (.app (term N f) (term N x)) (ap f x))
    (hr : ∀ x, Fine N x → Good N (.elim key p m bs (term N x)) (again x)) :
    ∀ (xs : List (Val × Bool)) f t, (∀ x ∈ xs, Fine N x.1) → Fine N f → Star t (term N f) →
      Good N (apps t (inputs key p m bs (xs.map fun x => term N x.1) (xs.map Prod.snd)))
        (feed ap again f xs) := by
  intro xs
  induction xs with
  | nil => intro f t _ hf s v h; simp only [feed,pureOK] at h; subst v; exact ⟨hf,by simpa [inputs,apps] using s⟩
  | cons z xs ih =>
    intro f t all hf s v h
    obtain ⟨x,r⟩ := z
    have hx := all _ (List.mem_cons_self ..)
    have rest : ∀ y ∈ xs, Fine N y.1 := fun y m => all y (List.mem_cons_of_mem _ m)
    simp only [feed,bindOK] at h
    obtain ⟨f',a,h⟩ := h
    obtain ⟨hf',a⟩ := hc f x hf hx _ a
    have one := (starApp s (.refl (t := term N x))).trans a
    cases r with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at h
      simpa [inputs,apps] using ih f' _ rest hf' one v h
    | true =>
      simp only [ite_true,bindOK] at h
      obtain ⟨y,b,f2,c,h⟩ := h
      obtain ⟨hy,b⟩ := hr x hx _ b
      obtain ⟨h2,c⟩ := hc f' y hf' hy _ c
      simpa [inputs,apps] using ih f2 _ rest h2 ((starApp one b).trans c) v h

theorem armSome {k l p bs j n b bits} (h : arm k l p bs j n = some (b,bits)) :
    k = l ∧ bs[j]? = some b ∧ p[j]? = some bits ∧ bits.length = n := by
  unfold arm at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption,by assumption,by assumption,by assumption⟩

theorem fineMem {N xs} (h : FineAll N xs) : ∀ x ∈ xs, Fine N x := by
  induction xs with
  | nil => intro _ m; cases m
  | cons y ys ih =>
    simp only [FineAll] at h
    intro x m
    rcases List.mem_cons.mp m with e | e
    · cases e; exact h.1
    · exact ih h.2 x e

theorem sound (N n : Nat) :
    (∀ g, FineAll N g → ∀ t, Good N (run (scope N g) t) (eval n g t)) ∧
    (∀ g, FineAll N g → ∀ k p m bs x, Fine N x → Good N
      (.elim k p (run (scope N g) m) (bs.map (run (scope N g))) (term N x))
      (Val.dispatch n g k p m bs x)) := by
  induction n with
  | zero => constructor <;> intros <;> intro _ h <;> simp [eval,Val.dispatch] at h <;> contradiction
  | succ n ih =>
    obtain ⟨ev,di⟩ := ih
    constructor
    · intro g hg t v h
      cases t with
      | var i =>
        simp only [eval,Val.evalLayer,pureOK] at h; subst v
        exact ⟨fineAt hg i,by rw [runVar,scopeAt]; exact .refl⟩
      | global | univ =>
        simp only [eval,Val.evalLayer,pureOK] at h; subst v
        exact ⟨by simp only [Fine],by simp only [term,runGlobal,runUniv]; exact .refl⟩
      | lam | pi | sigma =>
        simp only [eval,Val.evalLayer,pureOK] at h; subst v
        exact ⟨by simpa only [Fine] using hg,by simp only [term]; exact .refl⟩
      | fam k xs =>
        simp only [eval,Val.evalLayer,bindOK,pureOK] at h
        obtain ⟨vs,a,rfl⟩ := h
        obtain ⟨a,_,b⟩ := eachGood (ev g hg) _ _ a
        exact ⟨by simpa only [Fine] using a,by rw [runFam,term]; exact b.under (.fam k) (fun r => .fam r)⟩
      | intro k j xs =>
        simp only [eval,Val.evalLayer,bindOK,pureOK] at h
        obtain ⟨vs,a,rfl⟩ := h
        obtain ⟨a,_,b⟩ := eachGood (ev g hg) _ _ a
        exact ⟨by simpa only [Fine] using a,by rw [runIntro,term]; exact b.under (.intro k j) (fun r => .intro r)⟩
      | pack s x y =>
        simp only [eval,Val.evalLayer,bindOK,pureOK] at h
        obtain ⟨s',a,x',b,y',c,rfl⟩ := h
        obtain ⟨a,a'⟩ := ev g hg _ _ a
        obtain ⟨b,b'⟩ := ev g hg _ _ b
        obtain ⟨c,c'⟩ := ev g hg _ _ c
        exact ⟨by simp only [Fine]; exact ⟨a,b,c⟩,by rw [runPack,term]; exact starPack a' b' c'⟩
      | app f x =>
        simp only [eval,Val.evalLayer,bindOK] at h
        obtain ⟨f',a,x',b,h⟩ := h
        obtain ⟨a,a'⟩ := ev g hg _ _ a
        obtain ⟨b,b'⟩ := ev g hg _ _ b
        obtain ⟨c,c'⟩ := callGood ev f' x' a b v h
        exact ⟨c,by rw [runApp]; exact (starApp a' b').trans c'⟩
      | split x m t =>
        simp only [eval,Val.evalLayer,bindOK] at h
        obtain ⟨w,a,h⟩ := h
        obtain ⟨a,a'⟩ := ev g hg _ _ a
        rw [runSplit]
        cases w with
        | pair s x' y' =>
          simp only at h
          simp only [Fine] at a
          obtain ⟨b,b'⟩ := ev (y'::x'::g) (by simp only [FineAll]; exact ⟨a.2.2,a.2.1,hg⟩) _ v h
          rw [scopePush,scopePush,← two] at b'
          simp only [term] at a'
          exact ⟨b,(starSplit a' .refl .refl).trans (.cons (.pair (.same _) (.same _) (.same _)) b')⟩
        | _ =>
          simp only [pureOK] at h
          subst v
          exact ⟨by rw [Fine]; exact ⟨a,hg,rfl⟩,by simp only [term] at a' ⊢; exact starSplit a' .refl .refl⟩
      | elim k p m bs x =>
        simp only [eval,Val.evalLayer,bindOK] at h
        obtain ⟨w,a,h⟩ := h
        obtain ⟨a,a'⟩ := ev g hg _ _ a
        obtain ⟨b,b'⟩ := di g hg k p m bs w a v h
        rw [runElim]
        exact ⟨b,(a'.map (.elim k p _ _ ·) (fun r => .elim (.same _) (.same _) r)).trans b'⟩
    · intro g hg k p m bs x hx v h
      cases x with
      | node l j xs =>
        simp only [Val.dispatch,Val.dispatchLayer] at h
        split at h
        · rename_i b bits e
          obtain ⟨rfl,ba,pa,len⟩ := armSome e
          simp only [bindOK] at h
          obtain ⟨f,a,h⟩ := h
          obtain ⟨a,a'⟩ := ev g hg _ _ a
          simp only [Fine] at hx
          have s := feedGood (key := k) (p := p) (m := run (scope N g) m) (bs := bs.map (run (scope N g)))
            (callGood ev) (di g hg k p m bs) (xs.zip bits) f _
            (fun x m => fineMem hx _ (List.of_mem_zip m).1) a a' v h
          have l : (xs.zip bits).map (fun x => term N x.1) = xs.map (term N) := by
            rw [show (fun x : Val × Bool => term N x.1) = term N ∘ Prod.fst from rfl,← List.map_map,
              List.map_fst_zip (by omega)]
          rw [l,List.map_snd_zip (by omega)] at s
          simp only [term,termsMap]
          exact ⟨s.1,.cons (.iota (.same _) (.same _) (.same _) (by simp [ba]) pa (by simpa using len)) s.2⟩
        · rename_i e
          cases h
          exact ⟨by rw [Fine]; exact ⟨hx,hg,by simpa only [waits] using e⟩,by simp only [term]; exact .refl⟩
      | _ =>
        simp only [Val.dispatch,Val.dispatchLayer,pureOK] at h
        subst v
        exact ⟨by rw [Fine]; exact ⟨hx,hg,by simp only [waits]⟩,by simp only [term]; exact .refl⟩

/-! ### Reading the result -/

/-- No step is possible anywhere. Unlike `normal`, names may remain. -/
def settled : Expr → Bool
  | .global _ | .var _ | .univ _ => true
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => settled a && settled b
  | .app f x => (step (.app f x)).isNone && settled f && settled x
  | .pack a x y => settled a && settled x && settled y
  | .split x m t => (step (.split x m t)).isNone && settled x && settled m && settled t
  | .intro _ _ xs | .fam _ xs => (xs.map settled).all id
  | .elim k p m bs x =>
    (step (.elim k p m bs x)).isNone && settled m && (bs.map settled).all id && settled x

theorem headSettled (t : Expr) (h : settled t = true) : step t = none := by
  cases t <;> try rfl
  all_goals simp [settled] at h
  all_goals first | exact h.1.1.1 | exact h.1.1

theorem stable {t u} (p : Par t u) (n : settled t = true) : t = u := by
  induction p using Par.rec (motive_2 := fun xs ys _ => (xs.map settled).all id = true → xs = ys) with
  | iota _ bs xs arm path len _ _ _ =>
    rename_i bs0 _ _ _ j _ _ _ _ _ _ _
    have lt := (List.getElem?_eq_some_iff.mp arm).choose
    rw [← bs.size] at lt
    have h := headSettled _ n
    rw [dispatch (List.getElem?_eq_getElem lt) path (len.trans xs.size.symm)] at h
    contradiction
  | beta | pair => have h := headSettled _ n; contradiction
  | univ | var | global | nil => rfl
  | cons _ _ l r =>
    rename_i k
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at k
    rw [l k.1,r k.2]
  | pi _ _ l r | lam _ _ l r | sigma _ _ l r =>
    simp only [settled,Bool.and_eq_true] at n
    rw [l n.1,r n.2]
  | app _ _ l r =>
    simp only [settled,Bool.and_eq_true] at n
    rw [l n.1.2,r n.2]
  | pack _ _ _ l r s =>
    simp only [settled,Bool.and_eq_true] at n
    rw [l n.1.1,r n.1.2,s n.2]
  | split _ _ _ l r s | elim _ _ _ l r s =>
    simp only [settled,Bool.and_eq_true] at n
    rw [l n.1.1.2,r n.1.2,s n.2]
  | intro _ l | fam _ l => rw [l (by simpa only [settled] using n)]

theorem starSettled {t u} (p : Star t u) (n : settled t = true) : t = u := by
  induction p with
  | refl => rfl
  | cons q _ ih => cases stable q n; exact ih n

theorem unique {a b} (p : Join a b) (l : settled a = true) (r : settled b = true) : a = b := by
  obtain ⟨_,u,v⟩ := p
  exact (starSettled u l).trans (starSettled v r).symm

/-- What `readback` returns has no step left, and the kernel reaches it. -/
def Read (t : Expr) (r : E Expr) := ∀ u, r = .ok u → Star t u ∧ settled u = true

theorem mapRead {go : α → E Expr} {f : α → Expr} (xs : List α) (ih : ∀ x ∈ xs, Read (f x) (go x))
    (us) (h : xs.mapM go = .ok us) :
    us.length = xs.length ∧ Stars (xs.map f) us ∧ (us.map settled).all id = true := by
  induction xs generalizing us with
  | nil => cases h; exact ⟨rfl,.nil,rfl⟩
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨u,a,ws,b,rfl⟩ := h
    obtain ⟨a,a'⟩ := ih x (List.mem_cons_self ..) _ a
    obtain ⟨l,b,b'⟩ := rec (fun y m => ih y (List.mem_cons_of_mem _ m)) _ b
    exact ⟨by simp [l],.cons a b,by simp only [List.map_cons,List.all_cons,id_eq,a',b',Bool.and_self]⟩

theorem mapSize {go : α → E Expr} {xs : List α} {us} (h : xs.mapM go = .ok us) :
    us.length = xs.length := by
  induction xs generalizing us with
  | nil => cases h; rfl
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨u,_,ws,b,rfl⟩ := h
    simp [rec b]

theorem open_ (d) {g} (h : FineAll d g) :
    FineAll (d+1) (.level d::g) ∧ scope (d+1) (.level d::g) = up (scope d g) := by
  have go : ∀ {g}, FineAll d g → FineAll (d+1) g ∧ ∀ i, scope (d+1) g i = lift 1 (scope d g i) := by
    intro g h
    induction g with
    | nil => exact ⟨trivial,fun i => by rw [← raised]; simp [scope,raise]; omega⟩
    | cons v g ih =>
      simp only [FineAll] at h
      obtain ⟨a,b⟩ := weaken d v h.1
      obtain ⟨c,e⟩ := ih h.2
      refine ⟨by simp only [FineAll]; exact ⟨a,c⟩,fun i => ?_⟩
      cases i with
      | zero => simp only [scope,b,raised]
      | succ i => simp only [scope,e]
  obtain ⟨a,b⟩ := go h
  refine ⟨by simp only [FineAll,Fine]; exact ⟨by omega,a⟩,?_⟩
  funext i
  cases i with
  | zero => simp [scope,term,up]
  | succ i => simp only [scope,up,b]

theorem stuckApp {n d f u} (h : readback n d f = .ok u) (no : isFn f = false) (x) :
    step (.app u x) = none := by
  cases n with
  | zero => simp [readback] at h
  | succ n =>
    cases f <;> simp only [readback,Val.readLayer,bindOK,pureOK] at h <;> try contradiction
    all_goals first
      | (subst u; rfl)
      | (obtain ⟨_,_,rfl⟩ := h; rfl)
      | (obtain ⟨_,_,_,_,rfl⟩ := h; rfl)
      | (obtain ⟨_,_,_,_,_,_,rfl⟩ := h; rfl)
      | (obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h; rfl)
      | skip

theorem read (n : Nat) : ∀ d v, Fine d v → Read (term d v) (readback n d v) := by
  induction n with
  | zero => intro _ _ _ _ h; simp [readback] at h
  | succ n ih =>
    intro d v fv u h
    have shut : ∀ {g}, FineAll d g → ∀ t, Read (run (scope d g) t) (eval n g t >>= readback n d) := by
      intro g hg t u h
      rw [bindOK] at h
      obtain ⟨w,a,b⟩ := h
      obtain ⟨a,a'⟩ := (sound d n).1 g hg t w a
      obtain ⟨b,b'⟩ := ih d w a _ b
      exact ⟨a'.trans b,b'⟩
    have under : ∀ {g}, FineAll d g → ∀ t,
        Read (run (up (scope d g)) t) (eval n (.level d::g) t >>= readback n (d+1)) := by
      intro g hg t u h
      rw [bindOK] at h
      obtain ⟨w,a,b⟩ := h
      obtain ⟨c,e⟩ := open_ d hg
      obtain ⟨a,a'⟩ := (sound (d+1) n).1 _ c t w a
      obtain ⟨b,b'⟩ := ih (d+1) w a _ b
      rw [e] at a'
      exact ⟨a'.trans b,b'⟩
    cases v with
    | free | global | univ =>
      simp only [readback,Val.readLayer,pureOK] at h; subst u; exact ⟨by simp only [term]; exact .refl,by simp only [settled]⟩
    | level l =>
      simp only [readback,Val.readLayer,pureOK] at h; subst u; exact ⟨by simp only [term]; exact .refl,by simp only [settled]⟩
    | fn g k b a t =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨a',⟨_,x,y⟩,t',⟨_,z,w⟩,rfl⟩ := h
      obtain ⟨p,p'⟩ := shut fv a a' (bindOK.mpr ⟨_,x,y⟩)
      obtain ⟨q,q'⟩ := under fv t t' (bindOK.mpr ⟨_,z,w⟩)
      refine ⟨?_,by simp [settled,p',q']⟩
      simp only [term,runLam]
      exact (p.map (.lam k b · _) (fun r => .lam r (.same _))).trans (q.map (.lam k b _ ·) (fun r => .lam (.same _) r))
    | pi g k b a t =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨a',⟨_,x,y⟩,t',⟨_,z,w⟩,rfl⟩ := h
      obtain ⟨p,p'⟩ := shut fv a a' (bindOK.mpr ⟨_,x,y⟩)
      obtain ⟨q,q'⟩ := under fv t t' (bindOK.mpr ⟨_,z,w⟩)
      refine ⟨?_,by simp [settled,p',q']⟩
      simp only [term,runPi]
      exact (p.map (.pi k b · _) (fun r => .pi r (.same _))).trans (q.map (.pi k b _ ·) (fun r => .pi (.same _) r))
    | sigma g k b a t =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨a',⟨_,x,y⟩,t',⟨_,z,w⟩,rfl⟩ := h
      obtain ⟨p,p'⟩ := shut fv a a' (bindOK.mpr ⟨_,x,y⟩)
      obtain ⟨q,q'⟩ := under fv t t' (bindOK.mpr ⟨_,z,w⟩)
      refine ⟨?_,by simp [settled,p',q']⟩
      simp only [term,runSigma]
      exact (p.map (.sigma k b · _) (fun r => .sigma r (.same _))).trans (q.map (.sigma k b _ ·) (fun r => .sigma (.same _) r))
    | fam k xs =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨us,a,rfl⟩ := h
      obtain ⟨_,p,q⟩ := mapRead (f := term d) xs (fun x m => ih d x (fineMem fv x m)) us a
      exact ⟨by rw [term,termsMap]; exact p.under (.fam k) (fun r => .fam r),by simpa only [settled] using q⟩
    | node k j xs =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨us,a,rfl⟩ := h
      obtain ⟨_,p,q⟩ := mapRead (f := term d) xs (fun x m => ih d x (fineMem fv x m)) us a
      exact ⟨by rw [term,termsMap]; exact p.under (.intro k j) (fun r => .intro r),by simpa only [settled] using q⟩
    | pair s x y =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨_,a,_,b,_,c,rfl⟩ := h
      obtain ⟨a,a'⟩ := ih d _ fv.1 _ a
      obtain ⟨b,b'⟩ := ih d _ fv.2.1 _ b
      obtain ⟨c,c'⟩ := ih d _ fv.2.2 _ c
      exact ⟨by rw [term]; exact starPack a b c,by simp [settled,a',b',c']⟩
    | app f x =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨_,a,_,b,rfl⟩ := h
      have no := stuckApp a fv.2.2
      obtain ⟨a,a'⟩ := ih d _ fv.1 _ a
      obtain ⟨b,b'⟩ := ih d _ fv.2.1 _ b
      exact ⟨by rw [term]; exact starApp a b,by simp [settled,a',b',no]⟩
    | split x g m t =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨x',a,m',⟨_,b,c⟩,w,e,t',f,rfl⟩ := h
      have no : step (.split x' m' t') = none := by
        cases n with
        | zero => simp [readback] at a
        | succ n =>
          have np := fv.2.2
          cases x <;> simp only [readback,Val.readLayer,bindOK,pureOK] at a <;> try contradiction
          all_goals first
            | (subst x'; rfl)
            | (obtain ⟨_,_,rfl⟩ := a; rfl)
            | (obtain ⟨_,_,_,_,rfl⟩ := a; rfl)
            | (obtain ⟨_,_,_,_,_,_,rfl⟩ := a; rfl)
            | (obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := a; rfl)
      obtain ⟨a,a'⟩ := ih d _ fv.1 _ a
      obtain ⟨b,b'⟩ := under fv.2.1 m m' (bindOK.mpr ⟨_,b,c⟩)
      obtain ⟨o,o'⟩ := open_ d fv.2.1
      obtain ⟨p,p'⟩ := open_ (d+1) o
      obtain ⟨e,e'⟩ := (sound (d+2) n).1 _ p t w e
      obtain ⟨f,f'⟩ := ih (d+2) w e _ f
      rw [p',o'] at e'
      exact ⟨by rw [term]; exact starSplit a b (e'.trans f),by simp [settled,a',b',f',no]⟩
    | elim g k p m bs x =>
      simp only [Fine] at fv
      simp only [readback,Val.readLayer,bindOK,pureOK] at h
      obtain ⟨m',⟨_,a,b⟩,bs',c,x',e,rfl⟩ := h
      obtain ⟨a,a'⟩ := shut fv.2.1 m m' (bindOK.mpr ⟨_,a,b⟩)
      obtain ⟨len,c,c'⟩ := mapRead (f := run (scope d g)) bs (fun b _ => shut fv.2.1 b) bs' c
      have no : step (.elim k p m' bs' x') = none := by
        cases n with
        | zero => simp [readback] at e
        | succ n =>
          have w := fv.2.2
          cases x <;> simp only [readback,Val.readLayer,bindOK,pureOK] at e
          case node l j xs =>
            obtain ⟨us,q,rfl⟩ := e
            have lu := mapSize q
            simp only [waits,arm] at w
            by_cases kl : k = l
            · subst l
              cases arm : bs'[j]? with
              | none => simp [step,guard,arm]
              | some b =>
                cases route : p[j]? with
                | none => simp [step,guard,arm,route]
                | some bits =>
                  have lt := (List.getElem?_eq_some_iff.mp arm).choose
                  rw [len] at lt
                  simp only [ite_true,List.getElem?_eq_getElem lt,route] at w
                  split at w
                  · contradiction
                  · rename_i ne
                    rw [← lu] at ne
                    simp [step,guard,arm,route,ne]
            · simp [step,guard,kl]
          all_goals first
            | (subst x'; rfl)
            | (obtain ⟨_,_,rfl⟩ := e; rfl)
            | (obtain ⟨_,_,_,_,rfl⟩ := e; rfl)
            | (obtain ⟨_,_,_,_,_,_,rfl⟩ := e; rfl)
            | (obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := e; rfl)
      obtain ⟨e,e'⟩ := ih d _ fv.1 _ e
      exact ⟨by rw [term]; exact starElim a c e,by
        simp only [settled,no,a',c',e',Option.isNone_none,Bool.and_self]⟩

/-! ### The normal form -/

theorem correct {n t u} (h : computeAt n t = .ok u) : Star t u ∧ settled u = true := by
  simp only [computeAt,bindOK] at h
  obtain ⟨v,a,b⟩ := h
  obtain ⟨a,a'⟩ := (sound 0 n).1 [] trivial t v a
  rw [scopeNil] at a'
  obtain ⟨b,b'⟩ := read n 0 v a _ b
  exact ⟨a'.trans b,b'⟩

theorem star {n t u} (h : computeAt n t = .ok u) : Star t u := (correct h).1

#print axioms correct
end UK3.Compute
