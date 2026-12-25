import research.UK3.Weave

/-! Permission to copy, after linking. The checker asks every binder that may be
used many times for evidence that values of its type may be shared. `Judges`
does not record this, so `weaveSound` does not speak of it. Here the evidence is
followed through the same morphism: `weaveShares`. -/
namespace UK3
open UK2

variable {data : List String}

/-- The type of a binder that may be copied reaches one that may be shared. -/
def Share (data : List String) (b : Binder) : Prop :=
  (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true →
    ∃ u, Star b.ty u ∧ shareShape data u = true

/-- Every binder inside a term has its evidence. -/
inductive Evident (data : List String) : Expr → Prop where
  | univ : Evident data (.univ l)
  | var : Evident data (.var i)
  | global : Evident data (.global k)
  | pi : Share data ⟨b,a⟩ → Evident data a → Evident data t → Evident data (.pi k b a t)
  | lam : Share data ⟨b,a⟩ → Evident data a → Evident data t → Evident data (.lam k b a t)
  | sigma : Share data ⟨b,a⟩ → Share data ⟨c,t⟩ → Evident data a → Evident data t →
      Evident data (.sigma b c a t)
  | app : Evident data f → Evident data x → Evident data (.app f x)
  | pack : Evident data s → Evident data x → Evident data y → Evident data (.pack s x y)
  | split : Evident data x → Evident data m → Evident data t → Evident data (.split x m t)
  | fam : (∀ x ∈ xs, Evident data x) → Evident data (.fam k xs)
  | intro : (∀ x ∈ xs, Evident data x) → Evident data (.intro k j xs)
  | elim : Evident data m → (∀ x ∈ bs, Evident data x) → Evident data x → Evident data (.elim k p m bs x)

theorem validated {b : Binder} (ok : b.validate data = .ok ()) : Share data b := by
  intro on
  unfold Binder.validate at ok
  simp only [on,ite_true,bindOK] at ok
  obtain ⟨u,run,ok⟩ := ok
  split at ok
  · exact ⟨u,Compute.star run,by assumption⟩
  · contradiction

/-! What the checker accepts is evident -/

theorem argumentsEvident {check : Bool → Expr → E Info} (ih : ∀ {live x p}, check live x = .ok p → Evident data x)
    {live seen bs xs u} (ok : checkArgsFrom check live seen bs xs = .ok u) : ∀ x ∈ xs, Evident data x := by
  induction bs generalizing seen xs u with
  | nil => cases xs with
    | nil => simp
    | cons => simp [checkArgsFrom,throw] at ok
  | cons b bs rec =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [checkArgsFrom,bindOK,pureOK] at ok
      obtain ⟨_,a,_,_,_,tail,_⟩ := ok
      exact List.forall_mem_cons.mpr ⟨ih a,rec tail⟩

theorem branchesEvident {d : Env} {n live g key m} {plans : List (List YutaUsage.Mode × Info)}
    (ih : ∀ {live g t p}, infer d n live g t = .ok p → Evident data t) {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n live g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : ∀ x ∈ cs, Evident data x.2.2 := by
  induction cs generalizing plans with
  | nil => simp
  | cons x xs rec =>
    rw [List.mapM_cons] at ok
    simp only [bindOK,pureOK] at ok
    obtain ⟨_,⟨_,_,_,term,_⟩,_,tail,_⟩ := ok
    exact List.forall_mem_cons.mpr ⟨ih term,rec tail⟩

theorem inferEvident (d : Env) : ∀ n {live g t p}, infer d n live g t = .ok p → Evident d.data t
  | 0,_,_,_,_,h => by rw [infer] at h; contradiction
  | n+1,live,g,t,p,h => by
    have ih := @inferEvident d n
    cases t <;> simp only [infer,bindOK,pureOK,checkArgs,discardOK] at h
    case univ => exact .univ
    case var => exact .var
    case global => exact .global
    case pi =>
      obtain ⟨_,⟨_,a,_⟩,_,v,_,⟨_,b,_⟩,_⟩ := h
      exact .pi (validated v) (ih a) (ih b)
    case sigma =>
      obtain ⟨_,⟨_,a,_⟩,_,v,_,⟨_,b,_⟩,_,w,_⟩ := h
      exact .sigma (validated v) (validated w) (ih a) (ih b)
    case lam =>
      obtain ⟨_,⟨_,_,a,_⟩,_,v,_,b,_⟩ := h
      exact .lam (validated v) (ih a) (ih b)
    case app =>
      obtain ⟨_,a,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        exact .app (ih a) (argumentsEvident ih u _ (by simp))
      · contradiction
    case pack =>
      obtain ⟨_,⟨_,_,a,_⟩,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        have all := argumentsEvident ih u
        exact .pack (ih a) (all _ (by simp)) (all _ (by simp))
      · contradiction
    case split =>
      obtain ⟨_,x,_,_,h⟩ := h
      split at h
      · simp only [bindOK,pureOK,discardOK] at h
        obtain ⟨_,⟨_,_,m,_⟩,_,e,_⟩ := h
        exact .split (ih x) (ih m) (ih e)
      · contradiction
    case fam =>
      obtain ⟨_,_,_,⟨_,u⟩,_⟩ := h
      exact .fam (argumentsEvident ih u)
    case intro =>
      obtain ⟨_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        exact .intro (argumentsEvident ih u)
      · contradiction
    case elim k p m bs x =>
      obtain ⟨f,_,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,m,_,_,_,_,_,x,_,_,h⟩ := h
        split at h
        · split at h
          · rw [bindOK] at h
            obtain ⟨_,plans,_⟩ := h
            refine .elim (ih m) ?_ (ih x)
            have all := branchesEvident ih plans
            intro b mem
            obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
            have lr : i < f.rows.length := coverage.2 ▸ lt
            have lp : i < p.length := coverage.1 ▸ lr
            have at_ : ((f.rows[i],i),p[i],b) ∈ f.rows.zipIdx.zip (p.zip bs) :=
              List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zip_eq_some,lt,lr,lp,eq]⟩
            exact all _ at_
          · contradiction
        · contradiction
      · contradiction

/-! A morphism carries evidence -/

theorem shapeMoves {φ : String → String} {θ : SigMap} {d e : List String} (fam : θ.fam = φ)
    (keep : ∀ k, d.contains k = true → e.contains (φ k) = true) :
    ∀ {u}, shareShape d u = true → shareShape e (θ.act u) = true := by
  subst fam
  intro u
  induction u using shareShape.induct with
  | case1 | case2 => intro _; simp [SigMap.act,shareShape]
  | case3 => intro h; simpa [SigMap.act,shareShape] using keep _ (by simpa [shareShape] using h)
  | case4 b c a t ia it =>
    intro h
    simp only [shareShape,SigMap.act,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right ia,h.2.imp_right it⟩
  | case5 t => intro h; simp_all [shareShape]

variable {θ : SigMap} {d e : List String}

theorem Share.move (cl : θ.Closed) (keep : ∀ k, d.contains k = true → e.contains (θ.fam k) = true) {b : Binder}
    (h : Share d b) : Share e (θ.binder b) := by
  intro on
  obtain ⟨u,p,s⟩ := h on
  exact ⟨_,SigMap.star cl p,shapeMoves rfl keep s⟩

theorem Evident.move (cl : θ.Closed) (keep : ∀ k, d.contains k = true → e.contains (θ.fam k) = true)
    (glob : ∀ k, Evident e (θ.glob k)) {t} (h : Evident d t) : Evident e (θ.act t) := by
  induction h with
  | univ => rw [SigMap.act]; exact .univ
  | var => rw [SigMap.act]; exact .var
  | global => rw [SigMap.act]; exact glob _
  | pi s _ _ a t => rw [SigMap.act]; exact .pi (s.move cl keep) a t
  | lam s _ _ a t => rw [SigMap.act]; exact .lam (s.move cl keep) a t
  | sigma s r _ _ a t => rw [SigMap.act]; exact .sigma (s.move cl keep) (r.move cl keep) a t
  | app _ _ a b => rw [SigMap.act]; exact .app a b
  | pack _ _ _ a b c => rw [SigMap.act]; exact .pack a b c
  | split _ _ _ a b c => rw [SigMap.act]; exact .split a b c
  | fam _ ih => rw [SigMap.act]; exact .fam (by simpa using ih)
  | intro _ ih => rw [SigMap.act]; exact .intro (by simpa using ih)
  | elim _ _ _ m ih x => rw [SigMap.act]; exact .elim m (by simpa using ih) x

/-! Linking keeps the evidence -/

structure Declared (data : List String) (a : Entry) : Prop where
  binding : Share data a.binding
  type : Evident data a.binding.ty
  body : ∀ t, a.source = .definition t → Evident data t

/-- Every declaration has its evidence, folded or unfolded. -/
structure Lawful (s : Weaving) : Prop where
  globals : ∀ a ∈ s.env.globals, Declared s.env.data a
  table : ∀ k, Evident s.env.data ((place id s.table).glob k)

def Pictured (r : Reading) (s : Weaving) : Prop := ∀ k, Evident s.env.data ((place r.fam s.images).glob k)

theorem globCons {φ : String → String} {ds : Delta.Table} {x : Expr} {key} (h : ∀ k, Evident data ((place φ ds).glob k))
    (new : Evident data x) : ∀ k, Evident data ((place φ ((key,x)::ds)).glob k) := by
  intro k
  rw [placeCons]
  simp only
  split
  · exact new
  · exact h k

theorem Placed.closed {d e : Env} {abs es θ} (w : Placed d e abs es θ) : θ.Closed := by
  obtain ⟨_,f⟩ := w.filled
  exact f.morphism.closed

theorem weaveOneData {r : Reading} {s s' : Weaving} {a : Entry} (ok : weaveOne r s a = .ok s') :
    s'.env.data = s.env.data := by
  have := weaveOneBase ok
  simp only [Env.mk.injEq] at this
  exact this.2.2

theorem weaveOneShares {r : Reading} {s s' : Weaving} {a : Entry} (cl : (place r.fam s.images).Closed)
    (tab : (place id s.table).Closed) (keep : ∀ k, d.contains k = true → s.env.data.contains (r.fam k) = true)
    (h : Declared d a) (l : Lawful s) (im : Pictured r s) (ok : weaveOne r s a = .ok s') :
    Lawful s' ∧ Pictured r s' := by
  have unfold_ : ∀ {t}, Evident s.env.data t → Evident s.env.data (expand s.table t) := by
    intro t h
    rw [← SigMap.actTable]
    exact h.move tab (fun _ h => h) l.table
  have ty := h.type.move cl keep im
  have bind : Share s.env.data ⟨a.binding.mode,(place r.fam s.images).act a.binding.ty⟩ := h.binding.move cl keep
  unfold weaveOne at ok
  simp only at ok
  split at ok
  · contradiction
  split at ok
  · rename_i t src
    have body := (h.body t src).move cl keep im
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · split at ok
      · split at ok
        case isFalse => contradiction
        cases ok
        exact ⟨⟨l.globals,l.table⟩,globCons im .global⟩
      · simp at ok
    · split at ok
      · contradiction
      cases ok
      refine ⟨⟨List.forall_mem_cons.mpr ⟨⟨bind,ty,fun _ eq => by cases eq; exact body⟩,l.globals⟩,?_⟩,globCons im .global⟩
      refine globCons l.table ?_
      split
      · exact .global
      · exact unfold_ body
  · split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    exact ⟨⟨l.globals,l.table⟩,globCons im (unfold_ .global)⟩

theorem weaveAllShares {d : Env} {r : Reading} : ∀ {rest : List Entry} {s s' : Weaving} {es : List Entry}, Good r.free s →
    Trusted r.free d (rest.reverse++es) → Placed d s.env r.hidden es (place r.fam s.images) →
    (∀ k, d.data.contains k = true → s.env.data.contains (r.fam k) = true) →
    (∀ a ∈ rest, Declared d.data a) → Lawful s → Pictured r s →
    weaveAll r rest s = .ok s' → Lawful s' ∧ Pictured r s'
  | [],s,s',es,_,_,_,_,_,l,im,ok => by cases ok; exact ⟨l,im⟩
  | a::rest,s,s',es,g,h,w,keep,all,l,im,ok => by
    rw [weaveAll] at ok
    split at ok
    · rename_i t one
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at h
      obtain ⟨g',w'⟩ := weaveOneSound g (h.suffix _) w one
      obtain ⟨l,im⟩ := weaveOneShares w.closed g.table.closed keep (all a (List.mem_cons_self ..)) l im one
      exact weaveAllShares g' h w' (weaveOneData one ▸ keep) (fun b m => all b (List.mem_cons_of_mem _ m)) l im ok
    · contradiction

/-- After linking, every binder that may be copied still has a type that may be
shared: in the declarations, and in the unfolded terms that run. -/
theorem weaveShares {d : Env} {r : Reading} {s s' : Weaving} (g : Good r.free s)
    (base : ({d with globals := []} : Env).audit true = .ok ()) (h : Trusted r.free d d.globals)
    (all : ∀ a ∈ d.globals, Declared d.data a) (l : Lawful s) (ok : weave r d s = .ok s') : Lawful s' := by
  unfold weave at ok
  split at ok
  · rename_i fam
    have h : Trusted r.free d (d.globals.reverse.reverse++[]) := by simpa using h
    have keep := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp fam).1
    exact (weaveAllShares (es := []) (s := {s with images := []}) ⟨g.closed,g.base,g.trusted,g.table⟩ h
      (.nil (familiesSound base fam)) (fun k m => keep k (by simpa using m)) (by simpa using all)
      ⟨l.globals,l.table⟩ (fun _ => .global) ok).1
  · contradiction

/-! The check of one part, and what linking adds by itself -/

theorem extendDeclared {d out : Env} {a : Entry} (ok : d.extend a = .ok out) : Declared d.data a := by
  cases src : a.source with
  | definition body =>
    unfold Env.extend at ok
    simp only [src] at ok
    split at ok
    · contradiction
    simp only [bindOK,discardOK] at ok
    obtain ⟨_,ty,_,_,_,v,_,run,_⟩ := ok
    exact ⟨validated v,inferEvident d _ ty,fun t eq => by rw [src] at eq; cases eq; exact inferEvident d _ run⟩
  | _ =>
    unfold Env.extend at ok
    simp only [src] at ok
    split at ok
    · contradiction
    simp only [bindOK,discardOK] at ok
    obtain ⟨_,ty,_,_,_,v,_⟩ := ok
    exact ⟨validated v,inferEvident d _ ty,fun t eq => by rw [src] at eq; cases eq⟩

theorem surveyOneShares {free : String → Bool} {d out : Env} {a : Entry} (ok : surveyOne free d a = .ok out) :
    Declared d.data a := by
  unfold surveyOne at ok
  split at ok
  · split at ok
    · contradiction
    rename_i ext
    have h := extendDeclared ext
    split at ok
    · rename_i body src
      split at ok
      · contradiction
      rename_i run
      exact ⟨h.binding,h.type,fun t eq => by rw [src] at eq; cases eq; exact inferEvident d _ run⟩
    · rename_i no
      exact ⟨h.binding,h.type,fun t eq => (no t eq).elim⟩
  · apply extendDeclared (out := out)
    revert ok
    repeat' split
    all_goals simp

theorem surveyAllShares {free : String → Bool} : ∀ {rest : List Entry} {d out : Env}, Trusted free d d.globals →
    surveyAll free rest d = .ok out → ∀ a ∈ rest, Declared d.data a
  | [],_,_,_,_ => by simp
  | a::rest,d,out,h,ok => by
    rw [surveyAll] at ok
    split at ok
    · rename_i one
      obtain ⟨rfl,h⟩ := surveyOneSound h one
      exact List.forall_mem_cons.mpr ⟨surveyOneShares one,
        surveyAllShares (d := {d with globals := a::d.globals}) (h.anywhere (d := d) (d' := {d with globals := a::d.globals}) (es := a::d.globals) rfl) ok⟩
    · contradiction

theorem surveyShares {free : String → Bool} {d : Env} (ok : survey free d = .ok ()) :
    ∀ a ∈ d.globals, Declared d.data a := by
  unfold survey at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i all
  simpa using surveyAllShares (d := {d with globals := []}) .nil all

theorem widenShares {d : Env} {s s' : Weaving} (l : Lawful s) (ok : widen d s = .ok s') : Lawful s' := by
  unfold UK3.widen at ok
  split at ok
  case isFalse => contradiction
  rename_i kept
  split at ok
  · contradiction
  cases ok
  have keep : ∀ k, s.env.data.contains k = true → d.data.contains (SigMap.fam {} k) = true :=
    fun k m => List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp kept).1 k (by simpa using m)
  have cl := (Morphism.unit d).closed
  have move : ∀ {t}, Evident s.env.data t → Evident d.data t := by
    intro t h
    simpa [SigMap.actId] using h.move cl keep (fun _ => .global)
  exact ⟨fun a mem => by
    have h := l.globals a mem
    exact ⟨by simpa [SigMap.binder,SigMap.actId] using h.binding.move cl keep,move h.type,fun t eq => move (h.body t eq)⟩,
    fun k => move (l.table k)⟩

theorem adoptShares {r : Reading} {s s' : Weaving} {a : Entry} (g : Good r.free s) (l : Lawful s)
    (ok : adopt r s a = .ok s') : Lawful s' := by
  unfold adopt at ok
  split at ok
  · contradiction
  rename_i one
  exact (weaveOneShares (r := {r with fam := id, hidden := fun _ => false}) (s := {s with images := []})
    (ownPlaced g.base g.trusted fun _ m => m).closed g.table.closed (fun _ h => h) (surveyOneShares one)
    ⟨l.globals,l.table⟩ (fun _ => .global) ok).1

theorem adoptAllShares {r : Reading} : ∀ {as : List Entry} {s s' : Weaving}, Good r.free s → Lawful s →
    adoptAll r as s = .ok s' → Lawful s'
  | [],_,_,_,l,ok => by cases ok; exact l
  | a::as,s,s',g,l,ok => by
    rw [adoptAll] at ok
    split at ok
    · rename_i one
      exact adoptAllShares (adoptSound g one) (adoptShares g l one) ok
    · contradiction

/-- The checker's own test then passes whenever it returns. -/
theorem Share.validates {b : Binder} (h : Share data b) {v} (run : compute b.ty = .ok v) :
    b.validate data = .ok () := by
  have grow : ∀ {t u}, Par t u → shareShape data t = true → shareShape data u = true := by
    intro t u p
    induction p using Par.rec (motive_2 := fun _ _ _ => True) with
    | sigma _ _ a c =>
      intro h
      simp only [shareShape,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
      exact ⟨h.1.imp_right a,h.2.imp_right c⟩
    | pi _ _ _ _ => rename_i k _ _ _ _ _; cases k <;> first | exact fun _ => rfl | exact fun h => nomatch h
    | fam | univ => simp [shareShape]
    | nil | cons => trivial
    | _ => intro h; simp [shareShape] at h
  have stays : ∀ {t u}, Star t u → shareShape data t = true → shareShape data u = true := by
    intro t u p
    induction p with
    | refl => exact _root_.id
    | cons p _ ih => exact fun h => ih (grow p h)
  unfold Binder.validate
  split
  · rename_i on
    obtain ⟨u,p,s⟩ := h on
    obtain ⟨w,l,r⟩ := confluence p (Compute.star run)
    have fixed : ∀ {t u}, Star t u → Compute.settled t = true → t = u := by
      intro t u p n
      induction p with
      | refl => rfl
      | cons q _ ih => cases Compute.stable q n; exact ih n
    cases fixed r (Compute.correct run).2
    simp only [run,Bind.bind,Except.bind,stays l s,ite_true]
    rfl
  · rfl

#print axioms weaveShares
#print axioms Share.validates
#print axioms surveyShares
#print axioms widenShares
#print axioms adoptAllShares
end UK3
