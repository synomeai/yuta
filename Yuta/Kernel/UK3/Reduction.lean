import Yuta.Kernel.UK3.Inversion
namespace UK3
open UK2
variable {d : Env} {g : Ctx} {key : String} {m m' : Expr}

theorem growLayout {fs bits s t} (a : grow key m s fs bits = .ok t)
    (r : Branch) (len : s.ctx.length = r.ctx.length) (eq : s.originals = r.originals) (w : Expr) :
    ∃ u, grow key w r fs bits = .ok u ∧ t.ctx.length = u.ctx.length ∧ t.originals = u.originals := by
  induction fs generalizing bits s r with
  | nil =>
    cases bits with
    | nil => rw [grow] at a; cases a; exact ⟨_,by rw [grow],len,eq⟩
    | cons => simp [grow,throw] at a
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at a
    | cons z zs =>
      cases z with
      | false =>
        rw [grow] at a ⊢
        exact ih a _ (by simp [Branch.push,len]) (by simp [Branch.push,eq])
      | true =>
        cases f with
        | stored => rw [grow] at a; contradiction
        | child =>
          rw [grow] at a ⊢
          exact ih a _ (by simp [Branch.push,Binder.descend,len]) (by simp [Branch.push,Binder.descend,eq])

theorem scopeAny {row bits s} (h : branchScope key row bits m = .ok s) (w : Expr) :
    ∃ r, branchScope key row bits w = .ok r := by
  unfold branchScope buildScope at *
  rw [bindOK] at h
  obtain ⟨_,a,b⟩ := h
  obtain ⟨r,e,l,v⟩ := growLayout a {} rfl rfl w
  refine ⟨r,bindOK.mpr ⟨_,e,?_⟩⟩
  simp only at b ⊢
  split at b
  · rename_i ok; rw [← l,← v,ite_eq_left ok]; rfl
  · contradiction

theorem scopePar {row bits s} (loc : LocalRow key row) (h : branchScope key row bits m = .ok s)
    (p : Par m m') (j) : ∃ r, branchScope key row bits m' = .ok r ∧
      Par (s.expected key j row m) (r.expected key j row m') := by
  obtain ⟨w,e⟩ := scopeAny h (.var 0)
  obtain ⟨v,a,b⟩ := loc.2.2 _ _ _ e (plug [m]) j
  obtain ⟨r,c,f⟩ := loc.2.2 _ _ _ e (plug [m']) j
  simp only [runVar] at a b c f
  change branchScope key row bits m = .ok v at a
  rw [h] at a; cases a
  refine ⟨r,c,?_⟩
  have k := (Par.same (w.expected key j row (.var 0))).inst (.cons p .nil)
  rw [← runPlug,← runPlug,b,f] at k
  exact k

inductive CasePar : Cases → Cases → Prop where
  | nil : CasePar [] []
  | cons : Par a b → CasePar xs ys → CasePar ((z,r,a)::xs) ((z,r,b)::ys)

theorem zipPar {xs ys} (h : Pars xs ys) (rs : List (Row × Nat)) (p : Routes) :
    CasePar (rs.zip (p.zip xs)) (rs.zip (p.zip ys)) := by
  induction xs generalizing ys rs p with
  | nil => cases h; simp; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons a b =>
      cases rs <;> cases p <;> try exact .nil
      exact .cons a (ih b _ _)

theorem Judges.cast {t a b} (j : Judges d g t a) (h : Join a b) : Judges d g t b :=
  .conv j (.joined h)

theorem betaType (sig : Signature d) {k b A t x U l c C B}
    (f : Judges d g (.lam k b A t) U) (v : View U (.pi l c C B))
    (args : Inst d g [] [⟨c,C⟩] [x]) : Judges d g (UK2.subst [x] t) (UK2.subst [x] B) := by
  obtain ⟨_,body,p⟩ := f.shape
  obtain ⟨rfl,rfl,e,r⟩ := (p.trans v.meaning).pi
  cases args with
  | cons a _ =>
    rw [runEmpty,id_eq] at a
    exact (applyOne sig body (a.cast e.symm)).cast (r.plugBoth _)

theorem pairType (sig : Signature d) {S x y U b c A B t}
    (f : Judges d g (.pack S x y) U) (v : View U (.sigma b c A B))
    (body : Judges d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair U m)) :
    Judges d g (UK2.subst [y,x] t) (UK2.subst [.pack S x y] m) := by
  obtain ⟨_,_,_,_,z,args,p⟩ := f.shape
  obtain ⟨rfl,rfl,e,r⟩ := (z.symm.trans (p.trans v.meaning)).sigma
  cases args with
  | cons a l =>
    cases l with
    | cons h _ =>
      rw [runEmpty,id_eq] at a
      have j := applyTwo sig body (a.cast e) (h.cast (r.plugBoth _))
      rw [unpack_expose] at j
      obtain ⟨_,l,r⟩ := p
      have aux : ∀ {s w}, Par s w → Par (UK2.subst [.pack s x y] m) (UK2.subst [.pack w x y] m) :=
        fun h => (Par.same _).inst (.cons (.pack h (.same _) (.same _)) .nil)
      exact j.cast ⟨_,r.map (fun s => UK2.subst [.pack s x y] m) aux,
        l.map (fun s => UK2.subst [.pack s x y] m) aux⟩

theorem armType (sc : RowScopes d) {p bs f j xs ty ix arm bits}
    (el : Elimination d g key p m bs f) (subj : Judges d g (.intro key j xs) ty)
    (v : View ty (.fam key ix)) (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    Judges d g (apps arm (inputs key p m bs xs bits)) (apps m (ix ++ [.intro key j xs])) := by
  obtain ⟨_,row,found,tag,args,h⟩ := subj.shape
  rw [el.found] at found; cases found
  have z : f.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨_,scope,fn⟩ := selected el.methods (List.mem_of_getElem? (zipAt z (zipAt r a)))
  obtain ⟨fields,closed⟩ := sc _ _ el.found row (List.mem_of_getElem? tag)
  apply (applyArm el scope fields closed args fn).cast
  unfold apps; rw [List.foldl_append,List.foldl_append]
  exact ((h.trans v.meaning).fam m).app (.refl _)

theorem Pars.results {xs ys} (p : Pars xs ys) (ls : List Expr) :
    Pars (ls.map (UK2.subst xs.reverse)) (ls.map (UK2.subst ys.reverse)) := by
  induction ls with
  | nil => exact .nil
  | cons a _ rec => exact .cons ((Par.same a).inst p.reverse) rec

theorem parallelType (ok : d.scoped = true) {t a} (j : Judges d g t a) {u} (p : Par t u) :
    Judges d g u a := by
  have sig := signature ok
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => ∀ {ys past}, Pars xs ys → Pars seen past → Inst d g past bs ys)
    (motive_3 := fun g key m cs _ => ∀ {m' ds}, Par m m' → CasePar cs ds →
      (∀ z ∈ cs, LocalRow key z.1.1) → Methods d g key m' ds) generalizing u with
  | var e => cases p; exact .var e
  | global e k => cases p; exact .global e k
  | univ => cases p; exact .univ
  | conv _ eq ih => exact .conv (ih p) eq
  | pi _ _ l r =>
    cases p with
    | pi a b => exact .pi (l a) (changeDomain sig a.join (r b))
  | sigma _ _ l r =>
    cases p with
    | sigma a b => exact .sigma (l a) (changeDomain sig a.join (r b))
  | lam _ _ l r =>
    cases p with
    | lam a b =>
      apply Judges.cast (.lam (l a) (changeDomain sig a.join (r b)))
      exact (Par.pi a (.same _)).join.symm
  | app _ v _ l r =>
    cases p with
    | app f x =>
      apply Judges.cast (.app (l f) v (r (.cons x .nil) .nil))
      exact ((Par.same _).inst (.cons x .nil)).join.symm
    | beta t x =>
      apply Judges.cast (betaType sig (l (.lam (.same _) t)) v (r (.cons x .nil) .nil))
      exact ((Par.same _).inst (.cons x .nil)).join.symm
  | pack _ v _ l r =>
    cases p with
    | pack s x y =>
      exact (Judges.pack (l s) (.joined (s.join.symm.trans v.meaning))
        (r (.cons x (.cons y .nil)) .nil)).cast s.join.symm
  | split _ v _ _ l r w =>
    cases p with
    | split x y z =>
      apply Judges.cast (.split (l x) v (r y) ((w z).cast (y.exposed _).join))
      exact (y.inst (.cons x .nil)).join.symm
    | pair t x y =>
      apply Judges.cast (pairType sig (l (.pack (.same _) x y)) v (w t))
      exact ((Par.same _).inst (.cons (.pack (.same _) x y) .nil)).join.symm
  | fam f _ ih =>
    cases p with
    | fam xs => exact .fam f (ih xs .nil)
  | intro f tag _ ih =>
    cases p with
    | intro xs =>
      apply Judges.cast (.intro f tag (ih xs .nil))
      exact (Par.fam (xs.results _)).join.symm
  | elim f routes arms _ _ v _ l r w =>
    cases p with
    | elim a b x =>
      have methods := w a (zipPar b _ _) (localZip (sig.rows _ _ f) _ _)
      apply Judges.cast (.elim f routes (b.size.symm.trans arms) (l a) (r x) v methods)
      unfold apps; rw [List.foldl_append,List.foldl_append]
      exact (Par.app (a.spine (.same _)) x).join.symm
    | iota a b xs arm path _ =>
      have methods := w a (zipPar b _ _) (localZip (sig.rows _ _ f) _ _)
      apply Judges.cast (armType (rowScopes ok) ⟨f,routes,b.size.symm.trans arms,⟨_,l a⟩,methods⟩
        (r (.intro xs)) v arm path)
      unfold apps; rw [List.foldl_append,List.foldl_append]
      exact (Par.app (a.spine (.same _)) (.intro xs)).join.symm
  | nil => rename_i _ _ h _; cases h; exact .nil
  | cons _ _ l r =>
    rename_i _ _ h k
    cases h with
    | cons a b => exact .cons ((l a).cast ((Par.same _).inst k).join) (r b (.cons a k))
  | empty => rename_i _ _ _ h _; cases h; exact .empty
  | branch scope _ _ l r =>
    rename_i _ _ p h loc
    cases h with
    | cons a b =>
      obtain ⟨_,e,u⟩ := scopePar (loc _ (List.mem_cons_self ..)) scope p _
      exact .branch e ((l a).cast u.join) (r p b (fun x hx => loc x (List.mem_cons_of_mem _ hx)))

theorem multiType (ok : d.scoped = true) {t a u} (j : Judges d g t a) (p : Star t u) :
    Judges d g u a := by
  induction p with
  | refl => exact j
  | cons l _ ih => exact ih (parallelType ok j l)

theorem checkedMulti {q : Request} {t u} (h : q.check d t = .ok ()) (p : Star t u) :
    Judges d q.ctx u q.expected := multiType (checkedEnv h) (checkedType h) p

#print axioms checkedMulti
end UK3
