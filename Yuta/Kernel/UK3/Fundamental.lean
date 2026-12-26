import Yuta.Kernel.UK3.Elimination

-- Every typing rule respects the interpretation, for the whole syntax except
-- global names, which are expanded beforehand.
namespace UK3
open UK2 Expr

-- Each variable is replaced by a member of the interpretation of its type.
def Valid (M : Model) (s : Sub) (g : Ctx) := ∀ (i : Nat) (b : Binder), g[i]? = some b →
  ∃ P, Means M (run s (lift (i+1) b.ty)) P ∧ P (s i)

def snoc (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

theorem snocLift (s : Sub) (x t : Expr) : run (snoc s x) (lift 1 t) = run s t := by
  rw [← runShift,runRun]; congr 1; funext i; simp [snoc]

theorem snocUp (s : Sub) (x t : Expr) :
    UK2.subst [x] (run (up s) t) = run (snoc s x) t := by
  rw [← runPlug,runRun]; congr 1; funext i
  cases i with
  | zero => simp [up,plug,snoc]
  | succ i =>
    simp only [Function.comp_apply,up,snoc]
    rw [runPlug]
    have h := cancel [x] 0 (s i)
    rw [lift_zero] at h
    exact h

theorem snocTwo (s : Sub) (x y t : Expr) :
    UK2.subst [y,x] (run (up (up s)) t) = run (snoc (snoc s x) y) t := by
  rw [← runPlug,runRun]; congr 1; funext i
  match i with
  | 0 => simp [up,plug,snoc]
  | 1 => simp [up,plug,snoc,lift,mapVars]
  | i+2 =>
    simp only [Function.comp_apply,up,snoc]
    rw [runPlug,lift_add]
    have h := cancel [y,x] 0 (s i)
    rw [lift_zero] at h
    exact h

theorem Valid.snoc {M s g a b x P} (v : Valid M s g) (h : Means M (run s a) P) (m : P x) :
    Valid M (UK3.snoc s x) (⟨b,a⟩::g) := by
  intro i c e
  cases i with
  | zero => cases e; exact ⟨P,by rw [Nat.zero_add,snocLift]; exact h,m⟩
  | succ i =>
    obtain ⟨Q,q,n⟩ := v i c e
    refine ⟨Q,?_,n⟩
    rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (lift_add _ _ _).symm,snocLift]
    exact q

theorem SN.binder {a : Expr} (f : Expr → Expr → Expr) {e : Expr} (sa : SN a) (se : SN e)
    (inv : ∀ {a e u}, Red (f a e) u → (∃ a', u = f a' e ∧ Red a a') ∨ (∃ e', u = f a e' ∧ Red e e')) :
    SN (f a e) := by
  induction sa generalizing e with
  | intro a ha ia =>
    induction se with
    | intro e he ie =>
      refine .intro _ fun u r => ?_
      rcases inv r with ⟨_,rfl,k⟩ | ⟨_,rfl,k⟩
      · exact ia _ k (.intro _ he)
      · exact ie _ k

theorem SN.triple {s x y : Expr} (hs : SN s) (hx : SN x) (hy : SN y) : SN (.pack s x y) := by
  induction hs generalizing x y with
  | intro s hs is =>
    induction hx generalizing y with
    | intro x hx ix =>
      induction hy with
      | intro y hy iy =>
        refine .intro _ fun u r => ?_
        cases r with
        | packS r => exact is _ r (.intro _ hx) (.intro _ hy)
        | packL r => exact ix _ r (.intro _ hy)
        | packR r => exact iy _ r

theorem SN.constructor {xs : List Expr} (h : ∀ x ∈ xs, SN x) (key : String) (j : Nat) :
    SN (.intro key j xs) := by
  have q := SN.family h ""
  clear h
  generalize e : Expr.fam "" xs = w at q
  induction q generalizing xs with
  | intro w _ ih =>
    subst e
    refine .intro _ fun u r => ?_
    cases r with
    | intro r => exact ih _ (.fam (key := "") r) rfl

theorem Reds.packParts {s x y s' x' y'} (h : Reds (.pack s x y) (.pack s' x' y')) :
    Reds s s' ∧ Reds x x' ∧ Reds y y' := by
  generalize e : Expr.pack s x y = t at h
  generalize e' : Expr.pack s' x' y' = u at h
  induction h generalizing s x y with
  | refl => subst e; cases e'; exact ⟨.refl,.refl,.refl⟩
  | cons r _ ih =>
    subst e
    cases r with
    | packS r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨.cons r a,b,c⟩
    | packL r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨a,.cons r b,c⟩
    | packR r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨a,b,.cons r c⟩

theorem Candidate.split {Q : Pred} (c : Candidate Q) {x m e} (sx : SN x) (sm : SN m) (se : SN e)
    (h : ∀ s u v, Reds x (.pack s u v) → Q (UK2.subst [v,u] e)) : Q (.split x m e) := by
  induction sx generalizing m e with
  | intro x hx ix =>
    induction sm generalizing e with
    | intro m hm im =>
      induction se with
      | intro e he ie =>
        refine c.expand rfl fun u r => ?_
        cases r with
        | pair => exact h _ _ _ .refl
        | splitX r => exact ix _ r (.intro _ hm) (.intro _ he) fun s u v w => h s u v (.cons r w)
        | splitM r => exact im _ r (.intro _ he) h
        | splitT r => exact ie _ r fun s u v w => c.many (h s u v w) (r.par.inst (.same _)).reds

section
variable {M : Model} (good : M.Good)
include good

omit good in
theorem reflectPlug {xs : List Expr} {t : Expr} (h : SN (UK2.subst xs t)) : SN t :=
  h.reflect _ fun r => by rw [← runPlug]; exact r.run _

omit good in
theorem Args.strong {I : Expr → Pred → Prop} (c : ∀ A P, I A P → Candidate P) {seen bs xs}
    (h : Args I seen bs xs) : ∀ x ∈ xs, SN x := by
  induction h with
  | nil => simp
  | cons a b _ ih => exact List.forall_mem_cons.mpr ⟨(c _ _ a).strong b,ih⟩

-- Binding a variable in a type of level l.
theorem Level.open {l a P} (h : Level M l a) (p : Means M a P) :
    SN a ∧ Candidate P ∧ ∀ m, l ≤ m → Interp M (Level M) (· < m) M.known a P := by
  obtain ⟨s,Q,q,z⟩ := h.means
  cases p.unique good q
  exact ⟨s,q.candidate good,z⟩

theorem fundamental {d g t a} (sig : Signature d) (noGlobals : d.globals = [])
    (ad : Adequate d M) (scopes : RowScopes d) (j : Judges d g t a) :
    ∀ s, Valid M s g → ∃ P, Means M (run s a) P ∧ P (run s t) := by
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => ∀ s, Valid M s g →
      Args (Means M) (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)))
    (motive_3 := fun g key m cs _ => (∀ z ∈ cs, LocalRow key z.1.1) → ∀ s, Valid M s g →
      ∀ z ∈ cs, ∃ sc P, branchScope key z.1.1 z.2.1 (run s m) = .ok sc ∧
        Means M (sc.expected key z.1.2 z.1.1 (run s m)) P ∧ P (run s z.2.2)) with
  | var e => intro s v; rw [runVar]; exact v _ _ e
  | global e => simp [noGlobals] at e
  | univ =>
    rename_i l
    intro s _
    simp only [runUniv]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨.intro _ fun _ r => (nomatch r),_,.univ (Nat.lt_succ_self l)⟩⟩
  | pi _ _ l r =>
    rename_i i _ u j _ _ _
    intro s v
    simp only [runUniv,runPi]
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hP,up'⟩ := m.means
    have body : ∀ x, P x → Level M j (UK2.subst [x] (run (up s) u)) := by
      intro x hx
      obtain ⟨_,q,m⟩ := r (snoc s x) (v.snoc hP hx)
      rw [runUniv] at q
      cases q.ofUniv.1
      rw [snocUp]; exact m
    refine ⟨_,.univ trivial,levelIff.mpr ⟨SN.binder (.pi _ _) sa
      (reflectPlug (levelIff.mp (body _ ((hP.candidate good).var 0))).1) ?_,?_⟩⟩
    · intro _ _ _ r; cases r with
      | piL r => exact .inl ⟨_,rfl,r⟩
      | piR r => exact .inr ⟨_,rfl,r⟩
    · refine ⟨_,.pi (fun x Q => P x ∧ Interp M (Level M) (· < max i j) M.known (UK2.subst [x] (run (up s) u)) Q)
        (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
      intro x hx
      obtain ⟨_,Q,_,z⟩ := (body x hx).means
      exact ⟨Q,hx,z _ (Nat.le_max_right _ _)⟩
  | sigma _ _ l r =>
    rename_i i _ u j _ _ _
    intro s v
    simp only [runUniv,runSigma]
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hP,up'⟩ := m.means
    have body : ∀ x, P x → Level M j (UK2.subst [x] (run (up s) u)) := by
      intro x hx
      obtain ⟨_,q,m⟩ := r (snoc s x) (v.snoc hP hx)
      rw [runUniv] at q
      cases q.ofUniv.1
      rw [snocUp]; exact m
    refine ⟨_,.univ trivial,levelIff.mpr ⟨SN.binder (.sigma _ _) sa
      (reflectPlug (levelIff.mp (body _ ((hP.candidate good).var 0))).1) ?_,?_⟩⟩
    · intro _ _ _ r; cases r with
      | sigmaL r => exact .inl ⟨_,rfl,r⟩
      | sigmaR r => exact .inr ⟨_,rfl,r⟩
    · refine ⟨_,.sigma (fun x Q => P x ∧ Interp M (Level M) (· < max i j) M.known (UK2.subst [x] (run (up s) u)) Q)
        (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
      intro x hx
      obtain ⟨_,Q,_,z⟩ := (body x hx).means
      exact ⟨Q,hx,z _ (Nat.le_max_right _ _)⟩
  | lam _ _ l r =>
    rename_i e u _ _ _
    intro s v
    simp only [runPi,runLam]
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hP,_⟩ := m.means
    have body : ∀ x, P x → ∃ Q, Means M (UK2.subst [x] (run (up s) u)) Q ∧
        Q (UK2.subst [x] (run (up s) e)) := by
      intro x hx
      obtain ⟨Q,q,m⟩ := r (snoc s x) (v.snoc hP hx)
      rw [snocUp,snocUp]; exact ⟨Q,q,m⟩
    refine ⟨_,.pi (fun x Q => P x ∧ Means M (UK2.subst [x] (run (up s) u)) Q) hP
      (fun x hx => (body x hx).imp fun _ h => ⟨hx,h.1⟩) fun _ _ h => h.2,?_⟩
    rintro x hx Q ⟨_,q⟩
    obtain ⟨Q',q',n⟩ := body x hx
    cases q.unique good q'
    obtain ⟨_,q₀,n₀⟩ := body _ ((hP.candidate good).var 0)
    exact (q.candidate good).beta sa (reflectPlug ((q₀.candidate good).strong n₀))
      ((hP.candidate good).strong hx) n
  | app _ w _ l r =>
    intro s v
    obtain ⟨P,p,m⟩ := l s v
    have p' := p.join good (w.meaning.runBoth s)
    rw [runPi] at p'
    obtain ⟨P',R,a,t,q,rfl⟩ := p'.ofPi
    cases r s v with
    | cons x n _ =>
      simp only [List.map_nil,runEmpty,id_eq,onBinder,raises,List.length_nil] at x
      cases a.unique good x
      obtain ⟨Q,hQ⟩ := t _ n
      refine ⟨Q,?_,by rw [runApp]; exact m _ n _ hQ⟩
      rw [runSub]
      exact q _ _ hQ
  | pack _ w _ l r =>
    rename_i body _ _ _ _
    intro s v
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨ss,P,hP,_⟩ := m.means
    refine ⟨P,hP,?_⟩
    have j := w.meaning.runBoth s
    have p' := hP.join good j
    rw [runSigma] at p' j
    obtain ⟨P',R,a,t,q,rfl⟩ := p'.ofSigma
    cases r s v with
    | cons x n rest =>
      cases rest with
      | cons y k _ =>
        simp only [List.map_nil,runEmpty,id_eq,onBinder,raises,List.length_nil] at x y
        cases a.unique good x
        rw [runPack]
        refine ⟨ss.triple ((x.candidate good).strong n) ((y.candidate good).strong k),?_⟩
        intro s' x' y' red
        obtain ⟨rs,rx,ry⟩ := red.packParts
        refine ⟨rs.star.join.symm.trans j,(x.candidate good).many n rx,fun Q hQ => ?_⟩
        have e : Join (UK2.subst [_] (run (up s) body)) (UK2.subst [x'] (run (up s) body)) :=
          rx.star.join.map (fun z => UK2.subst [z] (run (up s) body)) (fun h => (Par.same _).inst (.cons h .nil))
        cases y.agree good (q _ _ hQ) e
        exact (y.candidate good).many k ry
  | split _ w _ _ l r z =>
    rename_i x ty b c a u m lv e _ _ _
    intro s v
    obtain ⟨P,p,hx⟩ := l s v
    have motive : ∀ y, P y → Level M lv (UK2.subst [y] (run (up s) m)) := by
      intro y hy
      obtain ⟨_,q,n⟩ := r (snoc s y) (v.snoc p hy)
      rw [runUniv] at q
      cases q.ofUniv.1
      rw [snocUp]; exact n
    obtain ⟨_,Q,hQ,_⟩ := (motive _ hx).means
    refine ⟨Q,by rw [runSub]; exact hQ,?_⟩
    have p' := p.join good (w.meaning.runBoth s)
    rw [runSigma] at p'
    obtain ⟨P',R,ha,t,q,rfl⟩ := p'.ofSigma
    replace ha : Means M _ P' := ha
    replace q : ∀ y Q, R y Q → Means M _ Q := q
    have body : ∀ y z' Q, P' y → R y Q → Q z' → ∃ B,
        Means M (UK2.subst [.pack (run s ty) y z'] (run (up s) m)) B ∧
          B (UK2.subst [z',y] (run (up (up s)) e)) := by
      intro y z' Q hy hQ hz
      have second := q _ _ hQ
      rw [snocUp] at second
      obtain ⟨B,hB,n⟩ := z (snoc (snoc s y) z') ((v.snoc ha hy).snoc second hz)
      rw [← snocTwo] at hB n
      rw [runExpose,unpack_expose] at hB
      exact ⟨B,hB,n⟩
    have cx := p.candidate good
    have v0 := (ha.candidate good).var 0
    obtain ⟨Q0,hQ0⟩ := t _ v0
    obtain ⟨B0,hB0,n0⟩ := body _ _ _ v0 hQ0 (((q _ _ hQ0).candidate good).var 0)
    rw [runSplit]
    refine (hQ.candidate good).split (cx.strong hx) (reflectPlug (motive _ (cx.var 0)).means.1)
      (reflectPlug ((hB0.candidate good).strong n0)) ?_
    intro s' y z' red
    obtain ⟨js,hy,hz⟩ := hx.2 _ _ _ red
    obtain ⟨Q1,hQ1⟩ := t _ hy
    obtain ⟨B,hB,n⟩ := body y z' Q1 hy hQ1 (hz _ hQ1)
    have jt : Join (run s ty) s' := by
      have := w.meaning.runBoth s
      rw [runSigma] at this
      exact this.trans js.symm
    have e1 : Join (.pack (run s ty) y z') (run s x) :=
      (jt.map (fun w => .pack w y z') (fun h => .pack h (.same _) (.same _))).trans red.star.join.symm
    have e2 := e1.map (fun w => UK2.subst [w] (run (up s) m)) (fun h => (Par.same _).inst (.cons h .nil))
    cases hB.agree good hQ e2
    exact n
  | fam found _ ih =>
    rename_i key f _ xs _
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    have h := ih s v
    simp only [List.map_nil,List.length_nil,raises,sig.indices _ _ found] at h
    have i := F.args good h F.tel
    rw [← F.index] at i
    simp only [runUniv,runFam]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨.family (h.strong fun _ _ h => h.candidate good) _,_,.fam F.known i⟩⟩
  | intro found tag args ih =>
    rename_i key f j row g xs
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    have mem := List.mem_of_getElem? tag
    have loc := sig.rows _ _ found _ mem
    have h := ih s v
    simp only [List.map_nil,List.length_nil,raises,loc.1] at h
    obtain ⟨fields,i⟩ := F.fields good h (F.rows _ mem)
    rw [List.append_nil] at i
    have len : xs.reverse.length = row.fields.length := by simpa using instLength args
    have eq : (row.result.map (UK2.subst xs.reverse)).map (run s) =
        row.result.map (UK2.subst (xs.map (run s)).reverse) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,len,loc.2.1 _ _ ha,List.map_reverse]
    rw [runFam,runIntro,eq]
    refine ⟨_,.fam trivial i,?_⟩
    rw [F.data] at fields ⊢
    exact Data.intro (smallTame F.good) tag fields (.constructor (h.strong fun _ _ h => h.candidate good) _ _)
  | elim found routes arms _ _ w _ l r z =>
    rename_i key f g m lv x ty ix p bs _ _ _
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    obtain ⟨T,tm,hm⟩ := l s v
    rw [sig.motive _ _ found] at tm
    obtain ⟨P,px,hx⟩ := r s v
    have px' := px.join good (w.meaning.runBoth s)
    rw [runFam] at px'
    obtain ⟨rfl,_,ys,st,iy⟩ := px'.ofFam good
    have cs := z (localZip (sig.rows _ _ found) _ _) s v
    have pick : ∀ j row b bits, f.rows[j]? = some row → bs[j]? = some b → p[j]? = some bits →
        ((row,j),bits,b) ∈ f.rows.zipIdx.zip (p.zip bs) := fun j row b bits h k n =>
      List.mem_of_getElem? (zipAt (i := j) (by simp [h]) (zipAt n k))
    have A : Arms M key f p (run s m) (bs.map (run s)) := by
      refine ⟨?_,?_⟩
      · intro b hb
        obtain ⟨b,inside,rfl⟩ := List.mem_map.mp hb
        obtain ⟨j,lt,e⟩ := List.getElem_of_mem inside
        have hj : j < f.rows.length := by omega
        obtain ⟨_,_,_,q,n⟩ := cs _ (pick j _ b _ (List.getElem?_eq_getElem hj)
          (by rw [List.getElem?_eq_getElem lt,e]) (List.getElem?_eq_getElem (by omega : j < p.length)))
        exact (q.candidate good).strong n
      · intro j row b bits h k n
        rw [List.getElem?_map] at k
        obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp k
        exact cs _ (pick j row b bits h found n)
    have e : M.data key (ix.map (run s)) = M.data key ys := good.stable st.join
    obtain ⟨Q,q⟩ := motiveAt good F tm hm iy (e ▸ hx)
    have q' : Means M (apps (run s m) (ix.map (run s) ++ [run s x])) Q := by
      refine q.join good ?_
      unfold apps; rw [List.foldl_append,List.foldl_append]
      exact (Join.fam st.join.symm _).app (.refl _)
    rw [runApps,List.map_append,runElim]
    exact ⟨Q,q',eliminate good F (scopes _ _ found) tm hm A hx _ q'⟩
  | conv _ c ih =>
    intro s v
    obtain ⟨P,p,m⟩ := ih s v
    exact ⟨P,p.join good (c.meaning.runBoth s),m⟩
  | nil => exact .nil
  | cons _ _ i k =>
    rename_i s v
    obtain ⟨P,p,m⟩ := i s v
    rw [runSub] at p
    exact .cons p m (k s v)
  | empty => rename_i h; cases h
  | branch scope _ _ i k =>
    rename_i loc s v z h
    cases h with
    | head =>
      obtain ⟨sc,ok,eq⟩ := (loc _ (List.mem_cons_self ..)).2.2 _ _ _ scope s _
      obtain ⟨P,p,m⟩ := i s v
      rw [eq] at p
      exact ⟨sc,P,ok,p,m⟩
    | tail _ h => exact k (fun x hx => loc x (List.mem_cons_of_mem _ hx)) s v z h

theorem fundamentalArgs {d g seen bs xs} (sig : Signature d) (noGlobals : d.globals = [])
    (ad : Adequate d M) (scopes : RowScopes d) (j : Inst d g seen bs xs) (s : Sub) (v : Valid M s g) :
    Args (Means M) (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a k =>
      obtain ⟨P,p,m⟩ := fundamental good sig noGlobals ad scopes a s v
      rw [runSub] at p
      exact .cons p m (ih k)
end
end UK3
