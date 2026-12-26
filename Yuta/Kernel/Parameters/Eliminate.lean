import Yuta.Kernel.Parameters.Rules

/-! `elim` maps members of a family into the meaning of its motive, at the
parameters that the subject's type names. -/
namespace Param
open UK2 UK3 Expr

/-! ## Binders that nobody uses -/

/-- Functions that land in `P` after `n` arbitrary terminating arguments. -/
def Skip : Nat → Pred → Pred
  | 0,P => P
  | n+1,P => fun f => ∀ x, SN x → Skip n P (.app f x)

theorem skipCandidate {P} (c : Candidate P) : ∀ n, Candidate (Skip n P)
  | 0 => c
  | n+1 => by
    have ih := skipCandidate c n
    refine ⟨fun m => (ih.strong (m (.var 0) (strongCandidate.var 0))).reflect (.app · (.var 0)) .appL,
      fun m r x hx => ih.closed (m x hx) (.appL r),?_⟩
    intro f i m x hx
    induction hx with
    | intro x hx ix =>
      refine ih.expand rfl fun u r => ?_
      cases r with
      | beta => simp [UK3.inert] at i
      | appL r => exact m _ r x (.intro _ hx)
      | appR r => exact ix _ r

theorem Skip.apply {P} : ∀ {n xs f}, Skip n P f → xs.length = n → (∀ x ∈ xs, SN x) → P (apps f xs)
  | 0,[],_,h,_,_ => h
  | n+1,x::xs,_,h,l,s => by
    simpa [apps] using Skip.apply (h x (s x (List.mem_cons_self ..))) (by simpa using l) fun y m => s y (List.mem_cons_of_mem _ m)

/-- `t` is `b` under `n` unused binders with terminating types. -/
inductive Wrapped : Nat → Expr → Expr → Prop where
  | bare : Wrapped 0 t t
  | under : SN a → Wrapped n t b → Wrapped (n+1) (.lam k c a (lift 1 t)) b

/-- A parameter has no recursive result: the first `n` arguments of a branch are the parameters themselves. -/
theorem inputsSkip (key : String) (p : Routes) (m b : Expr) (bs : List Expr) {ys : List Expr} {bits : List Bool} {n : Nat}
    (ly : n ≤ ys.length) (h : bits.take n = List.replicate n false) :
    apps (apps b (ys.take n)) (inputs key p m bs (ys.drop n) (bits.drop n)) = apps b (inputs key p m bs ys bits) := by
  have plain : ∀ (us : List Expr), inputs key p m bs us (List.replicate us.length false) = us := by
    intro us; induction us with
    | nil => rfl
    | cons u us ih => simpa [inputs,List.replicate_succ] using ih
  have lt : (ys.take n).length = n := by simp; omega
  have lb : (bits.take n).length = n := by rw [h]; simp
  have cut : inputs key p m bs ys bits = inputs key p m bs (ys.take n) (bits.take n) ++
      inputs key p m bs (ys.drop n) (bits.drop n) := by
    conv => lhs; rw [← List.take_append_drop n ys,← List.take_append_drop n bits]
    unfold inputs
    rw [List.zip_append (by rw [lt,lb]),List.flatMap_append]
  have := plain (ys.take n)
  rw [lt] at this
  rw [cut,h,this]; unfold apps; rw [List.foldl_append]

theorem SN.lifted {t : Expr} (h : SN t) : SN (lift 1 t) :=
  reflectPlug (xs := [.univ 0]) (by rw [dropOne]; exact h)

theorem Wrapped.strong {n t b} (w : Wrapped n t b) (h : SN b) : SN t := by
  induction w with
  | bare => exact h
  | under a _ ih =>
    refine SN.binder (.lam _ _) a (SN.lifted (ih h)) fun r => ?_
    cases r with
    | lamL r => exact .inl ⟨_,rfl,r⟩
    | lamR r => exact .inr ⟨_,rfl,r⟩

theorem Wrapped.skip {n t b P} (c : Candidate P) (w : Wrapped n t b) (h : P b) : Skip n P t := by
  induction w with
  | bare => exact h
  | under a w ih =>
    intro x hx
    exact (skipCandidate c _).beta a (SN.lifted (w.strong (c.strong h))) hx (by rw [dropOne]; exact ih h)

theorem Wrapped.unwrap {n t b} (w : Wrapped n t b) : ∀ xs, xs.length = n → ∀ ys, Join (apps t (xs ++ ys)) (apps b ys) := by
  induction w with
  | bare => intro xs l ys; cases xs with | nil => exact .refl _ | cons => simp at l
  | @under a n t b k c _ _ ih =>
    intro xs l ys
    cases xs with
    | nil => simp at l
    | cons x xs =>
      have one : Join (.app (.lam k c a (lift 1 t)) x) (UK2.subst [x] (lift 1 t)) := Par.join (.beta (.same _) (.same x))
      rw [dropOne] at one
      exact (one.map (fun z => apps z (xs ++ ys)) fun p => p.spine (.same _)).trans (ih xs (by simpa using l) ys)

/-! ## Telescopes -/

section
variable {T : Table} {H : Hole} (good : H.Good)
include good

theorem meansTame : Tame (Means T H) :=
  ⟨fun h j => h.join good j,fun h k => h.unique good k,fun h => h.candidate good⟩

/-- What an idle function does is a member of the type it lands in. -/
theorem unveil {k n} : ∀ {seen Ps ps t A P}, Ps.length = n → ps.length = n → Idle n t → Means T H (given k seen Ps ps A) P → P t →
    ∃ b Q, Means T H A Q ∧ Q b ∧ Wrapped n t b := by
  induction n with
  | zero =>
    intro seen Ps ps t A P a b _ m h
    cases Ps with
    | nil =>
      have m : Means T H A P := by cases ps <;> simpa [given] using m
      exact ⟨t,P,m,h,.bare⟩
    | cons => simp at a
  | succ n ih =>
    intro seen Ps ps t A P a b i m h
    cases Ps with
    | nil => simp at a
    | cons A₀ Ps => cases ps with
      | nil => simp at b
      | cons p ps =>
        cases i with
        | @succ _ u _ _ a₀ i =>
          have s := (Means.candidate good m).strong h
          rw [given] at m
          obtain ⟨P',R,dom,tot,cod,rfl⟩ := m.ofPi
          have x := (Means.candidate good dom).var 0
          obtain ⟨Q,q⟩ := tot _ x
          have m' := cod _ _ q
          rw [dropOne] at m'
          have hu := (Means.candidate good m').closed (h _ x _ q) .beta
          rw [dropOne] at hu
          obtain ⟨b,Q',mb,hb,w⟩ := ih (by simpa using a) (by simpa using b) i m' hu
          exact ⟨b,Q',mb,hb,.under (SN.child s .lamL) w⟩

theorem Args.apply {k seen bs xs} (h : Args (Means T H) seen bs xs) (a : Expr) {f P}
    (t : Means T H (UK2.subst seen (tele k bs a)) P) (m : P f) :
    ∃ Q, Means T H (UK2.subst (xs.reverse ++ seen) a) Q ∧ Q (apps f xs) := by
  induction h generalizing f P with
  | nil => exact ⟨P,t,m⟩
  | @cons seen b Q x bs xs p q _ ih =>
    rw [← runPlug,show tele k (b::bs) a = .pi k b.mode b.ty (tele k bs a) from rfl,runPi,runPlug] at t
    obtain ⟨P',R,a',t',r,rfl⟩ := t.ofPi
    cases a'.unique good p
    obtain ⟨Q',rq⟩ := t' _ q
    have next := r _ _ rq
    rw [openOne] at next
    simpa [apps] using ih next (m _ q _ rq)

omit good in
theorem Args.split {I : Rel} {seen : List Expr} {bs cs : Ctx} {xs : List Expr} (h : Args I seen (bs ++ cs) xs) :
    Args I seen bs (xs.take bs.length) ∧ Args I ((xs.take bs.length).reverse ++ seen) cs (xs.drop bs.length) := by
  induction bs generalizing seen xs with
  | nil => exact ⟨.nil,by simpa using h⟩
  | cons b bs ih =>
    cases h with
    | cons a q t =>
      obtain ⟨u,v⟩ := ih t
      exact ⟨.cons a q u,by simpa using v⟩

/-- A family type read in the present parameters. -/
theorem Shape.means {I : Rel} {key : String} {f : Decl} {xs} (found : T.find key = some f) (ne : key ≠ self) (t : Tame I)
    (sub : ∀ A P, I A P → Means T H A P) (s : Shape f.params I key f.shape xs) :
    Means T H (.fam key xs) (Data f.params I key f.shape xs) := .fam I found ne t sub s

section
variable {I : Rel} {key : String} {f : Decl} {ps qs : List Expr} (found : T.find key = some f) (ne : key ≠ self)
  (tame : Tame I) (sub : ∀ A P, I A P → Means T H A P) (F : Frame f.params I key f.shape ps) (near : Meet ps qs)
include found ne tame sub F near

theorem motiveAt {m m₀ P l} (w : Wrapped f.params m m₀) (le : f.params ≤ f.shape.indices.length)
    (tm : Means T H (UK2.subst qs.reverse (motiveTy key f l)) P) (hm : P m₀)
    {ix x} (hi : Fine f.params I f.shape ps ix) (hx : Data f.params I key f.shape ix x) :
    ∃ Q, Means T H (apps m (ix ++ [x])) Q := by
  have lp : (ix.take f.params).length = f.params := by
    have : ∀ {xs ys}, Meet xs ys → xs.length = ys.length := by
      intro xs ys h; induction h <;> simp_all
    exact (this hi.1).trans F.1
  have lq : qs.length = f.params := by
    have : ∀ {xs ys}, Meet xs ys → xs.length = ys.length := by
      intro xs ys h; induction h <;> simp_all
    exact (this near).symm.trans F.1
  have a : Args (Means T H) qs.reverse ((f.shape.indices.drop f.params).map Binder.index) (ix.drop f.params) :=
    Args.move (meansTame good) (hi.2.map sub) near.reverse
  have e : motiveTy key f l = tele .many ((f.shape.indices.drop f.params).map Binder.index)
      (.pi .many .index (.fam key ((List.range f.shape.indices.length).reverse.map Expr.var)) (.univ l)) := by
    unfold motiveTy tele; rw [List.foldr_map]; rfl
  rw [e] at tm
  obtain ⟨Q,q,n⟩ := Args.apply good a _ tm hm
  have width : (qs ++ ix.drop f.params).length = f.shape.indices.length := by
    have := a.length
    simp at this ⊢
    omega
  rw [show (ix.drop f.params).reverse ++ qs.reverse = (qs ++ ix.drop f.params).reverse by simp,
    ← runPlug,runPi,runFam,runUniv,runPlug,indexVars _ _ width] at q
  obtain ⟨P',R,a',t',r,rfl⟩ := q.ofPi
  have here := Shape.means good found ne tame sub ⟨ps,F,hi⟩
  have j : Meet ix (qs ++ ix.drop f.params) := by
    have := (hi.1.trans near).append (.refl (ix.drop f.params))
    rwa [List.take_append_drop] at this
  cases here.agree good a' (j.fam key)
  obtain ⟨Q',rq⟩ := t' _ hx
  have u := r _ _ rq
  rw [← runPlug,runUniv] at u
  cases u.ofUniv.1
  obtain ⟨_,Z,z,_⟩ := Level.means (H := H) (n _ hx _ rq)
  refine ⟨Z,Interp.join good (A := apps m₀ (ix.drop f.params ++ [x])) ?_ ?_⟩
  · rw [apps,List.foldl_append]; exact z
  · have := (w.unwrap _ lp (ix.drop f.params ++ [x])).symm
    rwa [← List.append_assoc,List.take_append_drop] at this

structure Reached (T : Table) (H : Hole) (s : Branch) (seen actual : List Expr) : Prop where
  width : actual.length = s.ctx.length
  recover : s.originals.map (UK2.subst actual) = seen
  typed : Args (Means T H) [] s.ctx.reverse actual.reverse

omit good found ne tame sub F near in
theorem Reached.arg {s seen actual} (p : Reached T H s seen actual) {b : Binder} (closed : Scoped seen.length b.ty) :
    UK2.subst actual (s.arg b).ty = UK2.subst seen b.ty := by
  simp only [Branch.arg,compose,p.recover]
  exact closed _ _ rfl

omit good found ne tame sub F near in
theorem Reached.more {s seen actual} (p : Reached T H s seen actual) {added : Ctx} {extra : List Expr}
    (x : Expr) (ms : List YutaUsage.Mode) (width : extra.length = added.length)
    (pos : UK2.subst (extra ++ actual) (.var (extra.length-1)) = x)
    (args : Args (Means T H) actual added.reverse extra.reverse) :
    Reached T H (s.push added ms) (x::seen) (extra ++ actual) := by
  refine ⟨by simp [Branch.push,width,p.width],?_,?_⟩
  · simp only [Branch.push,List.map_cons,← width,pos,List.map_map,List.cons.injEq,true_and]
    rw [← p.recover]
    exact List.map_congr_left fun t _ => dropPrefix extra actual t
  · simp only [Branch.push,List.reverse_append]
    refine UK3.Args.append p.typed ?_
    simpa using args

omit good found ne tame sub F near in
theorem Reached.ihType {s seen actual} (p : Reached T H s seen actual) (key : String) (m x : Expr)
    (ix : List Expr) (closed : Scoped seen.length (.fam key ix)) :
    UK2.subst (x::actual) (s.ih m ix) = apps m (ix.map (UK2.subst seen) ++ [x]) := by
  have eq := p.arg (b := ⟨lin,.fam key ix⟩) closed
  have inner : (ix.map (UK2.subst s.originals)).map (UK2.subst actual) = ix.map (UK2.subst seen) := by
    simp only [Branch.arg,UK2.subst,mapVars,Expr.fam.injEq,true_and] at eq
    exact eq
  have c : UK2.subst (x::actual) (lift (s.ctx.length+1) m) = m := by
    rw [← p.width]
    exact (cancel (x::actual) 0 m).trans (lift_zero m)
  have a : (ix.map (fun z => lift 1 (UK2.subst s.originals z))).map (UK2.subst (x::actual)) = ix.map (UK2.subst seen) := by
    rw [← inner,List.map_map,List.map_map]
    exact List.map_congr_left fun t _ => dropPrefix [x] actual _
  unfold Branch.ih
  rw [← runPlug,runApps,runPlug,c,List.map_append,a,List.map_cons,List.map_nil]
  simp [UK2.subst,mapVars,lift_zero]

/-- What is known of a child while its parent is eliminated. -/
def Folded (T : Table) (H : Hole) (n : Nat) (I : Rel) (key : String) (f : Family) (ps : List Expr) (p : Routes) (m : Expr) (bs : List Expr)
    (ix : List Expr) : Pred := fun x => Data n I key f ix x ∧
  (Meet (ix.take n) ps → ∀ Q, Means T H (apps m (ix ++ [x])) Q → Q (.elim key p m bs x))

omit near in
/-- `seen` are the values the meaning speaks of, `past` those that the branch was typed with. -/
theorem Reached.grow {p m bs}
    (mot : ∀ ix x, Fine f.params I f.shape ps ix → Data f.params I key f.shape ix x → ∃ Q, Means T H (apps m (ix ++ [x])) Q)
    {fs r bits s out seen past actual xs} (scope : UK2.grow key m s fs bits = .ok out)
    (closed : LocalFields key past.length fs) (j : Meet seen past)
    (a : Fields I (Folded T H f.params I key f.shape ps p m bs) seen fs xs)
    (t : RowOK I (Data f.params I key f.shape) (Fine f.params I f.shape ps) r seen fs) (pre : Reached T H s past actual) :
    Reached T H out (xs.reverse ++ past) ((inputs key p m bs xs bits).reverse ++ actual) := by
  induction a generalizing s actual bits past with
  | nil =>
    cases bits with
    | nil => rw [UK2.grow] at scope; cases scope; exact pre
    | cons => simp [UK2.grow,throw] at scope
  | @stored seen b Q x fs xs q hx _ ih =>
    rw [LocalFields] at closed
    have e := pre.arg (b := Field.binding key (.stored b)) closed.1
    cases bits with
    | nil => simp [UK2.grow,throw] at scope
    | cons down rs =>
      cases down with
      | true => rw [UK2.grow] at scope; contradiction
      | false =>
        rw [UK2.grow] at scope
        have here := (sub _ _ q).join good (j.inst b.ty)
        have next := pre.more (added := [s.arg (Field.binding key (.stored b))]) (extra := [x]) x []
          rfl (by simp [UK2.subst,mapVars,lift_zero]) (.cons (e.symm ▸ here) hx .nil)
        simpa [inputs,List.append_assoc] using ih (past := x::past) scope closed.2 (.cons (.refl _) j) (t.2 _ _ q hx) next
  | @child seen c ix x fs xs hx _ ih =>
    rw [LocalFields] at closed
    have e := pre.arg (b := Field.binding key (.child c ix)) closed.1
    have fam : Means T H (UK2.subst past (Field.binding key (.child c ix)).ty)
        (Data f.params I key f.shape (ix.map (UK2.subst seen))) := by
      simp only [Field.binding,UK2.subst,mapVars]
      exact (Shape.means good found ne tame sub ⟨ps,F,t.1⟩).join good ((j.insts ix).fam key)
    have first := e.symm ▸ fam
    cases bits with
    | nil => simp [UK2.grow,throw] at scope
    | cons down rs =>
      cases down with
      | false =>
        rw [UK2.grow] at scope
        have next := pre.more (added := [s.arg (Field.binding key (.child c ix))]) (extra := [x]) x []
          rfl (by simp [UK2.subst,mapVars,lift_zero]) (.cons first hx.1 .nil)
        simpa [inputs,List.append_assoc] using ih (past := x::past) scope closed.2 (.cons (.refl _) j) (t.2 _ hx.1) next
      | true =>
        rw [UK2.grow] at scope
        obtain ⟨Q,q⟩ := mot _ _ t.1 hx.1
        have hyp : Means T H (UK2.subst (x::actual) (s.ih m ix)) Q := by
          rw [pre.ihType key m x ix closed.1]
          exact q.join good (((j.insts ix).append (.refl [x])).apps m)
        have next := pre.more (added := (s.arg ⟨c,.fam key ix⟩).descend (s.ih m ix))
          (extra := [.elim key p m bs x,x]) x [c] rfl (by simp [UK2.subst,mapVars,lift_zero])
          (.cons first hx.1 (.cons hyp (hx.2 t.1.1 _ q) .nil))
        simpa [inputs,List.append_assoc] using ih (past := x::past) scope closed.2 (.cons (.refl _) j) (t.2 _ hx.1) next

theorem eliminate {p m bs}
    (mot : ∀ ix x, Fine f.params I f.shape ps ix → Data f.params I key f.shape ix x → ∃ Q, Means T H (apps m (ix ++ [x])) Q)
    (le : f.params ≤ f.shape.indices.length)
    (sm : SN m) (sb : ∀ b ∈ bs, SN b)
    (arms : ∀ j row b bits, f.shape.rows[j]? = some row → bs[j]? = some b → p[j]? = some bits →
      ∃ s P b₀, branchScope f.params key qs row bits m = .ok s ∧ Means T H (s.expected key j row m) P ∧ P b₀ ∧ Wrapped f.params b b₀)
    (kept : ∀ row ∈ f.shape.rows, Kept f.params f.shape row)
    (scopes : ∀ row ∈ f.shape.rows, LocalFields key f.params (row.fields.drop f.params) ∧ rowClosed row = true)
    {ix x} (hx : Data f.params I key f.shape ix x) (at_ : Meet (ix.take f.params) ps) :
    ∀ Q, Means T H (apps m (ix ++ [x])) Q → Q (.elim key p m bs x) := by
  have size : ∀ {xs ys}, Meet xs ys → xs.length = ys.length := by
    intro xs ys h; induction h <;> simp_all
  have lq : qs.length = f.params := (size near).symm.trans F.1
  refine Data.induct (H := fun ix x => Meet (ix.take f.params) ps → ∀ Q, Means T H (apps m (ix ++ [x])) Q → Q (.elim key p m bs x))
    ?_ hx at_
  intro ix x h at_ Q q
  refine (q.candidate good).elim sm (.family sb _) h.1 ?_
  intro j ys b bits r hb hp len
  obtain ⟨row,tag,params,lands,fields⟩ := h.2 j ys r
  have mem := List.mem_of_getElem? tag
  have params := params.trans at_
  have fields' : Fields I (Folded T H f.params I key f.shape ps p m bs) ps.reverse (row.fields.drop f.params) (ys.drop f.params) := by
    refine Fields.moveBy tame (fun u h => ⟨by rw [← dataStable u]; exact h.1,fun z Q q => ?_⟩) fields params.reverse
    exact h.2 ((u.take _).trans z) Q (q.join good ((u.symm.append (.refl _)).apps m))
  obtain ⟨s,B,b₀,scope,tb,hb',w⟩ := arms j row b bits tag hb hp
  obtain ⟨loc,closed⟩ := scopes row mem
  obtain ⟨b1,b2,g⟩ := scopeOK scope
  have ln := (kept row mem).length le
  have lt : (ys.take f.params).length = f.params := by rw [size params,F.1]
  have ly : f.params ≤ ys.length := by rw [List.length_take] at lt; omega
  have reach := Reached.grow good found ne tame sub F mot (seen := ps.reverse) (past := qs.reverse) (actual := []) g
    (by simpa [lq] using loc) near.reverse fields' (F.2.2 row mem)
    ⟨rfl,by simp only [runEmpty,List.map_id],.nil⟩
  have a := reach.typed
  rw [List.append_nil,List.reverse_reverse] at a
  -- The branch under its unused binders behaves as the branch.
  have hb'' : B (apps b (ys.take f.params)) :=
    (w.skip (tb.candidate good) hb').apply lt fun y my => by
      have sy := h.1.reds r
      exact SN.child sy (.intro (List.mem_of_mem_take my))
  obtain ⟨Q',q',n⟩ := Args.apply good a (k := .once) (s.goal key j row m) (P := B) (by
    rw [runEmpty]
    simpa [tele,Branch.expected,List.foldr_reverse] using tb) hb''
  have whole := inputsSkip key p m b bs ly b1
  rw [whole] at n
  rw [List.append_nil] at q'
  have lz : (qs ++ ys.drop f.params).length = row.fields.length := by
    have := fields.length
    simp at this ⊢; omega
  rw [resultType s key j row m (qs ++ ys.drop f.params) _ lz (by simpa using reach.width)
    (by simpa using reach.recover) fun t ht => scopedAt (List.all_eq_true.mp closed t ht)] at q'
  have near' : Meet ys (qs ++ ys.drop f.params) := by
    have := (params.trans near).append (.refl (ys.drop f.params))
    rwa [List.take_append_drop] at this
  have e : Join (apps m (ix ++ [x])) (apps m (row.result.map (UK2.subst (qs ++ ys.drop f.params).reverse) ++ [.intro key j (qs ++ ys.drop f.params)])) := by
    refine Meet.apps (((Meet.of lands).2.trans (near'.reverse.insts row.result)).append (.cons ?_ .nil)) m
    exact r.star.join.trans (near'.map (Expr.intro key j) fun p => .intro p)
  cases q.agree good q' e
  exact n
end
end
end Param
