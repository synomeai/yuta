import research.UK3.Hidden
import research.UK3.Registered

/-! The abstraction theorem: a well typed term keeps every relation given for
the hidden types, as long as it never takes a hidden value apart. The proof
follows the rules of typing once, for any number of sides. -/
namespace UK3.Many
open UK2 Expr

variable {ι : Type} [Sides ι]

/-! ### Reading a type back -/

section
variable {M : Model ι} {S : Nat → Rel ι} {ok : Nat → Prop} {kn : String → Prop} {A B : Tup ι} {P Q : Rel ι}

theorem Same.pi {a a' e e' : Tup ι} (h : Same (fun i => .pi k b (a i) (e i)) fun i => .pi k' b' (a' i) (e' i)) :
    Same a a' ∧ Same e e' := by
  have j := fun i => (show Join (Expr.pi _ _ _ _) (.pi _ _ _ _) by simpa only [bare] using h i).pi
  exact ⟨fun i => (j i).2.2.1,fun i => (j i).2.2.2⟩

theorem Same.sigma {a a' e e' : Tup ι} (h : Same (fun i => .sigma k b (a i) (e i)) fun i => .sigma k' b' (a' i) (e' i)) :
    Same a a' ∧ Same e e' := by
  have j := fun i => (show Join (Expr.sigma _ _ _ _) (.sigma _ _ _ _) by simpa only [bare] using h i).sigma
  exact ⟨fun i => (j i).2.2.1,fun i => (j i).2.2.2⟩

variable [Inhabited ι]

theorem Interp.ofUniv (h : Interp M S ok kn A P) (j : Same A fun _ => .univ k) : P = S k ∧ ok k := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | univ o => cases j.levels; exact ⟨rfl,o⟩
  | hidden _ c => have := Same.former j (formerApps ..) rfl (a := fun _ => c _); simp at this
  | _ => have := Same.former j rfl rfl; simp at this

theorem Interp.ofPi {a e : Tup ι} (h : Interp M S ok kn A P) (j : Same A fun i => .pi k b (a i) (e i)) :
    ∃ P' R, Interp M S ok kn a P' ∧ (∀ x, P' x → ∃ Q, R x Q) ∧
      (∀ x Q, R x Q → Interp M S ok kn (fun i => UK2.subst [x i] (e i)) Q) ∧ P = Arrow P' R := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | pi R p t q =>
    exact ⟨_,R,.step j.pi.1.symm p,t,fun x Q r => .step (open_ j.pi.2 (.refl x)).symm (q x Q r),rfl⟩
  | hidden _ c => have := Same.former j (formerApps ..) rfl (a := fun _ => c _); simp at this
  | _ => have := Same.former j rfl rfl; simp at this

theorem Interp.ofSigma {a e : Tup ι} (h : Interp M S ok kn A P) (j : Same A fun i => .sigma k b (a i) (e i)) :
    ∃ P' R, Interp M S ok kn a P' ∧ (∀ x, P' x → ∃ Q, R x Q) ∧
      (∀ x Q, R x Q → Interp M S ok kn (fun i => UK2.subst [x i] (e i)) Q) ∧ P = Both P' R := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | sigma R p t q =>
    exact ⟨_,R,.step j.sigma.1.symm p,t,fun x Q r => .step (open_ j.sigma.2 (.refl x)).symm (q x Q r),rfl⟩
  | hidden _ c => have := Same.former j (formerApps ..) rfl (a := fun _ => c _); simp at this
  | _ => have := Same.former j rfl rfl; simp at this

theorem Interp.ofFam (good : M.Good) {xs : List (Tup ι)} (h : Interp M S ok kn A P)
    (j : Same A fun i => .fam key (row i xs)) :
    P = M.data key xs ∧ kn key ∧ ∃ ys, Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i ys)) ∧
      M.index key ys := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | fam o i => have e := Same.former j rfl rfl; simp at e; subst e; exact ⟨good.stable j,o,_,j.symm,i⟩
  | hidden _ c => have := Same.former j (formerApps ..) rfl (a := fun _ => c _); simp at this
  | _ => have := Same.former j rfl rfl; simp at this

omit [Inhabited ι] in
theorem Interp.mono {N : Model ι} {S' ok' kn'} (h : Interp N S ok kn A P)
    (u : ∀ k, ok k → ok' k ∧ S k = S' k)
    (w : ∀ k, kn k → kn' k ∧ N.data k = M.data k ∧ N.index k = M.index k) (c : N.hidden = M.hidden) :
    Interp M S' ok' kn' A P := by
  induction h with
  | step r _ ih => exact .step r ih
  | univ o => rw [(u _ o).2]; exact .univ (u _ o).1
  | pi R _ t _ ih body => exact .pi R ih t body
  | sigma R _ t _ ih body => exact .sigma R ih t body
  | fam o i => obtain ⟨k,d,e⟩ := w _ o; rw [d]; exact .fam k (e ▸ i)
  | hidden d e => exact .hidden (c ▸ d) e
end

theorem levelIff {M : Model ι} {n T} : Level M n T ↔ ∃ Q, Interp M (Level M) (· < n) M.known T Q := by
  have e : ∀ k, k < n → (fun X => ∃ _ : k < n, Level M k X) = Level M k :=
    fun k h => funext fun X => propext ⟨fun ⟨_,x⟩ => x,fun x => ⟨h,x⟩⟩
  rw [Level]
  exact ⟨fun ⟨Q,h⟩ => ⟨Q,h.mono (fun k l => ⟨l,e k l⟩) (fun _ k => ⟨k,rfl,rfl⟩) rfl⟩,
    fun ⟨Q,h⟩ => ⟨Q,h.mono (fun k l => ⟨l,(e k l).symm⟩) (fun _ k => ⟨k,rfl,rfl⟩) rfl⟩⟩

theorem Level.means {M : Model ι} {n T} (h : Level M n T) : ∃ P, Means M T P ∧
    ∀ m, n ≤ m → Interp M (Level M) (· < m) M.known T P := by
  obtain ⟨P,p⟩ := levelIff.mp h
  exact ⟨P,p.mono (fun _ _ => ⟨trivial,rfl⟩) (fun _ _ => ⟨trivial,rfl,rfl⟩) rfl,
    fun m le => p.mono (fun k (l : k < n) => ⟨Nat.lt_of_lt_of_le l le,rfl⟩) (fun _ k => ⟨k,rfl,rfl⟩) rfl⟩

/-! ### Substitutions with values in front -/

theorem over_append (s : Sub) (xs ys : List Expr) : over s (xs ++ ys) = over (over s ys) xs := by
  induction xs <;> simp_all [over]

omit [Sides ι] in
theorem after_append (s : ι → Sub) (xs ys : List (Tup ι)) : after s (xs ++ ys) = after (after s ys) xs := by
  funext i; simp [after,over_append]

theorem overLift (s : Sub) (xs : List Expr) (t : Expr) : run (over s xs) (lift xs.length t) = run s t := by
  induction xs with
  | nil => rw [List.length_nil,lift_zero]; rfl
  | cons x xs ih => rw [List.length_cons,← lift_add,over,snocLift,ih]

theorem overPlug (xs : List Expr) : over .var xs = plug xs := by
  induction xs with
  | nil => funext i; simp [over,plug]
  | cons x xs ih => rw [over,ih,plugSnoc]

theorem runVars (t : Expr) : run .var t = t := by
  rw [show (Expr.var : Sub) = plug [] from overPlug [],runPlug,runEmpty]; rfl

theorem overRaise (s : Sub) (xs : List Expr) (t : Expr) :
    UK2.subst xs (run (raises s xs.length) t) = run (over s xs) t := by
  induction xs generalizing t with
  | nil => rw [runEmpty]; rfl
  | cons x xs ih =>
    rw [← openOne]
    have : run (plug xs) ∘ raises s xs.length = over s xs := by
      funext i
      have := ih (.var i)
      simpa [runVar,← runPlug] using this
    have e : run (up (plug xs)) (run (raises s (x::xs).length) t) = run (up (over s xs)) t := by
      rw [runRun]
      congr 1
      funext i
      cases i with
      | zero => simp [raises,up,runVar]
      | succ i =>
        simp only [Function.comp_apply,List.length_cons,raises,up,← this]
        exact runLift (plug xs) 1 _
    rw [e,snocUp]; rfl

theorem runOver (s : Sub) (xs : List Expr) (t : Expr) :
    run s (UK2.subst xs t) = run (over s (xs.map (run s))) t := by
  rw [runSub,← overRaise,List.length_map]

/-- A term with `n` free variables. -/
def Closed (n : Nat) (t : Expr) := ∀ s, run (raises s n) t = t
def ClosedTel (n : Nat) (bs : Ctx) := ∀ s, tel (raises s n) bs = bs

theorem Closed.over {xs : List Expr} {n t} (h : Closed n t) (len : xs.length = n) (s : Sub) :
    run (over s xs) t = UK2.subst xs t := by subst len; rw [← overRaise,h]

theorem Closed.any {xs : List Expr} {n t} (h : Closed n t) (len : xs.length = n) (s r : Sub) :
    run (Many.over s xs) t = run (Many.over r xs) t := (h.over len s).trans (h.over len r).symm

theorem ClosedTel.cons {n b bs} (h : ClosedTel n (b::bs)) : Closed n b.ty ∧ ClosedTel (n+1) bs := by
  have g := fun s => List.cons.inj (h s)
  exact ⟨fun s => congrArg Binder.ty (g s).1,fun s => (g s).2⟩

theorem Closed.fam {n key ix} (h : Closed n (.fam key ix)) : ∀ a ∈ ix, Closed n a := by
  intro a m s
  have e := h s
  rw [runFam] at e
  have e := (Expr.fam.inj e).2
  exact List.map_inj_left.mp (e.trans (List.map_id ix).symm) a m

omit [Sides ι] in
theorem imageAny {t : Expr} {seen : List (Tup ι)} {n} (h : Closed n t) (len : seen.length = n) (s r : ι → Sub) :
    image (after s seen) t = image (after r seen) t :=
  funext fun i => h.any (by simpa using len) (s i) (r i)

section
variable {I : Tup ι → Rel ι → Prop}

omit [Sides ι] in
theorem Args.move {seen : List (Tup ι)} {n bs xs} {s : ι → Sub} (r : ι → Sub)
    (h : Args I (after s seen) bs xs) (cl : ClosedTel n bs) (len : seen.length = n) : Args I (after r seen) bs xs := by
  induction bs generalizing seen xs n with
  | nil => cases h; exact .nil
  | cons b bs ih =>
    cases h with
    | cons a m k =>
      have c := cl.cons
      refine .cons (imageAny c.1 len s r ▸ a) m ?_
      exact ih (seen := _::seen) k c.2 (by simp [len])

omit [Sides ι] in
theorem Args.length {s : ι → Sub} {bs xs} (h : Args I s bs xs) : xs.length = bs.length := by
  induction h <;> simp_all

omit [Sides ι] in
theorem Fields.length {D} {s : ι → Sub} {fs xs} (h : Fields I D s fs xs) : xs.length = fs.length := by
  induction h <;> simp_all

omit [Sides ι] in
theorem Args.map {J : Tup ι → Rel ι → Prop} {s : ι → Sub} {bs xs} (h : Args I s bs xs)
    (w : ∀ A P, I A P → J A P) : Args J s bs xs := by
  induction h with
  | nil => exact .nil
  | cons a b _ ih => exact .cons (w _ _ a) b ih

omit [Sides ι] in
theorem Args.append {s : ι → Sub} {bs xs cs ys} (a : Args I s bs xs)
    (b : Args I (after s xs.reverse) cs ys) : Args I s (bs ++ cs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons p q _ ih =>
    refine .cons p q (ih ?_)
    rw [List.reverse_cons,after_append] at b
    exact b
end

/-! ### What is known of the declarations -/

def TelOK (I : Tup ι → Rel ι → Prop) : (ι → Sub) → Ctx → Prop
  | _,[] => True
  | s,b::bs => (∃ Q, I (image s b.ty) Q) ∧ ∀ Q x, I (image s b.ty) Q → Q x → TelOK I (bind s x) bs

def RowOK (I : Tup ι → Rel ι → Prop) (D : List (Tup ι) → Rel ι) (ok : List (Tup ι) → Prop)
    (result : List Expr) : (ι → Sub) → List Field → Prop
  | s,[] => ok (result.map (image s))
  | s,.stored b::fs => (∃ Q, I (image s b.ty) Q) ∧
      ∀ Q x, I (image s b.ty) Q → Q x → RowOK I D ok result (bind s x) fs
  | s,.child _ ix::fs => ok (ix.map (image s)) ∧
      ∀ x, D (ix.map (image s)) x → RowOK I D ok result (bind s x) fs

/-- `abs` lists the hidden families. Any relation is allowed there. -/
structure FamilyOK (M : Model ι) (abs : String → Bool) (key : String) (f : Family) (N : Model ι) : Prop where
  older : ∀ k, N.known k → M.known k ∧ N.data k = M.data k ∧ N.index k = M.index k
  same : N.hidden = M.hidden
  known : M.known key
  data : abs key = false → M.data key = Data (Small N) key f
  empty : abs key = true → f.rows = []
  index : M.index key = Args (Small N) (fun _ => .var) (f.indices.map Binder.index)
  tel : TelOK (Small N) (fun _ => .var) (f.indices.map Binder.index)
  rows : ∀ row ∈ f.rows, RowOK (Small N) (M.data key) (M.index key) row.result (fun _ => .var) row.fields

def Adequate (d : Env) (M : Model ι) (abs : String → Bool) :=
  ∀ key f, family d key = .ok f → ∃ N, FamilyOK M abs key f N

/-- Every global is related to itself. This is the assumption on the
operations of a hidden type, and holds of a hidden `X : Type` itself. -/
def Grounded (d : Env) (M : Model ι) := ∀ a i, (a,i) ∈ d.globals.zipIdx →
  ∃ P, Means M (fun _ => a.binding.ty) P ∧ P fun _ => .global a.name

section
variable {M N : Model ι} {abs : String → Bool} {key : String} {f : Family}

theorem FamilyOK.means (h : FamilyOK M abs key f N) {A P} (s : Small N A P) : Means M A P :=
  s.mono (fun _ e => e.elim) (fun k n => ⟨trivial,(h.older k n).2⟩) h.same

variable [Inhabited ι] (good : M.Good)
include good

theorem Interp.unique {A P Q} (h : Means M A P) (k : Means M A Q) : P = Q := h.agree good k (.refl A)

theorem Args.lower {I : Tup ι → Rel ι → Prop} (h : ∀ {A P}, I A P → Means M A P)
    {s bs xs} (a : Args (Means M) s bs xs) (t : TelOK I s bs) : Args I s bs xs := by
  induction a with
  | nil => exact .nil
  | cons a b _ ih =>
    obtain ⟨⟨Q,q⟩,t⟩ := t
    cases Interp.unique good a (h q)
    exact .cons q b (ih (t _ _ q b))

theorem FamilyOK.fields (h : FamilyOK M abs key f N) {s fs xs r}
    (a : Args (Means M) s (fs.map (Field.binding key)) xs)
    (t : RowOK (Small N) (M.data key) (M.index key) r s fs) :
    Fields (Small N) (M.data key) s fs xs ∧ M.index key (r.map (image (after s xs.reverse))) := by
  induction fs generalizing s xs with
  | nil => cases a; exact ⟨.nil,t⟩
  | cons x fs ih =>
    cases a with
    | cons a b c =>
      cases x with
      | stored v =>
        obtain ⟨⟨Q,q⟩,t⟩ := t
        cases Interp.unique good a (h.means q)
        obtain ⟨l,m⟩ := ih c (t _ _ q b)
        exact ⟨.stored q b l,by rw [List.reverse_cons,after_append]; exact m⟩
      | child m ix =>
        have e := a.ofFam good (key := key) (xs := ix.map (image s))
          (.eq fun i => by simp [image,Field.binding])
        cases e.1
        obtain ⟨l,m⟩ := ih c (t.2 _ b)
        exact ⟨.child b l,by rw [List.reverse_cons,after_append]; exact m⟩

/-! ### Elimination -/


/-- Applying a related function of an iterated type to related arguments. -/
theorem Args.apply {k s bs xs} (h : Args (Means M) s bs xs) (a : Expr) {g : Tup ι} {P}
    (t : Means M (image s (tele k bs a)) P) (m : P g) :
    ∃ Q, Means M (image (after s xs.reverse) a) Q ∧ Q (fun i => apps (g i) (row i xs)) := by
  induction h generalizing g P with
  | nil => exact ⟨P,t,m⟩
  | @cons s b Q x bs xs p q _ ih =>
    obtain ⟨P',R,a',t',r,rfl⟩ := t.ofPi (k := k) (b := b.mode) (a := image s b.ty) (e := fun i => run (up (s i)) (tele k bs a))
      (.eq fun i => by simp only [image,tele,List.foldr_cons,runPi])
    cases Interp.unique good a' p
    obtain ⟨Q',rq⟩ := t' _ q
    have next := r _ _ rq
    simp only [snocUp] at next
    rw [List.reverse_cons,after_append]
    exact ih next (m _ q _ rq)

/-- The motive yields a type at every related index and member. -/
theorem motiveAt {s : ι → Sub} {m : Tup ι} {P l} (h : FamilyOK M abs key f N) (t : Means M (image s (motiveTy key f l)) P)
    (cl : ∀ s, run s (motiveTy key f l) = motiveTy key f l) (hm : P m) {ix x} (hi : M.index key ix)
    (hx : M.data key ix x) : ∃ Q, Means M (fun i => apps (m i) (row i ix ++ [x i])) Q := by
  have a : Args (Means M) (fun _ => .var) (f.indices.map Binder.index) ix :=
    Args.map (h.index ▸ hi) fun _ _ s => h.means s
  have e : motiveTy key f l = tele .many (f.indices.map Binder.index)
      (.pi .many .index (.fam key ((List.range f.indices.length).reverse.map Expr.var)) (.univ l)) := by
    simp [motiveTy,tele,List.foldr_map,Binder.index]
  have t' : Means M (image (fun _ => .var) (motiveTy key f l)) P := by
    rw [show image (fun _ : ι => .var) (motiveTy key f l) = image s (motiveTy key f l) from
      funext fun i => (cl _).trans (cl _).symm]; exact t
  rw [e] at t'
  obtain ⟨Q,q,n⟩ := a.apply good _ t' hm
  obtain ⟨P',R,a',t',r,rfl⟩ := q.ofPi (k := .many) (b := .index) (a := fun i => .fam key (row i ix)) (e := fun _ => .univ l)
    (.eq fun i => by
      have := indexVars (row i ix) f.indices.length (by simpa using a.length)
      rw [← List.map_reverse] at this
      simp only [image,after,runPi,runFam,runUniv,overPlug,runPlug,this])
  cases (a'.ofFam good (.refl _)).1
  obtain ⟨Q',rq⟩ := t' _ hx
  cases ((r _ _ rq).ofUniv (k := l) (.eq fun i => by rw [← runPlug,runUniv])).1
  obtain ⟨Z,z,_⟩ := Level.means (n _ hx _ rq)
  exact ⟨Z,by simpa only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil] using z⟩
end

/-- The arguments of an arm: the fields, and the result at each recursive one. -/
def feed (r : Tup ι → Tup ι) : List (Tup ι) → List Bool → List (Tup ι)
  | x::xs,down::bits => (if down then [x,r x] else [x]) ++ feed r xs bits
  | _,_ => []

abbrev fold (key : String) (p : Routes) (m : Tup ι) (bs : List (Tup ι)) (x : Tup ι) : Tup ι :=
  fun i => .elim key p (m i) (row i bs) (x i)

omit [Sides ι] in
theorem rowFeed (i : ι) : row i (feed (fold key p m bs) xs bits) = inputs key p (m i) (row i bs) (row i xs) bits := by
  induction xs generalizing bits with
  | nil => simp [feed,inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [feed,inputs]
    | cons down bits => unfold inputs at ih ⊢; cases down <;> simp [feed,ih]

/-- The arguments `actual` of an arm agree with the fields `seen`. -/
structure Reached (M : Model ι) (s : ι → Sub) (b : Branch) (seen actual : List (Tup ι)) : Prop where
  width : actual.length = b.ctx.length
  recover : b.originals.map (image (after s actual)) = seen
  typed : Args (Means M) s b.ctx.reverse actual.reverse

section
variable {M : Model ι} {s : ι → Sub} {b : Branch} {seen actual : List (Tup ι)}

theorem Reached.at_ (p : Reached M s b seen actual) {a : Expr} (cl : Closed seen.length a) (r : ι → Sub) :
    image (after s actual) (UK2.subst b.originals a) = image (after r seen) a := by
  funext i
  have e : b.originals.map (run (after s actual i)) = row i seen := by
    rw [← p.recover]; simp [row,image]
  rw [image,runOver,e]
  exact cl.any (by simp) _ _

theorem Reached.more (p : Reached M s b seen actual) {added : Ctx} {extra : List (Tup ι)}
    (x : Tup ι) (ms : List YutaUsage.Mode) (width : extra.length = added.length)
    (pos : image (after s (extra ++ actual)) (.var (added.length-1)) = x)
    (args : Args (Means M) (after s actual) added.reverse extra.reverse) :
    Reached M s (b.push added ms) (x::seen) (extra ++ actual) := by
  refine ⟨by simp [Branch.push,width,p.width],?_,?_⟩
  · simp only [Branch.push,List.map_cons,pos,List.map_map,List.cons.injEq,true_and]
    rw [← p.recover]
    refine List.map_congr_left fun t _ => funext fun i => ?_
    rw [after_append,← width]
    simpa [image,after] using overLift (after s actual i) (row i extra) t
  · simp only [Branch.push,List.reverse_append]
    refine Args.append p.typed ?_
    simpa using args

theorem Reached.ihType (p : Reached M s b seen actual) (r : ι → Sub) (m : Expr) (x : Tup ι)
    {ix : List Expr} (cl : ∀ a ∈ ix, Closed seen.length a) :
    image (bind (after s actual) x) (b.ih m ix) =
      fun i => apps (run (s i) m) (row i (ix.map (image (after r seen))) ++ [x i]) := by
  funext i
  have a : run (bind (after s actual) x i) (lift (b.ctx.length+1) m) = run (s i) m := by
    rw [← p.width]
    simpa [bind,after,over] using overLift (s i) (row i (x::actual)) m
  unfold Branch.ih
  rw [image,runApps,a,List.map_append,List.map_map]
  congr 2
  · simp only [row,List.map_map]
    refine List.map_congr_left fun t h => ?_
    simp only [Function.comp_apply,bind,snocLift]
    exact congrFun (p.at_ (cl t h) r) i
  · simp [bind,snoc,runVar]

/-- What is known of a child while its parent is eliminated. -/
def Folded (M : Model ι) (key : String) (p : Routes) (m : Tup ι) (bs : List (Tup ι))
    (ix : List (Tup ι)) : Rel ι := fun x =>
  M.data key ix x ∧ ∀ Q, Means M (fun i => apps (m i) (row i ix ++ [x i])) Q → Q (fold key p m bs x)

theorem Reached.grow {N key abs f p m bs} (F : FamilyOK M abs key f N)
    (mot : ∀ ix x, M.index key ix → M.data key ix x →
      ∃ Q, Means M (fun i => apps (image s m i) (row i ix ++ [x i])) Q)
    {fs r bits out xs} (scope : UK2.grow key m b fs bits = .ok out)
    (closed : ClosedTel seen.length (fs.map (Field.binding key)))
    (a : Fields (Small N) (Folded M key p (image s m) bs) (after (fun _ => .var) seen) fs xs)
    (t : RowOK (Small N) (M.data key) (M.index key) r (after (fun _ => .var) seen) fs)
    (pre : Reached M s b seen actual) :
    Reached M s out (xs.reverse ++ seen) ((feed (fold key p (image s m) bs) xs bits).reverse ++ actual) := by
  induction fs generalizing b actual bits seen xs with
  | nil =>
    cases a
    cases bits with
    | nil => rw [UK2.grow] at scope; cases scope; exact pre
    | cons => simp [UK2.grow,throw] at scope
  | cons x fs ih =>
    have here := closed.cons
    cases a with
    | @stored _ v Q x _ xs q hx rest =>
      have e := pre.at_ here.1 (fun _ => .var)
      cases bits with
      | nil => simp [UK2.grow,throw] at scope
      | cons down rs =>
        cases down with
        | true => rw [UK2.grow] at scope; contradiction
        | false =>
          rw [UK2.grow] at scope
          have next := pre.more (added := [b.arg (Field.binding key (.stored v))]) (extra := [x]) x []
            rfl (funext fun _ => runVar ..) (.cons (e.symm ▸ F.means q) hx .nil)
          simpa [feed,List.append_assoc] using ih (seen := x::seen) scope here.2 rest (t.2 _ _ q hx) next
    | @child _ c ix x _ xs hx rest =>
      have e := pre.at_ here.1 (fun _ => .var)
      have fam : Means M (image (after (fun _ => .var) seen) (Field.binding key (.child c ix)).ty)
          (M.data key (ix.map (image (after (fun _ => .var) seen)))) :=
        .step (.eq fun i => by simp [image,Field.binding]) (.fam trivial t.1)
      have first := e.symm ▸ fam
      cases bits with
      | nil => simp [UK2.grow,throw] at scope
      | cons down rs =>
        cases down with
        | false =>
          rw [UK2.grow] at scope
          have next := pre.more (added := [b.arg (Field.binding key (.child c ix))]) (extra := [x]) x []
            rfl (funext fun _ => runVar ..) (.cons first hx.1 .nil)
          simpa [feed,List.append_assoc] using ih (seen := x::seen) scope here.2 rest (t.2 _ hx.1) next
        | true =>
          rw [UK2.grow] at scope
          obtain ⟨Q,q⟩ := mot _ _ t.1 hx.1
          have hyp : Means M (image (bind (after s actual) x) (b.ih m ix)) Q := by
            rw [pre.ihType (fun _ => .var) m x (Closed.fam here.1)]; exact q
          have next := pre.more (added := (b.arg ⟨c,.fam key ix⟩).descend (b.ih m ix))
            (extra := [fold key p (image s m) bs x,x]) x [c] rfl (funext fun _ => runVar ..)
            (.cons first hx.1 (.cons hyp (hx.2 _ q) .nil))
          simpa [feed,List.append_assoc] using ih (seen := x::seen) scope here.2 rest (t.2 _ hx.1) next

theorem Reached.goal (p : Reached M s b ys.reverse actual) {row : Row}
    (cl : ∀ a ∈ row.result, Closed ys.length a) (m : Expr) (key : String) (j : Nat) :
    image (after s actual) (b.goal key j row m) = fun i => apps (run (s i) m)
      (Many.row i (row.result.map (image (after (fun _ => .var) ys.reverse))) ++ [.intro key j (Many.row i ys)]) := by
  funext i
  have a : run (after s actual i) (lift b.ctx.length m) = run (s i) m := by
    rw [← p.width]; simpa [after] using overLift (s i) (Many.row i actual) m
  have o : b.originals.map (run (after s actual i)) = Many.row i ys.reverse := by
    rw [← p.recover]; simp [image]
  unfold Branch.goal
  rw [image,runApps,a,List.map_append,List.map_map]
  congr 2
  · simp only [Many.row,List.map_map]
    exact List.map_congr_left fun t h => congrFun (p.at_ (by simpa using cl t h) fun _ => .var) i
  · simp only [List.map_cons,List.map_nil,runIntro,List.map_reverse,o]
    simp [Many.row]

theorem scopeLength {key : String} {row : Row} {bits m b} (h : branchScope key row bits m = .ok b) :
    bits.length = row.fields.length ∧ UK2.grow key m {} row.fields bits = .ok b := by
  unfold branchScope at h
  rw [bindOK] at h
  obtain ⟨_,ok,k⟩ := h
  simp only at k
  split at k
  · rename_i g
    cases k
    simp only [Bool.and_eq_true,beq_iff_eq] at g
    exact ⟨g.1.1,ok⟩
  · contradiction

theorem Same.iota {key j b bits} {p : Routes} {m x : Tup ι} {bs ys : List (Tup ι)}
    (hx : Same x fun i => .intro key j (row i ys)) (arm : bs[j]? = some b) (route : p[j]? = some bits)
    (len : bits.length = ys.length) :
    Same (fold key p m bs x) fun i => apps (b i) (row i (feed (fold key p m bs) ys bits)) := by
  intro i
  show Join _ (bare i (apps (b i) _))
  rw [rowFeed,bareApps,bareInputs]
  simp only [bare] at hx ⊢
  refine ((hx i).map (fun t => .elim key p (.univ 0) ((row i bs).map (bare i)) t)
    fun h => .elim (.same _) (.same _) h).trans (Par.join ?_)
  simp only [bare]
  exact .iota (.same _) (.same _) (.same _) (by simp [arm]) route (by simpa using len)

variable [Inhabited ι] (good : M.Good)
include good

/-- Elimination of a public family maps related members to related results. -/
theorem eliminate {N key abs f p m bs P l} (F : FamilyOK M abs key f N) (no : abs key = false)
    (loc : ∀ row ∈ f.rows, LocalRow key row)
    (cl : ∀ s, run s (motiveTy key f l) = motiveTy key f l)
    (tm : Means M (image s (motiveTy key f l)) P) (hm : P (image s m))
    (arms : ∀ j row, f.rows[j]? = some row → ∃ b bits sc B, bs[j]? = some b ∧ p[j]? = some bits ∧
      branchScope key row bits m = .ok sc ∧ Means M (image s (sc.expected key j row m)) B ∧ B b)
    {ix x} (hx : M.data key ix x) :
    ∀ Q, Means M (fun i => apps (image s m i) (row i ix ++ [x i])) Q → Q (fold key p (image s m) bs x) := by
  have mot := fun ix x (a : M.index key ix) (b : M.data key ix x) => motiveAt good F tm cl hm a b
  rw [F.data no] at hx
  refine Data.induct (H := fun ix x => ∀ Q, Means M (fun i => apps (image s m i) (row i ix ++ [x i])) Q →
    Q (fold key p (image s m) bs x)) ?_ hx
  rintro ix x ⟨j,row,ys,tag,st,lands,fields⟩ Q q
  have mem := List.mem_of_getElem? tag
  have fields' : Fields (Small N) (Folded M key p (image s m) bs) (fun _ => .var) row.fields ys :=
    fields.mono fun _ _ h => ⟨by rw [F.data no]; exact h.1,h.2⟩
  obtain ⟨b,bits,sc,B,hb,hp,scope,tb,hb'⟩ := arms j row tag
  obtain ⟨len,g⟩ := scopeLength scope
  have R := Reached.grow (seen := []) (actual := []) F mot g (loc row mem).1 fields' (F.rows row mem)
    ⟨rfl,rfl,.nil⟩
  rw [List.append_nil] at R
  have a := R.typed
  rw [List.append_nil,List.reverse_reverse] at a
  obtain ⟨Q',q',n⟩ := a.apply good (k := .once) (sc.goal key j row m) (g := b) (P := B)
    (by simpa [tele,Branch.expected,List.foldr_reverse] using tb) hb'
  rw [List.append_nil] at R
  rw [R.goal (fun t h s => fields.length ▸ (loc row mem).2.1 s t h)] at q'
  refine q.saturated good (Same.iota st hb hp (len.trans fields.length.symm)).symm ?_
  cases q.agree good q' fun i => by
    simp only [bareApps,List.map_append,List.map_cons,List.map_nil]
    unfold apps; rw [List.foldl_append,List.foldl_append]
    have f := lands i
    simp only [bare] at f
    exact (Join.fam f _).app (st i)
  exact n
end

/-! ### The theorem -/

theorem Valid.bind {M : Model ι} {s : ι → Sub} {g a b x P} (v : Valid M s g) (h : Means M (image s a) P) (m : P x) :
    Valid M (Many.bind s x) (⟨b,a⟩::g) := by
  intro i c e
  cases i with
  | zero => cases e; exact ⟨P,.step (.eq fun i => by rw [Nat.zero_add,Many.bind,snocLift]) h,m⟩
  | succ i =>
    obtain ⟨Q,q,n⟩ := v i c e
    refine ⟨Q,.step (.eq fun k => ?_) q,n⟩
    rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (lift_add _ _ _).symm,Many.bind,snocLift]

omit [Sides ι] in
theorem imageEq (s : ι → Sub) (a : Expr) : image s a = fun i => run (s i) a := rfl

section
variable {M : Model ι} {abs : String → Bool} [Inhabited ι] (good : M.Good)
include good

omit good [Inhabited ι] in
theorem Same.run {a b : Expr} (h : Join a b) (s : ι → Sub) : Same (image s a) (image s b) :=
  .of fun i => h.runBoth (s i)

theorem fundamental {d g t a} (sig : Signature d) (ground : Grounded d M) (ad : Adequate d M abs)
    (j : Judges d g t a) (ok : avoids abs t = true) :
    ∀ s, Valid M s g → ∃ P, Means M (image s a) P ∧ P (image s t) := by
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => (∀ x ∈ xs, avoids abs x = true) → ∀ s, Valid M s g →
      Args (Means M) (after s (seen.map (image s))) bs (xs.map (image s)))
    (motive_3 := fun g key m cs _ => (∀ z ∈ cs, avoids abs z.2.2 = true) → ∀ s, Valid M s g →
      ∀ z ∈ cs, ∃ sc P, branchScope key z.1.1 z.2.1 m = .ok sc ∧
        Means M (image s (sc.expected key z.1.2 z.1.1 m)) P ∧ P (image s z.2.2)) with
  | var e =>
    intro s v
    obtain ⟨P,p,m⟩ := v _ _ e
    exact ⟨P,p,by simpa only [imageEq,runVar] using m⟩
  | global e n =>
    intro s _
    subst n
    obtain ⟨P,p,m⟩ := ground _ _ e
    exact ⟨P,.step (.eq fun i => sig.globals _ _ e _) p,by simpa only [imageEq,runGlobal] using m⟩
  | univ =>
    rename_i l
    intro s _
    simp only [imageEq,runUniv]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨_,.univ (Nat.lt_succ_self l)⟩⟩
  | pi _ _ l r =>
    rename_i i _ u j _ _ _
    simp only [avoids,Bool.and_eq_true] at ok
    intro s v
    obtain ⟨_,p,m⟩ := l ok.1 s v
    cases (p.ofUniv (k := i) (.eq fun _ => runUniv ..)).1
    obtain ⟨P,hP,up'⟩ := m.means
    refine ⟨_,.step (.eq fun _ => runUniv ..) (.univ trivial),levelIff.mpr ?_⟩
    simp only [imageEq,runPi]
    refine ⟨_,.pi (fun x Q => P x ∧ Interp M (Level M) (· < max i j) M.known
      (fun k => UK2.subst [x k] (run (up (s k)) u)) Q) (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
    intro x hx
    obtain ⟨_,q,m⟩ := r ok.2 _ (v.bind hP hx)
    cases (q.ofUniv (k := j) (.eq fun _ => runUniv ..)).1
    obtain ⟨Q,_,z⟩ := m.means
    exact ⟨Q,hx,by simpa only [snocUp] using z _ (Nat.le_max_right _ _)⟩
  | sigma _ _ l r =>
    rename_i i _ u j _ _ _
    simp only [avoids,Bool.and_eq_true] at ok
    intro s v
    obtain ⟨_,p,m⟩ := l ok.1 s v
    cases (p.ofUniv (k := i) (.eq fun _ => runUniv ..)).1
    obtain ⟨P,hP,up'⟩ := m.means
    refine ⟨_,.step (.eq fun _ => runUniv ..) (.univ trivial),levelIff.mpr ?_⟩
    simp only [imageEq,runSigma]
    refine ⟨_,.sigma (fun x Q => P x ∧ Interp M (Level M) (· < max i j) M.known
      (fun k => UK2.subst [x k] (run (up (s k)) u)) Q) (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
    intro x hx
    obtain ⟨_,q,m⟩ := r ok.2 _ (v.bind hP hx)
    cases (q.ofUniv (k := j) (.eq fun _ => runUniv ..)).1
    obtain ⟨Q,_,z⟩ := m.means
    exact ⟨Q,hx,by simpa only [snocUp] using z _ (Nat.le_max_right _ _)⟩
  | lam _ _ l r =>
    rename_i e u _ _ _
    simp only [avoids,Bool.and_eq_true] at ok
    intro s v
    obtain ⟨_,p,m⟩ := l ok.1 s v
    cases (p.ofUniv (.eq fun _ => runUniv ..)).1
    obtain ⟨P,hP,_⟩ := m.means
    simp only [imageEq,runPi,runLam]
    have body : ∀ x, P x → ∃ Q, Means M (fun k => UK2.subst [x k] (run (up (s k)) u)) Q ∧
        Q fun k => UK2.subst [x k] (run (up (s k)) e) := by
      intro x hx
      simpa only [snocUp] using r ok.2 _ (v.bind hP hx)
    refine ⟨_,.pi (fun x Q => P x ∧ Means M (fun k => UK2.subst [x k] (run (up (s k)) u)) Q) hP
      (fun x hx => (body x hx).imp fun _ h => ⟨hx,h.1⟩) fun _ _ h => h.2,?_⟩
    rintro x hx Q ⟨_,q⟩
    obtain ⟨Q',q',n⟩ := body x hx
    cases Interp.unique good q q'
    exact q.saturated good (.of fun i => (Par.join (.beta (.same _) (.same _))).symm) n
  | app _ w _ l r =>
    rename_i k b a e x _ _
    simp only [avoids,Bool.and_eq_true] at ok
    intro s v
    obtain ⟨P,p,m⟩ := l ok.1 s v
    obtain ⟨P',R,a',t,q,rfl⟩ := p.ofPi (k := k) (b := b) (a := image s a) (e := fun i => run (up (s i)) e)
      ((Same.run w.meaning s).trans (.eq fun i => runPi ..))
    cases r (by simpa using ok.2) s v with
    | cons x n _ =>
      cases Interp.unique good a' x
      obtain ⟨Q,hQ⟩ := t _ n
      exact ⟨Q,.step (.eq fun i => runSub ..) (q _ _ hQ),by simpa only [imageEq,runApp] using m _ n _ hQ⟩
  | pack _ w _ l r =>
    rename_i lv b c a e x y _ _
    simp only [avoids,Bool.and_eq_true] at ok
    intro s v
    obtain ⟨_,p,m⟩ := l ok.1.1 s v
    cases (p.ofUniv (k := lv) (.eq fun _ => runUniv ..)).1
    obtain ⟨P,hP,_⟩ := m.means
    refine ⟨P,hP,?_⟩
    obtain ⟨P',R,a',t,q,rfl⟩ := hP.ofSigma (k := b) (b := c) (a := image s a) (e := fun i => run (up (s i)) e)
      ((Same.run w.meaning s).trans (.eq fun i => runSigma ..))
    cases r (by simpa using And.intro ok.1.2 ok.2) s v with
    | cons x n rest =>
      cases rest with
      | cons y k _ =>
        cases Interp.unique good a' x
        refine ⟨_,_,_,.eq fun i => runPack ..,n,fun Q hQ => ?_⟩
        have second := q _ _ hQ
        simp only [snocUp] at second
        cases Interp.unique good y second
        exact k
  | split _ w _ _ l r z =>
    rename_i x ty b c a u m lv e _ _ _
    simp only [avoids,Bool.and_eq_true] at ok
    intro s v
    obtain ⟨P,p,hx⟩ := l ok.1.1 s v
    obtain ⟨_,q,n⟩ := r ok.1.2 _ (v.bind p hx)
    cases (q.ofUniv (k := lv) (.eq fun _ => runUniv ..)).1
    obtain ⟨Q,hQ,_⟩ := n.means
    have hQ' : Means M (image s (UK2.subst [x] m)) Q := .step (.eq fun i => by rw [image,runSub]; exact snocUp ..) hQ
    refine ⟨Q,hQ',?_⟩
    obtain ⟨P',R,ha,t,q,rfl⟩ := p.ofSigma (k := b) (b := c) (a := image s a) (e := fun i => run (up (s i)) u)
      ((Same.run w.meaning s).trans (.eq fun i => runSigma ..))
    obtain ⟨s',y,z',red,hy,hz⟩ := hx
    obtain ⟨R1,hR⟩ := t _ hy
    have second := q _ _ hR
    simp only [snocUp] at second
    obtain ⟨B,hB,n⟩ := z ok.2 _ ((v.bind ha hy).bind second (hz _ hR))
    have eB : Same (image (Many.bind (Many.bind s y) z') (exposePair ty m)) (image s (UK2.subst [x] m)) := by
      refine .trans (u := fun i => UK2.subst [.pack (run (s i) ty) (y i) (z' i)] (run (up (s i)) m)) (.eq fun i => ?_) ?_
      · simp only [← snocTwo,runExpose,unpack_expose]
      · refine .trans (open_ (.refl _) fun i => ?_) (.eq fun i => (runSub (s i) [x] m).symm)
        have := (red i).symm
        simpa only [bare] using this
    cases hB.agree good hQ' eB
    refine hQ'.saturated good (.symm (.trans (u := fun i => UK2.subst [z' i,y i] (run (up (up (s i))) e)) (fun i => ?_)
      (.eq fun i => snocTwo ..))) n
    simp only [runSplit,bare]
    have h := (red i).map (fun w => .split w (.univ 0) (bare i (run (up (up (s i))) e)))
      fun h => .split h (.same _) (.same _)
    refine h.trans (Par.join ?_)
    simp only [bare,bareSub,List.map_cons,List.map_nil]
    exact .pair (.same _) (.same _) (.same _)
  | fam found _ ih =>
    rename_i key f _ xs _
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    have h := ih (by simpa [avoids] using ok) s v
    have i := (h.move (n := 0) (seen := []) (fun _ => .var) (sig.indices _ _ found) rfl).lower good F.means F.tel
    refine ⟨_,.step (.eq fun _ => runUniv ..) (.univ trivial),levelIff.mpr ⟨_,.step (.eq fun k => ?_) (.fam F.known (F.index ▸ i))⟩⟩
    simp
  | intro found tag args ih =>
    rename_i key f j row g xs
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    have mem := List.mem_of_getElem? tag
    have loc := sig.rows _ _ found _ mem
    have h := (ih (by simpa [avoids] using ok) s v).move (n := 0) (seen := []) (fun _ => .var) loc.1 rfl
    obtain ⟨fields,i⟩ := F.fields good h (F.rows _ mem)
    have no : abs key = false := by
      cases e : abs key with
      | false => rfl
      | true => rw [F.empty e] at mem; cases mem
    have len : xs.length = row.fields.length := by simpa using fields.length
    refine ⟨_,.step (.eq fun k => ?_) (.fam trivial i),?_⟩
    · simp only [runFam,List.map_map]
      congr 1
      refine List.map_congr_left fun t m => ?_
      have cl : Closed row.fields.length t := fun s => loc.2.1 s t m
      simp only [Function.comp_apply,runOver]
      simpa [after,image,Function.comp_def,over] using cl.any (xs := (xs.map (run (s k))).reverse) (by simp [len]) (s k) .var
    · rw [F.data no] at fields ⊢
      exact .fold ⟨j,row,_,tag,.eq fun k => by simp,.refl _,fields⟩
  | elim found rl bl _ _ w _ l r z =>
    rename_i key f g m lv x ty ix p bs _ _ _
    simp only [avoids,Bool.and_eq_true,Bool.not_eq_true',List.all_map,List.all_eq_true,
      Function.comp_apply,id_eq] at ok
    intro s v
    obtain ⟨N,F⟩ := ad _ _ found
    obtain ⟨T,tm,hm⟩ := l ok.1.1.2 s v
    obtain ⟨P,px,hx⟩ := r ok.2 s v
    have view : Same (image s ty) fun i => .fam key (row i (ix.map (image s))) :=
      (Same.run w.meaning s).trans (.eq fun i => by simp)
    obtain ⟨rfl,_,ys,st,iy⟩ := px.ofFam good view
    have cs := z (fun z m => ok.1.2 _ (mem_zip_arm m)) s v
    have arms : ∀ j row, f.rows[j]? = some row → ∃ b bits sc B, (bs.map (image s))[j]? = some b ∧ p[j]? = some bits ∧
        branchScope key row bits m = .ok sc ∧ Means M (image s (sc.expected key j row m)) B ∧ B b := by
      intro j row tag
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp tag
      have hb := List.getElem?_eq_getElem (show j < bs.length by omega)
      have hp := List.getElem?_eq_getElem (show j < p.length by omega)
      obtain ⟨sc,B,scope,tb,n⟩ := cs ((row,j),p[j],bs[j]) (List.mem_of_getElem? (zipAt (i := j) (by simp [tag]) (zipAt hp hb)))
      exact ⟨_,_,sc,B,by rw [List.getElem?_map,hb]; rfl,hp,scope,tb,n⟩
    have e : M.data key (ix.map (image s)) = M.data key ys := good.stable st
    obtain ⟨Q,q⟩ := motiveAt good F tm (fun s => sig.motive _ _ found s _) hm iy (e ▸ hx)
    have q' : Means M (fun i => apps (image s m i) (row i (ix.map (image s)) ++ [image s x i])) Q := by
      refine .step (fun i => ?_) q
      simp only [bareApps,List.map_append,List.map_cons,List.map_nil]
      unfold apps; rw [List.foldl_append,List.foldl_append]
      have f := st i
      simp only [bare] at f
      exact (Join.fam f _).app (.refl _)
    refine ⟨Q,.step (.eq fun i => by simp [image,runApps,Function.comp_def]) q',?_⟩
    have done := eliminate good F ok.1.1.1 (sig.rows _ _ found) (fun s => sig.motive _ _ found s _) tm hm arms hx _ q'
    exact q'.saturated good (.eq fun i => by simp [fold]) done
  | conv _ c ih =>
    intro s v
    obtain ⟨P,p,m⟩ := ih ok s v
    exact ⟨P,.step (Same.run c.meaning s).symm p,m⟩
  | nil => intros; exact .nil
  | cons _ _ i k =>
    rename_i ok s v
    obtain ⟨P,p,m⟩ := i (ok _ (List.mem_cons_self ..)) s v
    refine .cons (.step (.eq fun k => ?_) p) m (k (fun x h => ok x (List.mem_cons_of_mem _ h)) s v)
    simp [image,runOver,after,row,Function.comp_def]
  | empty => rename_i h; cases h
  | branch scope _ _ i k =>
    rename_i ok s v z h
    cases h with
    | head =>
      obtain ⟨P,p,m⟩ := i (ok _ (List.mem_cons_self ..)) s v
      exact ⟨_,P,scope,p,m⟩
    | tail _ h => exact k (fun x h => ok x (List.mem_cons_of_mem _ h)) s v z h

theorem fundamentalArgs {d g seen bs xs} (sig : Signature d) (ground : Grounded d M) (ad : Adequate d M abs)
    (j : Inst d g seen bs xs) (ok : ∀ x ∈ xs, avoids abs x = true) (s : ι → Sub) (v : Valid M s g) :
    Args (Means M) (after s (seen.map (image s))) bs (xs.map (image s)) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a k =>
      obtain ⟨P,p,m⟩ := fundamental good sig ground ad a (ok _ (List.mem_cons_self ..)) s v
      refine .cons (.step (.eq fun k => ?_) p) m (ih k fun x h => ok x (List.mem_cons_of_mem _ h))
      simp [image,runOver,after,row,Function.comp_def]
end

/-! ### Every checked signature is covered -/

/-- No type of the declaration eliminates a hidden family. -/
def plain (abs : String → Bool) (f : Family) : Bool :=
  f.indices.all (avoids abs) && f.rows.all fun r => r.result.all (avoids abs) && r.fields.all fun
    | .stored b => avoids abs b.ty
    | .child _ ix => ix.all (avoids abs)

def Extends (M N : Model ι) := N.hidden = M.hidden ∧ ∀ k, N.known k →
  M.known k ∧ N.data k = M.data k ∧ N.index k = M.index k

theorem knownLookup {g : Given ι} {fs k} (h : (model g fs).known k) : fs.lookup k ≠ none := by
  induction fs with
  | nil => exact h.elim
  | cons z fs ih =>
    obtain ⟨key,b,f⟩ := z
    rw [List.lookup_cons]
    rcases h with rfl | h
    · simp
    · split
      · simp
      · exact ih h

theorem modelHidden (g : Given ι) (fs) : (model g fs).hidden = g.constant := by cases fs <;> rfl

section
variable {d : Env} {M N : Model ι} {abs : String → Bool} [Inhabited ι] (good : M.Good) (sig : Signature d)
  (ground : Grounded d M) (ad : Adequate d M abs) (same : M.known = N.known) (ext : Extends M N)
include good sig ground ad same ext

omit good sig ground ad same [Inhabited ι] in
theorem smallMeans {A P} (h : Small N A P) : Means M A P :=
  h.mono (fun _ e => e.elim) (fun k n => ⟨trivial,(ext.2 k n).2⟩) ext.1

theorem smallOf {g a} {s : ι → Sub} (j : Judges d g a (.univ 0)) (ok : avoids abs a = true) (v : Valid M s g) :
    ∃ Q, Small N (image s a) Q := by
  obtain ⟨_,p,m⟩ := fundamental good sig ground ad j ok _ v
  cases (p.ofUniv (.eq fun _ => runUniv ..)).1
  obtain ⟨Q,q⟩ := levelIff.mp m
  exact ⟨Q,q.mono (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun k h => ⟨same ▸ h,(ext.2 k (same ▸ h)).2.1.symm,(ext.2 k (same ▸ h)).2.2.symm⟩) ext.1.symm⟩

theorem telescopeOK {as g} {s : ι → Sub} (t : IndexTyped d g as) (ok : ∀ a ∈ as, avoids abs a = true)
    (v : Valid M s g) : TelOK (Small N) s (as.map Binder.index) := by
  induction as generalizing g s with
  | nil => trivial
  | cons a as ih =>
    exact ⟨smallOf good sig ground ad same ext t.1 (ok _ (List.mem_cons_self ..)) v,fun Q x q hx =>
      ih t.2 (fun x h => ok x (List.mem_cons_of_mem _ h)) (v.bind (smallMeans ext q) hx)⟩

theorem rowOK {key f} (ix : M.index key = Args (Small N) (fun _ => .var) (f.indices.map Binder.index))
    (tel0 : TelOK (Small N) (fun _ => .var) (f.indices.map Binder.index))
    (cl : ClosedTel 0 (f.indices.map Binder.index))
    {r fs g} {s : ι → Sub} (t : RowTyped d key f r g fs) (okR : r.all (avoids abs) = true)
    (ok : (fs.all fun | .stored b => avoids abs b.ty | .child _ ix => ix.all (avoids abs)) = true)
    (v : Valid M s g) : RowOK (Small N) (M.data key) (M.index key) r s fs := by
  have indices : ∀ {g zs} {s : ι → Sub}, Inst d g [] (f.indices.map Binder.index) zs →
      zs.all (avoids abs) = true → Valid M s g → M.index key (zs.map (image s)) := by
    intro g zs s j ok v
    have a := (fundamentalArgs good sig ground ad j (List.all_eq_true.mp ok) s v).move (n := 0) (seen := [])
      (fun _ => .var) cl rfl
    rw [ix]
    exact a.lower good (smallMeans ext) tel0
  induction fs generalizing g s with
  | nil => exact indices t okR v
  | cons x fs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    cases x with
    | stored b =>
      exact ⟨smallOf good sig ground ad same ext t.1 ok.1 v,fun Q x q hx =>
        ih t.2 ok.2 (v.bind (smallMeans ext q) hx)⟩
    | child m zs =>
      have i := indices t.1 ok.1 v
      exact ⟨i,fun x hx => ih t.2 ok.2 (v.bind (.step (.eq fun _ => by simp) (.fam trivial i)) hx)⟩
end

abbrev Given.hides (g : Given ι) (key : String) : Bool := (g.family key).isSome

/-- What is asked of the declarations: a hidden family has no constructors, and
no type takes a hidden value apart. -/
def Hides (g : Given ι) (fs : List (String × Bool × Family)) := ∀ key b f, (key,b,f) ∈ fs →
  plain g.hides f = true ∧ (g.hides key = true → f.rows = [])

theorem adequate [Inhabited ι] {g : Given ι} {fs : List (String × Bool × Family)} (reg : Registered fs)
    (sc : fs.all (fun x => familyScoped x.1 x.2.2) = true) (hid : Hides g fs) :
    ∀ {d : Env}, d.families = fs → ∀ {M : Model ι}, M.Good → Extends M (model g fs) → Adequate d M g.hides := by
  induction fs with
  | nil => intro d e M _ _ key f h; simp [family,e] at h
  | cons z fs ih =>
    obtain ⟨key,b,f⟩ := z
    obtain ⟨old,fresh,d₀,df,dg,idx,rows⟩ := reg
    simp only [List.all_cons,Bool.and_eq_true] at sc
    have hid' : Hides g fs := fun k b f m => hid k b f (List.mem_cons_of_mem _ m)
    intro d e M good ext
    have ne : ∀ k, (model g fs).known k → k ≠ key := by
      rintro k h rfl; exact knownLookup h fresh
    have older : Extends M (model g fs) := by
      refine ⟨(modelHidden g fs).trans ((modelHidden g _).symm.trans ext.1),fun k h => ?_⟩
      have := ext.2 k (.inr h)
      simpa [model,ne k h] using this
    intro k f' found
    by_cases eq : k = key
    · subst k
      have : f' = f := by
        simp [family,e,Pure.pure,Except.pure] at found; exact found.symm
      subst this
      obtain ⟨pl,none⟩ := hid key b f' (List.mem_cons_self ..)
      simp only [plain,Bool.and_eq_true,List.all_eq_true (l := f'.rows)] at pl
      have here := ext.2 key (.inl rfl)
      simp only [model,ite_true] at here
      obtain ⟨kn,data,index⟩ := here
      have cl : ClosedTel 0 (f'.indices.map Binder.index) := by
        have := sc.1; simp only [familyScoped,Bool.and_eq_true] at this; exact fixedTel this.1.2
      -- Universes over the older families only, contexts over all of them.
      let W : Model ι := {M with known := (model g fs).known}
      have wg : W.Good := ⟨good.data,good.stable,good.hidden,good.same⟩
      have we : Extends W (model g fs) := ⟨older.1,fun k h => ⟨h,(older.2 k h).2⟩⟩
      have closed0 : d₀.scoped = true := by simp [Env.scoped,dg,df,sc.2]
      have ad := ih old sc.2 hid' df wg we
      have gr : Grounded d₀ W := by intro a i m; simp [dg] at m
      have ok0 : ∀ s, Valid W s [] := fun _ _ _ h => by simp at h
      have t := telescopeOK (N := model g fs) wg (signature closed0) gr ad rfl we idx (List.all_eq_true.mp pl.1) (ok0 fun _ => .var)
      refine ⟨model g fs,older.2,older.1,kn,fun h => ?_,none,index.symm,t,fun row m => ?_⟩
      · rw [← data]
        cases e : g.family key with
        | none => rfl
        | some => simp [Given.hides,e] at h
      · have p := pl.2 row m
        exact rowOK (M := W) (N := model g fs) wg (signature closed0) gr ad rfl we index.symm t cl (rows row m) p.1 p.2 (ok0 _)
    · have l : family {d with families := fs} k = .ok f' := by
        rw [← found]
        have : (k == key) = false := by simpa using eq
        simp [family,e,List.lookup_cons,this]
      exact ih old sc.2 hid' (d := {d with families := fs}) rfl good older k f' l

/-- **Abstraction.** In a checked signature every closed term that never takes
a hidden value apart is related to itself, whatever the hidden types mean. -/
theorem abstraction [Inhabited ι] {g : Given ι} (gd : g.Good) {d closed t a} (ok : d.audit closed = .ok ())
    (hid : Hides g d.families) (ground : Grounded d (model g d.families)) (j : Judges d [] t a)
    (av : avoids g.hides t = true) :
    ∃ P, Means (model g d.families) (fun _ => a) P ∧ P fun _ => t := by
  have good := modelGood gd d.families
  have sc := Env.auditScoped ok
  obtain ⟨P,p,m⟩ := fundamental good (signature sc) ground
    (adequate (auditRegistered ok) ((Bool.and_eq_true _ _ |>.mp sc).2) hid rfl good ⟨rfl,fun _ h => ⟨h,rfl,rfl⟩⟩)
    j av (fun _ => .var) fun _ _ h => by simp at h
  simp only [imageEq,runVars] at p m
  exact ⟨P,p,m⟩

#print axioms abstraction
end UK3.Many
