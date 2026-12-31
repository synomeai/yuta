import Yuta.Kernel.Relation
import Yuta.Kernel.ColumnCheck

/-! Elimination maps related members of a family to related results. A motive
and a branch start with binders for the parameters that nobody uses, so what
is known here is known of the part below them. -/
namespace Yuta.Admission.Many
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Typing (Decl Meet self)

/-! ### Closed terms -/

/-- A term with `n` free variables. -/
def Closed (n : Nat) (t : Expr) := ∀ s, run (raises s n) t = t
def ClosedTel (n : Nat) (bs : Ctx) := ∀ s, tel (raises s n) bs = bs

theorem Closed.over {xs : List Expr} {n t} (h : Closed n t) (len : xs.length = n) (s : Sub) :
    run (Many.over s xs) t = Yuta.Term.subst xs t := by subst len; rw [← overRaise,h]
theorem Closed.any {xs : List Expr} {n t} (h : Closed n t) (len : xs.length = n) (s r : Sub) :
    run (Many.over s xs) t = run (Many.over r xs) t := (h.over len s).trans (h.over len r).symm

theorem ClosedTel.cons {n b bs} (h : ClosedTel n (b::bs)) : Closed n b.ty ∧ ClosedTel (n+1) bs := by
  have g := fun s => List.cons.inj (h s)
  exact ⟨fun s => congrArg Binder.ty (g s).1,fun s => (g s).2⟩

theorem Closed.fam {n key ix} (h : Closed n (.fam key ix)) : ∀ a ∈ ix, Closed n a := by
  intro a m s
  have e := h s
  rw [runFam] at e
  exact List.map_inj_left.mp ((Expr.fam.inj e).2.trans (List.map_id ix).symm) a m

variable {ι : Type} [Conv]
theorem imageAny {t : Expr} {xs : List (Tup ι)} {n} (h : Closed n t) (len : xs.length = n) (s r : Env ι) :
    image (after s xs) t = image (after r xs) t := funext fun i => h.any (by simpa using len) (s i) (r i)

/-! ### Binders that nobody uses -/

/-- `t` is `b` under `n` unused binders. -/
inductive Under : Nat → Expr → Expr → Prop where
  | bare : Under 0 t t
  | under : Under n t b → Under (n+1) (.lam k c a (lift 1 t)) b

theorem Under.of {n t} (h : Yuta.Typing.Idle n t) : ∃ b, Under n t b := by
  induction h with
  | zero => exact ⟨_,.bare⟩
  | succ _ ih => obtain ⟨b,w⟩ := ih; exact ⟨b,.under w⟩

theorem Under.star {n t b} (w : Under n t b) : ∀ xs, xs.length = n → ∀ ys, Star (apps t (xs ++ ys)) (apps b ys) := by
  induction w with
  | bare => intro xs l ys; cases xs with | nil => exact .refl | cons => simp at l
  | @under n t b k c a _ ih =>
    intro xs l ys
    cases xs with
    | nil => simp at l
    | cons x xs =>
      have one : Par (.app (.lam k c a (lift 1 t)) x) (Yuta.Term.subst [x] (lift 1 t)) := .beta (.same _) (.same x)
      rw [Yuta.Typing.dropOne] at one
      exact .cons (one.spine (.same (xs ++ ys))) (ih xs (by simpa using l) ys)

theorem Under.run {n t b} (w : Under n t b) (s : Sub) : Under n (Yuta.Metatheory.run s t) (Yuta.Metatheory.run s b) := by
  induction w with
  | bare => exact .bare
  | under _ ih => rw [runLam,show ∀ t, Yuta.Metatheory.run (up s) (lift 1 t) = lift 1 (Yuta.Metatheory.run s t) from runLift s 1]; exact .under ih

/-! ### Applying related functions -/

theorem Meets.length [Inhabited ι] {xs ys : List (Tup ι)} (h : Meets xs ys) : xs.length = ys.length := h.size

section
variable [Inhabited ι] {T : Yuta.Typing.Table} {G H : Reading ι} (good : Given H)
include good

theorem Args.apply {k} {s : Env ι} {bs xs} (h : Args (Means T G H) s bs xs) (a : Expr) {g : Tup ι} {P}
    (t : Means T G H (image s (tele k bs a)) P) (m : P g) :
    ∃ Q, Means T G H (image (after s xs.reverse) a) Q ∧ Q (fun i => apps (g i) (row i xs)) := by
  induction h generalizing g P with
  | nil => exact ⟨P,t,m⟩
  | @cons s b Q x bs xs p q _ ih =>
    obtain ⟨P',R,a',t',r,rfl⟩ := t.ofPi good (k := k) (b := b.mode) (a := image s b.ty) (e := fun i => run (up (s i)) (tele k bs a))
      (.eq fun i => by simp only [image,tele,List.foldr_cons,runPi])
    cases Interp.unique good a' p
    obtain ⟨Q',rq⟩ := t' _ q
    have next := r _ _ rq
    simp only [Compute.beta] at next
    rw [List.reverse_cons,after_append]
    exact ih next (m _ q _ rq)

theorem meansTame : Tame (Means T G H) :=
  ⟨fun h j => .step j.symm h,fun h k => h.unique good k,fun h => h.closed good⟩
end

/-- `fun i => t i x₁ … xₙ x`. -/
abbrev applied (m : Tup ι) (ix : List (Tup ι)) (x : Tup ι) : Tup ι := fun i => apps (m i) (row i ix ++ [x i])

theorem applied_same {m : Tup ι} {ix iy : List (Tup ι)} {x y : Tup ι} (h : Meets ix iy) (p : Same x y) : Same (applied m ix x) (applied m iy y) := fun i => by
  simp only [applied,eraseApps,List.map_append,List.map_cons,List.map_nil]
  exact Conv.apps (Conv.refl _) ((h i).append (.cons (p i) .nil))

section
variable [Inhabited ι] {T : Yuta.Typing.Table} {G H I : Reading ι} (good : Given H) (low : ∀ A P, G A P → H A P) {key : String} {f : Decl} {ps qs : List (Tup ι)}
  (found : T.find key = some f) (ne : key ≠ self) (tame : Tame I) (sub : ∀ A P, I A P → Means T G H A P)
  (F : Frame f.params I key f.shape ps) (near : Meets ps qs)
include good low found ne tame sub F near

/-- The motive yields a type at every related index and member. -/
theorem motiveAt {m m₀ : Tup ι} {P l} (w : ∀ i, Under f.params (m i) (m₀ i)) (le : f.params ≤ f.shape.indices.length)
    (tm : Means T G H (image (after base qs.reverse) (Yuta.Typing.motiveTy key f l)) P) (hm : P m₀)
    {ix x} (hi : Fine f.params I f.shape ps ix) (hx : Data f.params I key f.shape ix x) :
    ∃ Q, Means T G H (applied m ix x) Q := by
  have lp : (ix.take f.params).length = f.params := hi.1.length.trans F.1
  have lq : qs.length = f.params := near.length.symm.trans F.1
  have a : Args (Means T G H) (after base qs.reverse) ((f.shape.indices.drop f.params).map Binder.index) (ix.drop f.params) :=
    Args.move (meansTame good) (hi.2.map sub) (near.reverse.near _)
  rw [Yuta.Typing.motiveTele] at tm
  obtain ⟨Q,q,n⟩ := Args.apply good a _ tm hm
  have width : (qs ++ ix.drop f.params).length = f.shape.indices.length := by
    have := a.length
    simp at this ⊢
    omega
  rw [← after_append,← List.reverse_append] at q
  obtain ⟨P',R,a',t',r,rfl⟩ := q.ofPi good (k := .many) (b := .index) (a := fun i => .fam key (row i (qs ++ ix.drop f.params))) (e := fun _ => .univ l)
    (.eq fun i => by
      have := indexVars (row i (qs ++ ix.drop f.params)) f.shape.indices.length (by simpa using width)
      rw [← List.map_reverse] at this
      simp only [image,after,runPi,runFam,runUniv,overPlug,runPlug,this])
  have here : Means T G H (fun i => .fam key (row i ix)) _ := .fam I found ne tame sub ⟨ps,F,hi⟩
  have j : Meets ix (qs ++ ix.drop f.params) := by
    have := (hi.1.trans near).append (.refl (ix.drop f.params))
    rwa [List.take_append_drop] at this
  cases here.agree good a' (j.fam key)
  obtain ⟨Q',rq⟩ := t' _ hx
  cases ((r _ _ rq).ofUniv good (k := l) (.eq fun i => by rw [← runPlug,runUniv])).1
  obtain ⟨Z,z,_⟩ := Level.means low (n _ hx _ rq)
  refine ⟨Z,.step (Same.of fun i => ?_) z⟩
  have := (w i).star (row i (ix.take f.params)) (by simpa using lp) (row i (ix.drop f.params) ++ [x i])
  rw [← List.append_assoc,show row i (ix.take f.params) ++ row i (ix.drop f.params) = row i ix by simp [row]] at this
  simpa [applied,apps] using this.join

/-- The arguments of a branch: the fields, and the result at each recursive one. -/
def feed (r : Tup ι → Tup ι) : List (Tup ι) → List Bool → List (Tup ι)
  | x::xs,down::bits => (if down then [x,r x] else [x]) ++ feed r xs bits
  | _,_ => []

abbrev fold (key : String) (p : Routes) (m : Tup ι) (bs : List (Tup ι)) (x : Tup ι) : Tup ι :=
  fun i => .elim key p (m i) (row i bs) (x i)

omit [Inhabited ι] good low found ne tame sub F near in
theorem rowFeed {p m} {bs : List (Tup ι)} {xs bits} (i : ι) :
    row i (feed (fold key p m bs) xs bits) = inputs key p (m i) (row i bs) (row i xs) bits := by
  induction xs generalizing bits with
  | nil => simp [feed,inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [feed,inputs]
    | cons down bits => unfold inputs at ih ⊢; cases down <;> simp [feed,ih]

/-- The arguments `actual` of a branch agree with the fields `past`. The branch
stands in a context that `s` gives values to. -/
structure Reached (T : Yuta.Typing.Table) (G H : Reading ι) (s : Env ι) (b : Branch) (past actual : List (Tup ι)) : Prop where
  width : actual.length = b.ctx.length
  recover : b.originals.map (image (after s actual)) = past
  typed : Args (Means T G H) s b.ctx.reverse actual.reverse

section
omit [Inhabited ι] good low found ne tame sub F near
variable {s : Env ι} {b : Branch} {past actual : List (Tup ι)}

theorem Reached.at_ (p : Reached T G H s b past actual) {a : Expr} (cl : Closed past.length a) (r : Env ι) :
    image (after s actual) (Yuta.Term.subst b.originals a) = image (after r past) a := by
  funext i
  have e : b.originals.map (run (after s actual i)) = row i past := by rw [← p.recover]; simp [row,image]
  rw [image,runOver,e]
  exact cl.any (by simp) _ _

theorem Reached.more (p : Reached T G H s b past actual) {added : Ctx} {extra : List (Tup ι)}
    (x : Tup ι) (ms : List YutaUsage.Mode) (width : extra.length = added.length)
    (pos : image (after s (extra ++ actual)) (.var (added.length-1)) = x)
    (args : Args (Means T G H) (after s actual) added.reverse extra.reverse) :
    Reached T G H s (b.push added ms) (x::past) (extra ++ actual) := by
  refine ⟨by simp [Branch.push,width,p.width],?_,?_⟩
  · simp only [Branch.push,List.map_cons,pos,List.map_map,List.cons.injEq,true_and]
    rw [← p.recover]
    refine List.map_congr_left fun t _ => funext fun i => ?_
    rw [after_append,← width]
    simpa [image,after] using overLift (after s actual i) (row i extra) t
  · simp only [Branch.push,List.reverse_append]
    refine Args.append p.typed ?_
    simpa using args

theorem Reached.ihType (p : Reached T G H s b past actual) (r : Env ι) (m : Expr) (x : Tup ι) {ix : List Expr}
    (cl : ∀ a ∈ ix, Closed past.length a) :
    image (bind (after s actual) x) (b.ih m ix) = applied (image s m) (ix.map (image (after r past))) x := by
  funext i
  have a : run (bind (after s actual) x i) (lift (b.ctx.length+1) m) = run (s i) m := by
    rw [← p.width]
    simpa [bind,after,over] using overLift (s i) (row i (x::actual)) m
  unfold Branch.ih
  rw [image,runApps,a,List.map_append,List.map_map]
  simp only [applied]
  congr 2
  · simp only [row,List.map_map]
    refine List.map_congr_left fun t h => ?_
    simp only [Function.comp_apply,bind,snocLift]
    exact congrFun (p.at_ (cl t h) r) i
  · simp [bind,Yuta.Metatheory.Sub.put,runVar]
end

/-- What is known of a child while its parent is eliminated. -/
def Folded (T : Yuta.Typing.Table) (G H : Reading ι) (n : Nat) (I : Reading ι) (key : String) (f : Family) (ps : List (Tup ι)) (p : Routes)
    (m : Tup ι) (bs : List (Tup ι)) (ix : List (Tup ι)) : Rel ι := fun x => Data n I key f ix x ∧
  (Meets (ix.take n) ps → ∀ Q, Means T G H (applied m ix x) Q → Q (fold key p m bs x))

omit good low near [Inhabited ι] in
/-- `r` has the values the meaning speaks of, `past` those that the branch was typed with. -/
theorem Reached.grow {p m bs} {s : Env ι}
    (mot : ∀ ix x, Fine f.params I f.shape ps ix → Data f.params I key f.shape ix x → ∃ Q, Means T G H (applied (image s m) ix x) Q)
    {fs res bits out xs} {b : Branch} {r : Env ι} {past actual : List (Tup ι)} (scope : Yuta.Term.grow key m b fs bits = .ok out)
    (closed : ClosedTel past.length (fs.map (Field.binding key))) (j : Near r (after base past))
    (a : Fields I (Folded T G H f.params I key f.shape ps p (image s m) bs) r fs xs)
    (t : RowOK I (Data f.params I key f.shape) (Fine f.params I f.shape ps) res r fs) (pre : Reached T G H s b past actual) :
    Reached T G H s out (xs.reverse ++ past) ((feed (fold key p (image s m) bs) xs bits).reverse ++ actual) := by
  induction a generalizing b actual bits past with
  | nil =>
    cases bits with
    | nil => rw [Yuta.Term.grow] at scope; cases scope; exact pre
    | cons => simp [Yuta.Term.grow,throw] at scope
  | @stored r v Q x fs xs q hx _ ih =>
    have here := closed.cons
    have e := pre.at_ here.1 base
    cases bits with
    | nil => simp [Yuta.Term.grow,throw] at scope
    | cons down rs =>
      cases down with
      | true => rw [Yuta.Term.grow] at scope; contradiction
      | false =>
        rw [Yuta.Term.grow] at scope
        have next := pre.more (added := [b.arg (Field.binding key (.stored v))]) (extra := [x]) x []
          rfl (funext fun _ => runVar ..) (.cons (.step ((Same.eq fun i => congrFun e i).trans (j.inst v.ty).symm) (sub _ _ q)) hx .nil)
        simpa [feed,List.append_assoc] using ih (past := x::past) scope here.2 (j.bind x) (t.2 _ _ q hx) next
  | @child r c ix x fs xs hx _ ih =>
    have here := closed.cons
    have e := pre.at_ here.1 base
    have fam : Means T G H (image (after s actual) (Yuta.Term.subst b.originals (Field.binding key (.child c ix)).ty))
        (Data f.params I key f.shape (ix.map (image r))) := by
      refine .step ((Same.eq fun i => congrFun e i).trans (.trans (.eq fun i => ?_) ((j.symm.insts ix).fam key)))
        (Interp.fam I found ne tame sub ⟨ps,F,t.1⟩)
      simp [image,Field.binding]
    cases bits with
    | nil => simp [Yuta.Term.grow,throw] at scope
    | cons down rs =>
      cases down with
      | false =>
        rw [Yuta.Term.grow] at scope
        have next := pre.more (added := [b.arg (Field.binding key (.child c ix))]) (extra := [x]) x []
          rfl (funext fun _ => runVar ..) (.cons fam hx.1 .nil)
        simpa [feed,List.append_assoc] using ih (past := x::past) scope here.2 (j.bind x) (t.2 _ hx.1) next
      | true =>
        rw [Yuta.Term.grow] at scope
        obtain ⟨Q,q⟩ := mot _ _ t.1 hx.1
        have hyp : Means T G H (image (bind (after s actual) x) (b.ih m ix)) Q := by
          rw [pre.ihType base m x (Closed.fam here.1)]
          exact .step (applied_same (j.symm.insts ix) (.refl x)) q
        have next := pre.more (added := (b.arg ⟨c,.fam key ix⟩).descend (b.ih m ix))
          (extra := [fold key p (image s m) bs x,x]) x [c] rfl (funext fun _ => runVar ..)
          (.cons fam hx.1 (.cons hyp (hx.2 t.1.1 _ q) .nil))
        simpa [feed,List.append_assoc] using ih (past := x::past) scope here.2 (j.bind x) (t.2 _ hx.1) next

omit good low found ne tame sub F near [Inhabited ι] in
theorem Reached.goal {s : Env ι} {b : Branch} {actual ys : List (Tup ι)} (p : Reached T G H s b ys.reverse actual) {r : Row}
    (cl : ∀ a ∈ r.result, Closed ys.length a) (m : Expr) (key : String) (j : Nat) :
    image (after s actual) (b.goal key j r m) =
      applied (image s m) (r.result.map (image (after base ys.reverse))) (fun i => .intro key j (row i ys)) := by
  funext i
  have a : run (after s actual i) (lift b.ctx.length m) = run (s i) m := by
    rw [← p.width]; simpa [after] using overLift (s i) (row i actual) m
  have o : b.originals.map (run (after s actual i)) = row i ys.reverse := by rw [← p.recover]; simp [image]
  unfold Branch.goal
  rw [image,runApps,a,List.map_append,List.map_map]
  simp only [applied]
  congr 2
  · simp only [row,List.map_map]
    exact List.map_congr_left fun t h => congrFun (p.at_ (by simpa using cl t h) base) i
  · simp only [List.map_cons,List.map_nil,runIntro,List.map_reverse,o]
    simp [row]

omit good low found ne tame sub F near [Inhabited ι] in
theorem Same.iota {j b bits} {p : Routes} {m x : Tup ι} {bs ys : List (Tup ι)} (hx : Same x fun i => .intro key j (row i ys))
    (arm : bs[j]? = some b) (route : p[j]? = some bits) (len : bits.length = ys.length) :
    Same (fold key p m bs x) fun i => apps (b i) (inputs key p (m i) (row i bs) (row i ys) bits) := by
  intro i
  show Conv.eq _ (erase (apps (b i) _))
  rw [eraseApps,eraseInputs]
  simp only [erase] at hx ⊢
  refine Conv.trans (Conv.elim (hx i)) (Conv.of (Par.join ?_))
  simp only [erase]
  exact .iota (.same _) (.same _) (.same _) (by simp [arm]) route (by simpa using len)

omit low in
/-- Elimination maps related members to related results. -/
theorem eliminate {p m} {bs : List (Tup ι)} {s : Env ι} {ws : List Expr} (eq : qs = ws.map (image s))
    (mot : ∀ ix x, Fine f.params I f.shape ps ix → Data f.params I key f.shape ix x → ∃ Q, Means T G H (applied (image s m) ix x) Q)
    (le : f.params ≤ f.shape.indices.length)
    (arms : ∀ j row, f.shape.rows[j]? = some row → ∃ b b₀ bits sc B, bs[j]? = some b ∧ p[j]? = some bits ∧
      Yuta.Typing.branchScope f.params key ws row bits m = .ok sc ∧ Means T G H (image s (sc.expected key j row m)) B ∧ B b₀ ∧
        ∀ i, Under f.params (b i) (b₀ i))
    (kept : ∀ row ∈ f.shape.rows, Yuta.Typing.Kept f.params f.shape row)
    (scopes : ∀ row ∈ f.shape.rows, ClosedTel f.params ((row.fields.drop f.params).map (Field.binding key)) ∧
      ∀ a ∈ row.result, Closed row.fields.length a)
    {ix x} (hx : Data f.params I key f.shape ix x) (at_ : Meets (ix.take f.params) ps) :
    ∀ Q, Means T G H (applied (image s m) ix x) Q → Q (fold key p (image s m) bs x) := by
  have lq : qs.length = f.params := near.length.symm.trans F.1
  refine Least.induct (H := fun ix x => Meets (ix.take f.params) ps → ∀ Q, Means T G H (applied (image s m) ix x) Q →
    Q (fold key p (image s m) bs x)) ?_ hx at_
  rintro ix x ⟨j,row,ys,tag,st,params,lands,fields⟩ at_ Q q
  have mem := List.mem_of_getElem? tag
  have params := params.trans at_
  have fields' : Fields I (Folded T G H f.params I key f.shape ps p (image s m) bs) (after base ps.reverse) (row.fields.drop f.params) (ys.drop f.params) := by
    refine Fields.move tame (fun u h => ⟨by rw [← dataStable u]; exact h.1,fun z Q q => ?_⟩) fields (params.reverse.near _)
    exact h.2 ((u.take _).trans z) Q (.step (applied_same u (.refl _)) q)
  obtain ⟨b,b₀,bits,sc,B,hb,hp,scope,tb,hb',w⟩ := arms j row tag
  obtain ⟨loc,closed⟩ := scopes row mem
  obtain ⟨b1,b2,g⟩ := Yuta.Typing.scopeOK scope
  have ln := (kept row mem).length le
  have lt : (ys.take f.params).length = f.params := by rw [params.length,F.1]
  have ly : f.params ≤ ys.length := by rw [List.length_take] at lt; omega
  have reach := Reached.grow found ne tame sub F mot (past := qs.reverse) (actual := []) g
    (by simpa [lq] using loc) (near.reverse.near _) fields' (F.2.2 row mem) ⟨rfl,by rw [eq,← List.map_reverse]; rfl,.nil⟩
  have a := reach.typed
  rw [List.append_nil,List.reverse_reverse] at a
  obtain ⟨Q',q',n⟩ := Args.apply good a (k := .once) (sc.goal key j row m) (g := b₀) (P := B)
    (by simpa [tele,Branch.expected,List.foldr_reverse] using tb) hb'
  rw [List.append_nil,← List.reverse_append] at reach
  have lz : (qs ++ ys.drop f.params).length = row.fields.length := by
    have := fields.length
    simp at this ⊢; omega
  rw [reach.goal (fun a h => lz ▸ closed a h)] at q'
  have whole : Meets ys (qs ++ ys.drop f.params) := by
    have := (params.trans near).append (.refl (ys.drop f.params))
    rwa [List.take_append_drop] at this
  refine q.closed good (t := fun i => apps (b₀ i) (Many.row i (feed (fold key p (image s m) bs) (ys.drop f.params) (bits.drop f.params))))
    ((Same.iota st hb hp ?_).trans (.of fun i => ?_)).symm ?_
  · have := lz; simp at this; omega
  · rw [← Yuta.Typing.inputsSkip key p _ _ _ (by simpa using ly) b1,rowFeed]
    have := (w i).star (Many.row i ys |>.take f.params) (by simp; omega)
      (inputs key p (image s m i) (Many.row i bs) ((Many.row i ys).drop f.params) (bits.drop f.params))
    simpa [apps,Many.row,List.map_drop] using this.join
  · cases q.agree good q' (applied_same (lands.trans ((whole.reverse.near _).insts _)) (st.trans (Meets.intro whole key j)))
    exact n
end
end Yuta.Admission.Many
