import Yuta.Kernel.UK3.Families
import Yuta.Kernel.UK3.Reduction
import Yuta.Kernel.UK3.Spine

-- The dependent eliminator maps members of a family into the meaning of its
-- motive. Constructors, routes and branch contexts stay generic.
namespace UK3
open UK2 Expr

theorem Red.famInv {key xs u} (h : Red (.fam key xs) u) :
    ∃ l x x' r, xs = l ++ x::r ∧ u = .fam key (l ++ x'::r) ∧ Red x x' := by
  cases h with
  | fam h => exact ⟨_,_,_,_,rfl,rfl,h⟩

theorem SN.family {bs : List Expr} (h : ∀ b ∈ bs, SN b) (key : String) : SN (.fam key bs) := by
  induction bs with
  | nil =>
    refine .intro _ fun u r => ?_
    obtain ⟨_,_,_,_,e,_⟩ := r.famInv
    simp at e
  | cons b bs ih =>
    have hb := h b (List.mem_cons_self ..)
    have ht := ih fun _ m => h _ (List.mem_cons_of_mem _ m)
    clear h ih
    induction hb generalizing bs with
    | intro b hb ib =>
      generalize e : Expr.fam key bs = t at ht
      induction ht generalizing bs with
      | intro t ht it =>
        subst e
        refine .intro _ fun u r => ?_
        obtain ⟨l,x,x',w,e,rfl,k⟩ := r.famInv
        cases l with
        | nil =>
          simp only [List.nil_append,List.cons.injEq] at e
          obtain ⟨rfl,rfl⟩ := e
          exact ib _ k _ (.intro _ ht)
        | cons y l =>
          simp only [List.cons_append,List.cons.injEq] at e
          obtain ⟨rfl,rfl⟩ := e
          exact it _ (.fam k) _ rfl

theorem Candidate.elim {P : Pred} (c : Candidate P) {key : String} {p : Routes} {m t : Expr}
    {bs : List Expr} (sm : SN m) (sb : SN (.fam "" bs)) (st : SN t)
    (h : ∀ j ys b bits, Reds t (.intro key j ys) → bs[j]? = some b → p[j]? = some bits →
      bits.length = ys.length → P (apps b (inputs key p m bs ys bits))) :
    P (.elim key p m bs t) := by
  induction sm generalizing bs t with
  | intro m hm im =>
    generalize e : Expr.fam "" bs = w at sb
    induction sb generalizing bs t with
    | intro w hw iw =>
      subst e
      induction st with
      | intro t ht it =>
        refine c.expand rfl fun u r => ?_
        cases r with
        | iota a b l => exact h _ _ _ _ .refl a b l
        | elimM r =>
          refine im _ r (.intro _ hw) (.intro _ ht) fun j ys b bits x y z l => ?_
          exact c.many (h j ys b bits x y z l)
            ((Par.same b).spine (Pars.args r.par (.same _) (.same _) _ _ _)).reds
        | elimX r => exact it _ r fun j ys b bits x => h j ys b bits (.cons r x)
        | elimB r =>
          rename_i l w
          refine iw _ (.fam r) (.intro _ ht) (fun j ys v bits x y z len => ?_) rfl
          have q := Pars.at r.par l w
          obtain ⟨v₀,y₀⟩ := q.source y
          obtain ⟨_,y₁,z₁⟩ := q.get y₀
          cases y.symm.trans y₁
          exact c.many (h j ys _ bits x y₀ z len)
            (z₁.spine (Pars.args (.same _) q (.same _) _ _ _)).reds

section
variable {M : Model} (good : M.Good)
include good

omit good in
theorem Args.append {I seen bs xs cs ys} (a : Args I seen bs xs)
    (b : Args I (xs.reverse ++ seen) cs ys) : Args I seen (bs ++ cs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons p q _ ih => exact .cons p q (ih (by simpa using b))

def tele (k : YutaUsage.Calls) (bs : Ctx) (a : Expr) :=
  bs.foldr (fun b t => Expr.pi k b.mode b.ty t) a

-- Applying a member of an iterated function type to a good argument list.
theorem Args.apply {k seen bs xs} (h : Args (Means M) seen bs xs) (a : Expr) {f P}
    (t : Means M (UK2.subst seen (tele k bs a)) P) (m : P f) :
    ∃ Q, Means M (UK2.subst (xs.reverse ++ seen) a) Q ∧ Q (apps f xs) := by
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
theorem indexVars (xs : List Expr) (n : Nat) (h : xs.length = n) :
    ((List.range n).reverse.map Expr.var).map (UK2.subst xs.reverse) = xs := by
  subst h
  apply List.ext_getElem?
  intro i
  by_cases l : i < xs.length
  · simp only [List.map_map,List.getElem?_map]
    rw [List.getElem?_reverse (by simpa using l),List.length_range,
      List.getElem?_range (by omega)]
    simp only [Option.map_some,Function.comp_apply,← runPlug,runVar,plug]
    rw [List.getElem?_reverse (by omega)]
    rw [show xs.length - 1 - (xs.length - 1 - i) = i by omega,List.getElem?_eq_getElem l]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

omit good in
theorem Args.length {I seen bs xs} (h : Args I seen bs xs) : xs.length = bs.length := by
  induction h <;> simp_all

omit good in
theorem Args.map {I J : Expr → Pred → Prop} {seen bs xs} (h : Args I seen bs xs)
    (w : ∀ A P, I A P → J A P) : Args J seen bs xs := by
  induction h with
  | nil => exact .nil
  | cons a b _ ih => exact .cons (w _ _ a) b ih

-- The motive yields a type at every good index and member.
theorem motiveAt {N key f m P l} (h : FamilyOK M key f N) (t : Means M (motiveTy key f l) P) (hm : P m)
    {ix x} (hi : M.index key ix) (hx : M.data key ix x) :
    ∃ Q, Means M (apps m (ix ++ [x])) Q := by
  have a : Args (Means M) [] (f.indices.map Binder.index) ix :=
    Args.map (h.index ▸ hi) fun _ _ s => h.means s
  have e : motiveTy key f l = tele .many (f.indices.map Binder.index)
      (.pi .many .index (.fam key ((List.range f.indices.length).reverse.map Expr.var)) (.univ l)) := by
    simp [motiveTy,tele,List.foldr_map,Binder.index]
  rw [e] at t
  obtain ⟨Q,q,n⟩ := a.apply good _ (by rw [runEmpty]; exact t) hm
  rw [List.append_nil,← runPlug,runPi,runFam,runUniv,runPlug,
    indexVars ix _ (by simpa using a.length)] at q
  obtain ⟨P',R,a',t',r,rfl⟩ := q.ofPi
  cases (a'.ofFam good).1
  obtain ⟨Q',rq⟩ := t' _ hx
  have u := r _ _ rq
  rw [← runPlug,runUniv] at u
  cases u.ofUniv.1
  obtain ⟨_,Z,z,_⟩ := Level.means (n _ hx _ rq)
  exact ⟨Z,by rw [apps,List.foldl_append]; exact z⟩

structure Reached (M : Model) (s : Branch) (seen actual : List Expr) : Prop where
  width : actual.length = s.ctx.length
  recover : s.originals.map (UK2.subst actual) = seen
  typed : Args (Means M) [] s.ctx.reverse actual.reverse

omit good in
theorem Reached.arg {s seen actual} (p : Reached M s seen actual) {b : Binder}
    (closed : Scoped seen.length b.ty) :
    UK2.subst actual (s.arg b).ty = UK2.subst seen b.ty := by
  simp only [Branch.arg,compose,p.recover]
  exact closed _ _ rfl

omit good in
theorem Reached.more {s seen actual} (p : Reached M s seen actual) {added : Ctx} {extra : List Expr}
    (x : Expr) (ms : List YutaUsage.Mode) (width : extra.length = added.length)
    (pos : UK2.subst (extra ++ actual) (.var (extra.length-1)) = x)
    (args : Args (Means M) actual added.reverse extra.reverse) :
    Reached M (s.push added ms) (x::seen) (extra ++ actual) := by
  refine ⟨by simp [Branch.push,width,p.width],?_,?_⟩
  · simp only [Branch.push,List.map_cons,← width,pos,List.map_map,List.cons.injEq,true_and]
    rw [← p.recover]
    exact List.map_congr_left fun t _ => dropPrefix extra actual t
  · simp only [Branch.push,List.reverse_append]
    refine Args.append p.typed ?_
    simpa using args

omit good in
theorem Reached.ihType {s seen actual} (p : Reached M s seen actual) (key : String) (m x : Expr)
    (ix : List Expr) (closed : Scoped seen.length (.fam key ix)) :
    UK2.subst (x::actual) (s.ih m ix) = apps m (ix.map (UK2.subst seen) ++ [x]) := by
  have eq := p.arg (b := ⟨lin,.fam key ix⟩) closed
  have inner : (ix.map (UK2.subst s.originals)).map (UK2.subst actual) =
      ix.map (UK2.subst seen) := by
    simp only [Branch.arg,UK2.subst,mapVars,Expr.fam.injEq,true_and] at eq
    exact eq
  have c : UK2.subst (x::actual) (lift (s.ctx.length+1) m) = m := by
    rw [← p.width]
    exact (cancel (x::actual) 0 m).trans (lift_zero m)
  have a : (ix.map (fun z => lift 1 (UK2.subst s.originals z))).map
      (UK2.subst (x::actual)) = ix.map (UK2.subst seen) := by
    rw [← inner,List.map_map,List.map_map]
    exact List.map_congr_left fun t _ => dropPrefix [x] actual _
  unfold Branch.ih
  rw [← runPlug,runApps,runPlug,c,List.map_append,a,List.map_cons,List.map_nil]
  simp [UK2.subst,mapVars,lift_zero]

-- What is known of a child while its parent is eliminated.
def Folded (M : Model) (key : String) (p : Routes) (m : Expr) (bs : List Expr)
    (ix : List Expr) : Pred := fun x =>
  M.data key ix x ∧ ∀ Q, Means M (apps m (ix ++ [x])) Q → Q (.elim key p m bs x)

omit good in
theorem Reached.grow {N key f p m bs} (F : FamilyOK M key f N)
    (mot : ∀ ix x, M.index key ix → M.data key ix x → ∃ Q, Means M (apps m (ix ++ [x])) Q)
    {fs r bits s out seen actual xs} (scope : UK2.grow key m s fs bits = .ok out)
    (closed : LocalFields key seen.length fs)
    (a : Fields (Small N) (Folded M key p m bs) seen fs xs)
    (t : RowOK (Small N) (M.data key) (M.index key) r seen fs) (pre : Reached M s seen actual) :
    Reached M out (xs.reverse ++ seen) ((inputs key p m bs xs bits).reverse ++ actual) := by
  induction a generalizing s actual bits with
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
        have next := pre.more (added := [s.arg (Field.binding key (.stored b))]) (extra := [x]) x []
          rfl (by simp [UK2.subst,mapVars,lift_zero]) (.cons (e.symm ▸ F.means q) hx .nil)
        simpa [inputs,List.append_assoc] using ih scope closed.2 (t.2 _ _ q hx) next
  | @child seen c ix x fs xs hx _ ih =>
    rw [LocalFields] at closed
    have e := pre.arg (b := Field.binding key (.child c ix)) closed.1
    have fam : Means M (UK2.subst seen (Field.binding key (.child c ix)).ty)
        (M.data key (ix.map (UK2.subst seen))) := by
      simp only [Field.binding,UK2.subst,mapVars]
      exact .fam trivial t.1
    have first := e.symm ▸ fam
    cases bits with
    | nil => simp [UK2.grow,throw] at scope
    | cons down rs =>
      cases down with
      | false =>
        rw [UK2.grow] at scope
        have next := pre.more (added := [s.arg (Field.binding key (.child c ix))]) (extra := [x]) x []
          rfl (by simp [UK2.subst,mapVars,lift_zero]) (.cons first hx.1 .nil)
        simpa [inputs,List.append_assoc] using ih scope closed.2 (t.2 _ hx.1) next
      | true =>
        rw [UK2.grow] at scope
        obtain ⟨Q,q⟩ := mot _ _ t.1 hx.1
        have hyp : Means M (UK2.subst (x::actual) (s.ih m ix)) Q := by
          rw [pre.ihType key m x ix closed.1]; exact q
        have next := pre.more (added := (s.arg ⟨c,.fam key ix⟩).descend (s.ih m ix))
          (extra := [.elim key p m bs x,x]) x [c] rfl (by simp [UK2.subst,mapVars,lift_zero])
          (.cons first hx.1 (.cons hyp (hx.2 _ q) .nil))
        simpa [inputs,List.append_assoc] using ih scope closed.2 (t.2 _ hx.1) next

structure Arms (M : Model) (key : String) (f : Family) (p : Routes) (m : Expr)
    (bs : List Expr) : Prop where
  strong : ∀ b ∈ bs, SN b
  typed : ∀ j row b bits, f.rows[j]? = some row → bs[j]? = some b → p[j]? = some bits →
    ∃ s P, branchScope key row bits m = .ok s ∧ Means M (s.expected key j row m) P ∧ P b

theorem eliminate {N key f p m bs P l} (F : FamilyOK M key f N)
    (scopes : ∀ row ∈ f.rows, LocalFields key 0 row.fields ∧ rowClosed row = true)
    (tm : Means M (motiveTy key f l) P) (hm : P m) (arms : Arms M key f p m bs)
    {ix x} (hx : M.data key ix x) :
    ∀ Q, Means M (apps m (ix ++ [x])) Q → Q (.elim key p m bs x) := by
  have mot := fun ix x (a : M.index key ix) (b : M.data key ix x) => motiveAt good F tm hm a b
  rw [F.data] at hx
  refine Data.induct (H := fun ix x => ∀ Q, Means M (apps m (ix ++ [x])) Q → Q (.elim key p m bs x))
    ?_ hx
  intro ix x h Q q
  refine (q.candidate good).elim ((tm.candidate good).strong hm) (.family arms.strong _) h.1 ?_
  intro j ys b bits r hb hp len
  obtain ⟨row,tag,lands,fields⟩ := h.2 j ys r
  have mem := List.mem_of_getElem? tag
  have fields' : Fields (Small N) (Folded M key p m bs) [] row.fields ys :=
    fields.mono fun _ _ h => ⟨by rw [F.data]; exact h.1,h.2⟩
  obtain ⟨s,B,scope,tb,hb'⟩ := arms.typed j row b bits tag hb hp
  obtain ⟨loc,closed⟩ := scopes row mem
  have g : UK2.grow key m {} row.fields bits = .ok s := by
    unfold branchScope at scope
    rw [bindOK] at scope
    obtain ⟨_,ok,k⟩ := scope
    simp only at k
    split at k
    · cases k; exact ok
    · contradiction
  have a := (Reached.grow F mot (seen := []) (actual := []) g loc fields' (F.rows row mem) ⟨rfl,rfl,.nil⟩).typed
  rw [List.append_nil,List.reverse_reverse] at a
  obtain ⟨Q',q',n⟩ := a.apply good (k := .once) (s.goal key j row m) (f := b) (P := B) (by
    rw [runEmpty]
    simpa [tele,Branch.expected,List.foldr_reverse] using tb) hb'
  rw [List.append_nil,branchResult scope closed p j bs ys fields.length] at q'
  have e : Join (apps m (ix ++ [x])) (apps m (row.result.map (UK2.subst ys.reverse) ++ [.intro key j ys])) := by
    unfold apps; rw [List.foldl_append,List.foldl_append]
    exact (Join.fam lands m).app r.star.join
  cases q.agree good q' e
  exact n
end
end UK3
