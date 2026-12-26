import research.OneContext.Declared

/-! Implementations of the hidden types may be exchanged. The variables of a
context get values on every side. A hidden type `X : Π … Type l` is a variable
that is left in place, and any relation may be given for it. -/
namespace OneContext.Many
open UK2 UK3 Expr
open Param (Table Decl Meet self Sig Types Insts Formed Declared)

variable {ι : Type}

/-! ### Values for a context -/

/-- The values of a side, with the hidden types left in place. -/
def behind (V : Hidden ι) (θ : Env ι) : Env ι := fun i j => if (V j).isSome then .var j else θ i j

theorem Hidden.Good.hides [Inhabited ι] {V : Hidden ι} (h : V.Good) : Hides V.reading := by
  refine ⟨h.given,?_⟩
  rintro _ _ B k ⟨n,D,xs,v,rfl,rfl⟩ j e
  have := j default
  simp only [eraseApps,erase] at this
  obtain ⟨_,a,b⟩ := this
  obtain ⟨ys,rfl,_⟩ := starVars a
  have := Canonical.Star.head b ((headErase _).trans (e default))
  induction ys using fromEnd with
  | nil => cases this
  | snoc => simp [apps,Canonical.head] at this

section
variable [Inhabited ι] {T : Table} {V : Hidden ι} (good : V.Good)
include good

/-- A hidden type is in the meaning of its kind, whatever relation is given. -/
theorem hiddenIn {n D} (v : V n = some D) {k l} : ∀ {bs : Ctx} {s : Env ι} {P} {xs : List (Tup ι)},
    Means T V.reading V.reading (image s (tele k bs (.univ l))) P → P fun i => apps (.var n) (row i xs) := by
  intro bs
  induction bs with
  | nil =>
    intro s P xs p
    cases (p.ofUniv good.given (k := l) (.eq fun _ => runUniv ..)).1
    exact levelIff.mpr ⟨_,.given ⟨n,D,xs,v,rfl,rfl⟩⟩
  | cons b bs ih =>
    intro s P xs p
    obtain ⟨P',R,_,_,r,rfl⟩ := p.ofPi good.given (k := k) (b := b.mode) (a := image s b.ty) (e := fun i => run (up (s i)) (tele k bs (.univ l)))
      (.eq fun i => by simp only [image,tele,List.foldr_cons,runPi])
    intro x _ Q q
    have next := r _ _ q
    rw [← bindOpen] at next
    simpa [apps] using ih (xs := xs ++ [x]) next

/-- What is asked of the values: a hidden type has a kind, and every other
value keeps the relations. Nothing else is asked of a hidden type. -/
def Keeps (T : Table) (V : Hidden ι) (θ : Env ι) (g : Ctx) := ∀ (j : Nat) (b : Binder), g[j]? = some b →
  ((V j).isSome = true → ∃ k bs l, b.ty = tele k bs (.univ l)) ∧
  (V j = none → ∀ P, Means T V.reading V.reading (image (behind V θ) (lift (j+1) b.ty)) P → P fun i => θ i j)

theorem Keeps.valid {d : Sig} (h : Declared d) (shut : d.holes = []) {θ : Env ι} {g} (w : Formed d g)
    (keep : Keeps d.fams V θ g) : Valid d.fams V.reading V.reading (behind V θ) g := by
  have ad := adequate good.hides h shut (T := d.fams) fun _ _ e => e
  suffices ∀ n, (∀ j b, g[j]? = some b → ((V (j+n)).isSome = true → ∃ k bs l, b.ty = tele k bs (.univ l)) ∧
      (V (j+n) = none → ∀ P, Means d.fams V.reading V.reading (image (fun i m => behind V θ i (m+n)) (lift (j+1) b.ty)) P → P fun i => θ i (j+n))) →
      Valid d.fams V.reading V.reading (fun i m => behind V θ i (m+n)) g from this 0 keep
  clear keep
  have under : ∀ n (t : Expr) , image (fun i m => behind V θ i (m+n)) (lift 1 t) = image (fun i m => behind V θ i (m+(n+1))) t := by
    intro n t
    funext i
    simp only [image]
    rw [← runShift,runRun]
    congr 1; funext m
    simp only [Function.comp_apply,runVar]
    congr 1; omega
  induction w with
  | nil => intro _ _ _ _ e; simp at e
  | @cons g l b w j ih =>
    intro n keep
    have older := ih (n+1) (fun m c e => by
      have := keep (m+1) c e
      rw [show m+1+n = m+(n+1) by omega,show lift (m+1+1) c.ty = lift 1 (lift (m+1) c.ty) from (lift_add _ _ _).symm,under] at this
      exact this)
    intro m c e
    cases m with
    | zero =>
      cases e
      obtain ⟨_,p,q⟩ := fundamental good.given good.given (fun _ _ h => h) (Regular.of h.ready shut) shut (θ := {}) (fun _ _ => runGlobal ..) ad
        _ _ (Nat.le_refl _) (SigMap.actId _) j w _ older
      simp only [imageEq,runUniv] at p
      obtain ⟨P,p,_⟩ := (level good.given p q).means (H := V.reading) (fun _ _ h => h)
      have p' : Means d.fams V.reading V.reading (image (fun i m => behind V θ i (m+n)) (lift 1 b.ty)) P := by rw [under]; exact p
      refine ⟨P,p',?_⟩
      obtain ⟨a,c⟩ := keep 0 b rfl
      simp only [behind]
      cases v : V (0+n) with
      | none => simpa [v] using c v P p'
      | some D =>
        obtain ⟨k,bs,l,e⟩ := a (by rw [v]; rfl)
        rw [e] at p
        simpa [v,apps] using hiddenIn good v (xs := []) p
    | succ m =>
      obtain ⟨P,p,q⟩ := older m c e
      refine ⟨P,?_,by simpa [show m+1+n = m+(n+1) by omega] using q⟩
      rw [show lift (m+1+1) c.ty = lift 1 (lift (m+1) c.ty) from (lift_add _ _ _).symm,under]
      exact p

/-- **Abstraction.** A typed term keeps every relation given for the hidden types. -/
theorem abstraction {d : Sig} (h : Declared d) (shut : d.holes = []) {θ : Env ι} {g t a} (w : Formed d g)
    (keep : Keeps d.fams V θ g) (j : Types d g t a) :
    ∃ P, Means d.fams V.reading V.reading (image (behind V θ) a) P ∧ P (image (behind V θ) t) :=
  fundamental good.given good.given (fun _ _ h => h) (Regular.of h.ready shut) shut (θ := {}) (fun _ _ => runGlobal ..)
    (adequate good.hides h shut (T := d.fams) fun _ _ e => e) _ _ (Nat.le_refl _) (SigMap.actId _) j w _ (keep.valid good h shut w)
end

/-! ### First-order answers -/

/-- What an answer shows: its constructors, without their parameters. -/
inductive Value where
  | node (key : String) (tag : Nat) (parts : List Value)

/-- `t` computes to `v`. -/
inductive Shows (T : Table) : Value → Expr → Prop where
  | node {key j vs t f ps ys} : T.find key = some f → Join t (.intro key j (ps ++ ys)) → ps.length = f.params → vs.length = ys.length →
      (∀ (i : Nat) v y, vs[i]? = some v → ys[i]? = some y → Shows T v y) → Shows T (.node key j vs) t

theorem Shows.join {T v t u} (h : Shows T v t) (p : Join u t) : Shows T v u := by
  cases h with | node a b c d e => exact .node a (p.trans b) c d e

theorem starIntro {xs t key j} (h : Star (.intro key j xs) t) : ∃ ys, t = .intro key j ys ∧ Meet xs ys := by
  generalize e : Expr.intro key j xs = s at h
  induction h generalizing xs with
  | refl => exact ⟨_,e.symm,.refl _⟩
  | cons p _ ih =>
    subst e
    cases p with
    | intro p =>
      obtain ⟨ys,e,m⟩ := ih rfl
      exact ⟨ys,e,(Param.Pars.meet p).trans m⟩

theorem meetIntro {k l i j xs ys} (h : Join (.intro k i xs) (.intro l j ys)) : k = l ∧ i = j ∧ Meet xs ys := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨us,rfl,p⟩ := starIntro a
  obtain ⟨vs,e,q⟩ := starIntro b
  cases e
  exact ⟨rfl,rfl,p.trans q.symm⟩

theorem meetAt {xs ys : List Expr} (h : Meet xs ys) : ∀ {i : Nat} {x y : Expr}, xs[i]? = some x → ys[i]? = some y → Join x y := by
  induction h with
  | nil => intro i _ _ e; simp at e
  | cons p _ ih =>
    intro i x y e f
    cases i with
    | zero => cases e; cases f; exact p
    | succ i => exact ih e f

/-- A term shows one value. -/
theorem Shows.unique {T v w t u} (h : Shows T v t) (k : Shows T w u) (p : Join t u) : v = w := by
  induction h generalizing w u with
  | @node key j vs t f ps ys a b c d _ ih =>
    cases k with
    | @node key' j' ws _ f' qs zs a' b' c' d' e' =>
      obtain ⟨rfl,rfl,m⟩ := meetIntro (b.symm.trans (p.trans b'))
      cases a.symm.trans a'
      have n := (Param.Meet.size m)
      have m := m.drop f.params
      rw [← c,List.drop_left,c,← c',List.drop_left] at m
      congr 1
      have l := Param.Meet.size m
      refine List.ext_getElem (by omega) fun i x y => ?_
      exact ih i _ _ (List.getElem?_eq_getElem x) (List.getElem?_eq_getElem (by omega)) (e' i _ _ (List.getElem?_eq_getElem y) (List.getElem?_eq_getElem (by omega)))
        (meetAt m (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega)))

theorem Shows.erased {T v t} (h : Shows T v t) : Shows T v (erase t) := by
  induction h with
  | node a b c d _ ih =>
    refine .node a (by simpa only [erase,List.map_append] using eraseJoin b) (by simpa using c) (by simpa using d) fun i v y e f => ?_
    rw [List.getElem?_map] at f
    obtain ⟨y,f',rfl⟩ := Option.map_eq_some_iff.mp f
    exact ih i v y e f'

/-- A value has no variables, so it is still there after any substitution. -/
theorem Shows.run {T v t} (h : Shows T v t) (s : Sub) : Shows T v (UK3.run s t) := by
  induction h with
  | node a b c d _ ih =>
    refine .node a (by simpa only [runIntro,List.map_append] using b.runBoth s) (by simpa using c) (by simpa using d) fun i v y e f => ?_
    rw [List.getElem?_map] at f
    obtain ⟨y,f',rfl⟩ := Option.map_eq_some_iff.mp f
    exact ih i v y e f'

mutual
/-- `a` is data whose type parameters are data. `marks` has the variables that
stand for such types. -/
def firstTy (T : Table) (known : String → Bool) (marks : Nat → Bool) : Expr → Bool
  | .var i => marks i
  | .fam k xs => known k && match T.find k with
    | some f => firstArgs T known marks (f.shape.indices.take f.params) xs
    | none => false
  | _ => false
def firstArgs (T : Table) (known : String → Bool) (marks : Nat → Bool) : List Expr → List Expr → Bool
  | a::as,x::xs => (!isType a || firstTy T known marks x) && firstArgs T known marks as xs
  | [],_ => true
  | _::_,[] => false
/-- The kind of a type parameter. -/
def isType : Expr → Bool
  | .univ _ => true
  | _ => false
end

def marksOf (f : Decl) (v : Nat) : Bool := match (f.shape.indices.take f.params).reverse[v]? with
  | some a => isType a
  | none => false
def next (m : Nat → Bool) : Nat → Bool
  | 0 => false
  | v+1 => m v
def firstFields (T : Table) (known : String → Bool) : (Nat → Bool) → List Field → Bool
  | _,[] => true
  | m,.stored b::fs => firstTy T known m b.ty && firstFields T known (next m) fs
  | m,.child _ _::fs => firstFields T known (next m) fs
/-- `k` is a family of data, once its type parameters are. -/
def firstOrder : Table → String → Bool
  | [],_ => false
  | f::fs,k => if f.name = k then f.shape.rows.all fun r => firstFields fs (firstOrder fs) (marksOf f) (r.fields.drop f.params)
    else firstOrder fs k

/-- All sides compute to one value. -/
def Settled (T : Table) (t : Tup ι) := ∃ v, ∀ i, Shows T v (erase (t i))
/-- Every member of the type is settled. -/
def Answer (T : Table) (G : Reading ι) (A : Tup ι) := ∀ Q, Means T G G A Q → ∀ t, Q t → Settled T t

theorem Settled.same {T} {t u : Tup ι} (h : Settled T t) (p : Same u t) : Settled T u := h.imp fun _ h i => (h i).join (p i)
theorem Answer.same {T} {G : Reading ι} {A B : Tup ι} (h : Answer T G A) (p : Same A B) : Answer T G B := fun Q q => h Q (.step p q)

theorem together {T} : ∀ {ys : List (Tup ι)}, (∀ y ∈ ys, Settled T y) → ∃ vs : List Value, vs.length = ys.length ∧
    ∀ (i : Nat) v y, vs[i]? = some v → ys[i]? = some y → ∀ k, Shows T v (erase (y k))
  | [],_ => ⟨[],rfl,fun i _ _ e => by simp at e⟩
  | y::ys,h => by
    obtain ⟨v,a⟩ := h y (List.mem_cons_self ..)
    obtain ⟨vs,l,b⟩ := together fun y m => h y (List.mem_cons_of_mem _ m)
    refine ⟨v::vs,by simp [l],fun i w z e f => ?_⟩
    cases i with
    | zero => cases e; cases f; exact a
    | succ i => exact b i w z e f

/-- The type parameters among `xs` are data. -/
def Args.First (T : Table) (G : Reading ι) (f : Decl) (xs : List (Tup ι)) := ∀ (p : Nat) a x, (f.shape.indices.take f.params)[p]? = some a →
  isType a = true → xs[p]? = some x → Answer T G x
def FirstFam (T : Table) (G : Reading ι) (k : String) := ∀ f, T.find k = some f → ∀ xs : List (Tup ι), Args.First T G f xs →
  Answer T G fun i => .fam k (row i xs)

section
variable {T fs : Table} {G : Reading ι} (sub : ∀ k f, fs.find k = some f → T.find k = some f) {known : String → Bool}
  (ok : ∀ k, known k = true → FirstFam T G k)
include sub ok

theorem tyAnswer {marks} {s : Env ι} (m : ∀ v, marks v = true → Answer T G fun i => s i v) {a : Expr}
    (h : firstTy fs known marks a = true) : Answer T G (image s a) := by
  induction a using Expr.rec (motive_2 := fun xs => ∀ as, firstArgs fs known marks as xs = true → ∀ (p : Nat) a x, as[p]? = some a →
      isType a = true → xs[p]? = some x → Answer T G (image s x)) with
  | var v => rw [firstTy] at h; simpa only [imageEq,runVar] using m v h
  | fam k xs ih =>
    rw [firstTy] at h
    split at h
    · rename_i f e
      simp only [Bool.and_eq_true] at h
      have := ok k h.1 f (sub _ _ e) (xs.map (image s)) fun p a x i j l => by
        rw [List.getElem?_map] at l
        obtain ⟨x,l',rfl⟩ := Option.map_eq_some_iff.mp l
        exact ih _ h.2 p a x i j l'
      refine this.same (.eq fun i => ?_)
      simp [imageAt]
    · simp at h
  | nil => rename_i e; simp at e
  | cons x xs a b =>
    rename_i as h p c y i j l
    cases as with
    | nil => simp at i
    | cons d as =>
      simp only [firstArgs,Bool.and_eq_true] at h
      cases p with
      | zero => cases i; cases l; exact a (by simpa [j] using h.1)
      | succ p => exact b as h.2 p c y i j l
  | _ => simp [firstTy] at h

/-- The fields of a member are settled. `ps` are its parameters. -/
theorem fieldsSettled {I : Reading ι} (up : ∀ A P, I A P → Means T G G A P) {f : Decl} {key ps} (len : ps.length = f.params) (req : Args.First T G f ps)
    {gs zs marks} {own : List (Tup ι)}
    (h : Fields I (fun ix y => Data f.params I key f.shape ix y ∧ ((ix.take f.params).length = f.params → Args.First T G f ix → Settled T y)) (after base (own ++ ps.reverse)) gs zs)
    (u : Param.uniformFields f.params own.length gs = true) (c : firstFields fs known marks gs = true)
    (m : ∀ v, marks v = true → Answer T G fun i => after base (own ++ ps.reverse) i v) : ∀ z ∈ zs, Settled T z := by
  induction gs generalizing own zs marks with
  | nil => cases h; simp
  | cons g gs ih =>
    have more : ∀ x : Tup ι, ∀ v, next marks v = true → Answer T G fun i => after base (x::own ++ ps.reverse) i v := by
      intro x v e
      cases v with
      | zero => simp [next] at e
      | succ v => exact m v e
    cases h with
    | stored q hx r =>
      simp only [firstFields,Bool.and_eq_true] at c
      refine List.forall_mem_cons.mpr ⟨tyAnswer sub ok m c.1 _ (up _ _ q) _ hx,?_⟩
      exact ih (own := _::own) r (by simpa [Param.uniformFields] using u) c.2 (more _)
    | @child _ _ ix x _ _ hx r =>
      simp only [Param.uniformFields,Bool.and_eq_true,beq_iff_eq] at u
      -- The child has the parameters of its parent.
      have here : (ix.map (image (after base (own ++ ps.reverse)))).take f.params = ps := by
        rw [← List.map_take,u.1]
        refine List.ext_getElem? fun q => ?_
        by_cases b : q < f.params
        · obtain ⟨y,e⟩ : ∃ y, ps[q]? = some y := ⟨_,List.getElem?_eq_getElem (by omega)⟩
          rw [e]
          have g : ∀ i, ((Param.paramVars f.params own.length).map (UK2.subst (row i (own ++ ps.reverse))))[q]? = some (y i) := by
            intro i
            have := Param.paramValues (n := f.params) (xs := row i (ps ++ own.reverse)) (by simp; omega)
            simp only [row,List.length_map,List.length_append,List.length_reverse,len,Nat.add_sub_cancel_left] at this
            rw [show row i (own ++ ps.reverse) = (row i (ps ++ own.reverse)).reverse by simp [row],this,← List.map_take,← len,List.take_left]
            simp [e]
          simp only [List.getElem?_map] at g ⊢
          cases w : (Param.paramVars f.params own.length)[q]? with
          | none => have := List.getElem?_eq_none_iff.mp w; simp [Param.paramVars] at this; omega
          | some z =>
            rw [w] at g
            simp only [Option.map_some,Option.some.injEq] at g ⊢
            funext i
            rw [← g i]
            simp only [image,after,overPlug,runPlug]
        · rw [List.getElem?_eq_none (by simp [Param.paramVars]; omega),List.getElem?_eq_none (by omega)]
      refine List.forall_mem_cons.mpr ⟨hx.2 (by rw [here,len]) fun p a x i j l => ?_,ih (own := _::own) r (by simpa using u.2) c (more _)⟩
      have lt : p < f.params := by
        have := (List.getElem?_eq_some_iff.mp i).1
        simp at this; omega
      refine req p a x i j ?_
      rw [← here,List.getElem?_take_of_lt lt]; exact l
end

theorem envVar {l : List (Tup ι)} {v : Nat} {x : Tup ι} (e : l[v]? = some x) {i : ι} : after base l i v = x i := by
  induction l generalizing v with
  | nil => simp at e
  | cons y l ih =>
    cases v with
    | zero => cases e; rfl
    | succ v => exact ih e

theorem firstFam [Inhabited ι] {G : Reading ι} (gg : Hides G) {d : Sig} (h : Declared d) (shut : d.holes = []) :
    ∀ {T : Table}, (∀ k f, d.find k = some f → T.find k = some f) → ∀ k, firstOrder d.fams k = true → FirstFam T G k := by
  induction h with
  | nil => intro T _ k e; simp [firstOrder] at e
  | const => simp [Sig.const] at shut
  | @data d f h fresh un sc params indices rows ih =>
    intro T sub key e
    have old : ∀ k g, d.find k = some g → T.find k = some g := by
      intro k g e
      refine sub k g ?_
      rw [dataOld (by rintro rfl; rw [fresh.2.1] at e; cases e)]; exact e
    have ih := ih shut old
    simp only [Sig.data,firstOrder] at e
    split at e
    · subst key
      have here : T.find f.name = some f := sub _ _ (by simp [Sig.find,Table.find,Sig.data])
      intro f' found xs req Q q t ht
      cases here.symm.trans found
      obtain ⟨f',I,ys,found',tame,up,near,⟨ps,F,fine⟩,rfl⟩ := q.ofFam gg.toGiven fresh.1 (.refl _)
      cases here.symm.trans found'
      refine Data.induct (H := fun xs t => (xs.take f.params).length = f.params → Args.First T G f xs → Settled T t) ?_ ht
        (((near.take _).trans fine.1).length.trans F.1) req
      rintro xs t ⟨j,line,ys,tag,st,params,_,fields⟩ len req
      have mem := List.mem_of_getElem? tag
      have lt : (ys.take f.params).length = f.params := params.length.trans len
      have req' : Args.First T G f (ys.take f.params) := by
        intro p a x i k l
        have b : p < (xs.take f.params).length := by rw [← params.length]; exact (List.getElem?_eq_some_iff.mp l).1
        have l' := List.getElem?_eq_getElem b
        refine (req p a _ i k (by rw [← List.getElem?_take_of_lt (show p < f.params by omega)]; exact l')).same fun i => ?_
        exact (meetAt (i := p) (params i) (by simp only [row,List.getElem?_map,l,Option.map_some]) (by simp only [row,List.getElem?_map,l',Option.map_some])).symm
      obtain ⟨vs,lv,shown⟩ := together (fieldsSettled old ih up lt req' (own := []) fields (Param.uniformRow un mem).children
        (List.all_eq_true.mp e line mem) fun v m => by
          simp only [marksOf] at m
          split at m
          · rename_i a k
            have b := (List.getElem?_eq_some_iff.mp k).1
            have lb : (f.shape.indices.take f.params).length = f.params := by have := Param.uniformLength un; simp; omega
            rw [List.length_reverse] at b
            rw [List.getElem?_reverse b] at k
            obtain ⟨x,l⟩ : ∃ x, (ys.take f.params)[(f.shape.indices.take f.params).length-1-v]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
            refine (req' _ a x k m l).same (.eq fun i => (envVar ?_).symm)
            rw [List.nil_append,List.getElem?_reverse (by omega),show (ys.take f.params).length-1-v = (f.shape.indices.take f.params).length-1-v by omega]; exact l
          · contradiction)
      refine ⟨.node f.name j vs,fun i => .node (ps := (Many.row i (ys.take f.params)).map erase) (ys := (Many.row i (ys.drop f.params)).map erase) here ?_
        (by simpa using lt) (by simpa using lv) fun k v y a b => ?_⟩
      · have := st i
        simp only [erase] at this
        rwa [← List.map_append,show Many.row i (ys.take f.params) ++ Many.row i (ys.drop f.params) = Many.row i ys by simp [Many.row]]
      · rw [List.getElem?_map,List.getElem?_map] at b
        obtain ⟨_,b,e⟩ := Option.map_eq_some_iff.mp b
        obtain ⟨y,b,rfl⟩ := Option.map_eq_some_iff.mp b
        rw [← e]
        obtain ⟨z,b,w⟩ := Option.map_eq_some_iff.mp b
        rw [← w]
        exact shown k v z a b i
    · exact ih key e

section
variable [Inhabited ι] {V : Hidden ι} (good : V.Good) {d : Sig} (h : Declared d) (shut : d.holes = []) {θ : Env ι}
include good h shut

/-- **Interchange.** Let every side give values to the variables of a context,
related at their types by the relations that are given for the hidden types.
Then a client whose type is data shows one value on all sides. -/
theorem interchange {g t a} (w : Formed d g) (keep : Keeps d.fams V θ g) (j : Types d g t a)
    (first : firstTy d.fams (firstOrder d.fams) (fun _ => false) a = true) (closed : ∀ i j, Closed 0 (θ i j)) :
    ∃ v, (∀ i, Shows d.fams v (erase (run (θ i) t))) ∧ ∀ i w, Shows d.fams w (run (θ i) t) → w = v := by
  obtain ⟨P,p,m⟩ := abstraction good h shut w keep j
  obtain ⟨v,e⟩ := tyAnswer (fun _ _ h => h) (firstFam good.hides h shut fun _ _ h => h) (by simp) first P p _ m
  have all : ∀ i, Shows d.fams v (erase (run (θ i) t)) := by
    intro i
    have := (e i).run (erase ∘ θ i)
    rw [← eraseRun,runRun] at this
    have same : run (θ i) ∘ behind V θ i = θ i := by
      funext j
      simp only [Function.comp_apply,behind]
      split
      · exact runVar ..
      · exact closed i j (θ i)
    rwa [same] at this
  exact ⟨v,all,fun i w s => s.erased.unique (all i) (.refl _)⟩
end

#print axioms interchange
end OneContext.Many
