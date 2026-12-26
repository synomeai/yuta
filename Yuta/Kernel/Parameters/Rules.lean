import Yuta.Kernel.Parameters.Interp

/-! The typing rules for families with parameters and constants without a body,
without a checker. A visible body unfolds before these rules are used. -/
namespace Param
open UK2 UK3 Expr

/-- `n` binders that nobody uses. A motive and a branch are handed the
parameters again, and what they do may not depend on that copy. -/
inductive Idle : Nat → Expr → Prop where
  | zero : Idle 0 t
  | succ : Idle n t → Idle (n+1) (.lam k b a (lift 1 t))

theorem dropOne (x t : Expr) : UK2.subst [x] (lift 1 t) = t := by
  have := dropPrefix [x] [] t
  simpa using this

theorem idle_iff {n t} : idle n t = true ↔ Idle n t := by
  induction n generalizing t with
  | zero => simp [idle]; exact .zero
  | succ n ih =>
    constructor
    · intro h
      cases t <;> simp only [idle,Bool.and_eq_true,beq_iff_eq] at h <;> try contradiction
      rw [← h.1]; exact .succ (ih.mp h.2)
    · intro h
      cases h with
      | succ h => simp only [idle,dropOne,beq_self_eq_true,Bool.true_and]; exact ih.mpr h

mutual
inductive Types (d : Sig) : Ctx → Expr → Expr → Prop where
  | var : g[i]? = some b → Types d g (.var i) (lift (i+1) b.ty)
  | global : d.hole? key = some c → Types d g (.global key) c.binding.ty
  | univ : Types d g (.univ l) (.univ (l+1))
  | pi : Types d g a (.univ l) → Types d (⟨b,a⟩::g) e (.univ r) → Types d g (.pi k b a e) (.univ (max l r))
  | sigma : Types d g a (.univ l) → Types d (⟨b,a⟩::g) e (.univ r) → Types d g (.sigma b c a e) (.univ (max l r))
  | lam : Types d g a (.univ l) → Types d (⟨b,a⟩::g) e u → Types d g (.lam k b a e) (.pi k b a u)
  | app : Types d g f ty → Join ty (.pi k b a e) → Insts d g [] [⟨b,a⟩] [x] → Types d g (.app f x) (UK2.subst [x] e)
  | pack : Types d g s (.univ l) → Join s (.sigma b c a e) → Insts d g [] [⟨b,a⟩,⟨c,e⟩] [x,y] → Types d g (.pack s x y) s
  | split : Types d g x ty → Join ty (.sigma b c a u) → Types d (.index ty::g) m (.univ l) →
      Types d (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m) → Types d g (.split x m e) (UK2.subst [x] m)
  | fam : d.find key = some f → Insts d g [] (f.shape.indices.map Binder.index) xs → Types d g (.fam key xs) (.univ 0)
  | intro : d.find key = some f → f.shape.rows[j]? = some row → Insts d g [] (row.fields.map (Field.binding key)) xs →
      Types d g (.intro key j xs) (.fam key (row.result.map (UK2.subst xs.reverse)))
  /-- The parameters `ps` are read from the type of the subject. -/
  | elim : d.find key = some f → routes.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Types d g x ty → Join ty (.fam key ix) → (ix.take f.params).length = f.params →
      Idle f.params m → Types d g m (given .many [] (f.shape.indices.take f.params) (ix.take f.params) (UK2.subst (ix.take f.params).reverse (motiveTy key f l))) →
      Arms d g f.params (f.shape.indices.take f.params) key (ix.take f.params) m (f.shape.rows.zipIdx.zip (routes.zip bs)) →
      Types d g (.elim key routes m bs x) (apps m (ix ++ [x]))
  | conv : Types d g t a → Join a b → Types d g t b
inductive Insts (d : Sig) : Ctx → List Expr → Ctx → List Expr → Prop where
  | nil : Insts d g seen [] []
  | cons : Types d g x (UK2.subst seen b.ty) → Insts d g (x::seen) bs xs → Insts d g seen (b::bs) (x::xs)
inductive Arms (d : Sig) : Ctx → Nat → List Expr → String → List Expr → Expr → Cases → Prop where
  | empty : Arms d g n Ps key ps m []
  | branch : branchScope n key ps row bits m = .ok s → Idle n arm → Types d g arm (given .once [] Ps ps (s.expected key j row m)) →
      Arms d g n Ps key ps m rest → Arms d g n Ps key ps m (((row,j),bits,arm)::rest)
end

inductive Formed (d : Sig) : Ctx → Prop where
  | nil : Formed d []
  | cons : Formed d g → Types d g b.ty (.univ l) → Formed d (b::g)

/-- Index types, after the parameters. -/
def IndexTypes (d : Sig) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => Types d g a (.univ 0) ∧ IndexTypes d (.index a::g) as
def ParamTypes (d : Sig) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => (∃ l, Types d g a (.univ l)) ∧ ParamTypes d (.index a::g) as
/-- In the types of later fields a child is an element of an unknown type. -/
def RowTypes (d : Sig) (all : List Expr) (result : List Expr) : Ctx → List Field → Prop
  | g,[] => Insts d g [] (all.map Binder.index) result
  | g,.stored b::fs => Types d g b.ty (.univ 0) ∧ RowTypes d all result (b::g) fs
  | g,.child m ix::fs => Insts d g [] (all.map Binder.index) ix ∧ RowTypes d all result (⟨m,.fam self ix⟩::g) fs

def Fresh (d : Sig) (k : String) := k ≠ self ∧ d.find k = none ∧ d.hole? k = none

/-- A column: each declaration may mention every older one. -/
inductive Declared : Sig → Prop where
  | nil : Declared {}
  | data : Declared d → Fresh d f.name → uniform f.params f.shape = true →
      familyScoped f.name f.shape = true → ParamTypes d [] (f.shape.indices.take f.params) →
      IndexTypes d (context f.params f.shape) (f.shape.indices.drop f.params) →
      (∀ row ∈ f.shape.rows, RowTypes d f.shape.indices row.result (context f.params f.shape) (row.fields.drop f.params)) →
      Declared (d.data f)
  | const : Declared d → Fresh d c.name → fixedAt 0 c.binding.ty = true → Types d [] c.binding.ty (.univ l) →
      Declared (d.const c)

/-! ## Substitution does not disturb declarations -/

theorem raised (r : Sub) (k m : Nat) : raises r (k+m) = raises (raises r m) k := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add,raises,ih]; rfl

structure Related (r : Sub) (a b : Branch) : Prop where
  width : b.ctx.length = a.ctx.length
  original : b.originals = a.originals.map (run (raises r a.ctx.length))
  typed : tel r a.ctx.reverse = b.ctx.reverse

variable {r : Sub} {a b : Branch}
theorem Related.push (rel : Related r a b) {xs ys : Ctx} (ms : List YutaUsage.Mode)
    (nonempty : 0 < xs.length) (len : ys.length = xs.length)
    (eq : tel (raises r a.ctx.length) xs.reverse = ys.reverse) : Related r (a.push xs ms) (b.push ys ms) := by
  refine ⟨by simp [Branch.push,len,rel.width],?_,?_⟩
  · simp only [Branch.push,List.length_append,raised,List.map_cons,List.map_map]
    have pos : run (raises (raises r a.ctx.length) xs.length) (.var (xs.length-1)) = .var (xs.length-1) := by
      cases xs with
      | nil => contradiction
      | cons x xs => simp only [List.length_cons,runUnder,mapVars]; rw [ite_eq_left (by omega)]
    rw [pos,rel.original,len,List.map_map]
    have tail : run (raises (raises r a.ctx.length) xs.length) ∘ lift xs.length = lift xs.length ∘ run (raises r a.ctx.length) :=
      funext (runLift _ xs.length)
    rw [tail]
  · simp only [Branch.push,List.reverse_append,telAppend,List.length_reverse,rel.typed,eq]

theorem Related.arg (rel : Related r a b) {v : Binder} (ok : fixedAt a.originals.length v.ty = true) :
    onBinder (raises r a.ctx.length) (a.arg v) = b.arg v := by
  simp only [onBinder,Branch.arg,runSub,rel.original,fixedRun ok]

theorem Related.hyp (rel : Related r a b) {ix : List Expr} {key : String}
    (ok : fixedAt a.originals.length (.fam key ix) = true) (m : Expr) :
    run (up (raises r a.ctx.length)) (a.ih m ix) = b.ih (run r m) ix := by
  let s := raises r a.ctx.length
  have moved : (ix.map (UK2.subst a.originals)).map (run s) = ix.map (UK2.subst b.originals) := by
    have eq := rel.arg (v := ⟨lin,.fam key ix⟩) ok
    simp only [onBinder,Branch.arg,Binder.mk.injEq,true_and] at eq
    rw [← runPlug,← runPlug,runFam,runFam,runFam,runPlug,runPlug] at eq
    exact Expr.fam.inj eq |>.2
  have lifted : (ix.map (fun x => lift 1 (UK2.subst a.originals x))).map (run (up s)) =
      ix.map (fun x => lift 1 (UK2.subst b.originals x)) := by
    have eq := congrArg (List.map (lift 1)) moved
    simp only [List.map_map,Function.comp_def] at eq ⊢
    have step : ∀ t, run (up s) (lift 1 t) = lift 1 (run s t) := runLift s 1
    simp only [step,eq]
  unfold Branch.ih
  rw [runApps,rel.width,List.map_append,lifted,List.map_cons,List.map_nil,
    runVar,up,show run (up s) (lift (a.ctx.length+1) m) = _ from runLift r (a.ctx.length+1) m]

theorem Related.grow {key m fs bits out} (rel : Related r a b) (ok : UK2.grow key m a fs bits = .ok out)
    (closed : scopedTel a.originals.length (fs.map (Field.binding key)) = true) :
    ∃ out', UK2.grow key (run r m) b fs bits = .ok out' ∧ Related r out out' ∧
      out.originals.length = fs.length + a.originals.length := by
  induction fs generalizing a b bits with
  | nil =>
    cases bits with
    | nil => rw [UK2.grow] at ok; cases ok; exact ⟨b,rfl,rel,by simp⟩
    | cons => simp [UK2.grow,throw] at ok
  | cons field fs ih =>
    simp only [List.map_cons,scopedTel,Bool.and_eq_true] at closed
    cases bits with
    | nil => simp [UK2.grow,throw] at ok
    | cons bit rest =>
      cases bit with
      | false =>
        rw [UK2.grow] at ok ⊢
        have next := rel.push (xs := [a.arg (field.binding key)])
          (ys := [b.arg (field.binding key)]) [] (by simp) rfl
          (by simp only [List.reverse_singleton,tel,rel.arg closed.1])
        obtain ⟨v,h,u,l⟩ := ih next ok (by simpa [Branch.push] using closed.2)
        refine ⟨v,h,u,?_⟩
        simp [Branch.push] at l ⊢
        omega
      | true =>
        cases field with
        | stored => rw [UK2.grow] at ok; contradiction
        | child c ix =>
          rw [UK2.grow] at ok ⊢
          have e := rel.arg (v := ⟨c,.fam key ix⟩) closed.1
          have ty := congrArg Binder.ty e
          have hyp := rel.hyp (key := key) (ix := ix) closed.1 m
          have next := rel.push (xs := (a.arg ⟨c,.fam key ix⟩).descend (a.ih m ix))
            (ys := (b.arg ⟨c,.fam key ix⟩).descend (b.ih (run r m) ix)) [c] (by exact Nat.zero_lt_succ _) rfl
            (by simp only [Binder.descend,List.reverse_cons,List.reverse_nil,List.nil_append,
                  List.cons_append,tel,onBinder,hyp]
                exact congrArg (fun t => (⟨keep c,t⟩ : Binder) :: [⟨c,b.ih (run r m) ix⟩]) ty)
          obtain ⟨v,h,u,l⟩ := ih next ok (by simpa [Branch.push] using closed.2)
          refine ⟨v,h,u,?_⟩
          simp [Branch.push] at l ⊢
          omega

theorem Related.expected (rel : Related r a b) {row : Row} (ok : rowClosed row = true)
    (len : a.originals.length = row.fields.length) (key : String) (j : Nat) (m : Expr) :
    run r (a.expected key j row m) = b.expected key j row (run r m) := by
  let s := raises r a.ctx.length
  have ix : (row.result.map (UK2.subst a.originals)).map (run s) = row.result.map (UK2.subst b.originals) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have fixed : fixedAt row.fields.length t = true := List.all_eq_true.mp ok t ht
    rw [Function.comp_apply,runSub,len,fixedRun fixed,rel.original]
  have goal : run s (a.goal key j row m) = b.goal key j row (run r m) := by
    unfold Branch.goal
    rw [runApps,List.map_append,ix,List.map_cons,List.map_nil,runIntro,List.map_reverse,
      rel.width,← rel.original,show run s (lift a.ctx.length m) = _ from runLift r a.ctx.length m]
  have form : ∀ u z, Branch.expected u key j row z = arrows u.ctx.reverse (u.goal key j row z) := by
    intros
    simp [Branch.expected,arrows,List.foldr_reverse]
  rw [form,form,runArrows,rel.typed,List.length_reverse,goal]

theorem scopeOK {n key ps row bits m s} (h : branchScope n key ps row bits m = .ok s) :
    bits.take n = List.replicate n false ∧ bits.length = row.fields.length ∧
      UK2.grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n) = .ok s := by
  unfold branchScope at h
  by_cases g : (bits.take n == List.replicate n false && bits.length == row.fields.length) = true
  · simp only [Bool.and_eq_true,beq_iff_eq] at g
    simp [g.1,g.2,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    exact ⟨g.1,g.2,h⟩
  · simp only [Bool.not_eq_true] at g
    simp [g,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h

theorem scopeOf {n key ps row bits m s} (a : bits.take n = List.replicate n false) (b : bits.length = row.fields.length)
    (c : UK2.grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n) = .ok s) :
    branchScope n key ps row bits m = .ok s := by
  unfold branchScope
  simp [a,b,Bind.bind,Except.bind,Pure.pure,Except.pure,c]

theorem scopedDrop {bs : Ctx} (n k : Nat) (h : scopedTel k bs = true) (le : n ≤ bs.length) :
    scopedTel (k+n) (bs.drop n) = true := by
  induction n generalizing bs k with
  | zero => exact h
  | succ n ih => cases bs with
    | nil => simp at le
    | cons b bs =>
      simp only [scopedTel,Bool.and_eq_true] at h
      have := ih (k+1) h.2 (by simpa using le)
      rwa [show k+1+n = k+(n+1) by omega] at this

theorem scopeRun {n key ps row bits m sc} (fields : scopedTel 0 (row.fields.map (Field.binding key)) = true)
    (closed : rowClosed row = true) (len : ps.length = n) (le : n ≤ row.fields.length)
    (h : branchScope n key ps row bits m = .ok sc) (s : Sub) (j : Nat) :
    ∃ sc', branchScope n key (ps.map (run s)) row bits (run s m) = .ok sc' ∧
      run s (sc.expected key j row m) = sc'.expected key j row (run s m) := by
  obtain ⟨x,y,z⟩ := scopeOK h
  have start : Related s {originals := ps.reverse} {originals := (ps.map (run s)).reverse} :=
    ⟨rfl,by simp [raises,List.map_reverse],rfl⟩
  have sd := scopedDrop n 0 fields (by simpa using le)
  obtain ⟨b,grow,rel,l⟩ := start.grow z (by
    rw [← List.map_drop] at sd
    simpa [len] using sd)
  refine ⟨b,scopeOf x y grow,rel.expected closed ?_ key j m⟩
  simp at l; omega

def types (s : Sub) : List Expr → List Expr
  | [] => []
  | a::as => run s a :: types (up s) as

theorem telIndex (s : Sub) (as : List Expr) : tel s (as.map Binder.index) = (types s as).map Binder.index := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,tel,types,ih]; rfl

theorem indexInj {as bs : List Expr} (h : as.map Binder.index = bs.map Binder.index) : as = bs := by
  have := congrArg (List.map Binder.ty) h
  simpa [Function.comp_def,Binder.index] using this

theorem typesTake (s : Sub) (n : Nat) (as : List Expr) : types s (as.take n) = (types s as).take n := by
  induction as generalizing s n with
  | nil => simp [types]
  | cons a as ih => cases n <;> simp [types,ih]

theorem typesLength (s : Sub) (as : List Expr) : (types s as).length = as.length := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp [types,ih]

theorem runGiven (s : Sub) (k) (seen Ps ps : List Expr) (t : Expr) :
    run s (given k seen Ps ps t) = given k (seen.map (run s)) (types (raises s seen.length) Ps) (ps.map (run s)) (run s t) := by
  induction Ps generalizing seen ps with
  | nil => simp [given,types]
  | cons P Ps ih =>
    cases ps with
    | nil => simp [given,types]
    | cons p ps =>
      simp only [given,types,List.map_cons,runPi,runSub,show ∀ t, run (up s) (lift 1 t) = lift 1 (run s t) from runLift s 1,ih]
      rfl

theorem Idle.run {n t} (h : Idle n t) (s : Sub) : Idle n (run s t) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => rw [runLam,show ∀ t, UK3.run (up s) (lift 1 t) = lift 1 (UK3.run s t) from runLift s 1]; exact .succ ih

/-! ## What scoping gives -/

theorem peel {as : List Expr} {t : Expr} (k : Nat)
    (h : ∀ s, run (raises s k) (as.foldr (Expr.pi .many .index) t) = as.foldr (Expr.pi .many .index) t) :
    ∀ s, run (raises s (as.length+k)) t = t := by
  induction as generalizing k with
  | nil => simpa using h
  | cons a as ih =>
    intro s
    have := ih (k+1) (fun s => by
      have := h s
      rw [List.foldr_cons,runPi] at this
      exact (Expr.pi.inj this).2.2.2) s
    rwa [show as.length+(k+1) = (a::as).length+k by simp; omega] at this

theorem motiveFixed {key : String} {f : Decl} (h : familyScoped key f.shape = true) (le : f.params ≤ f.shape.indices.length)
    (s : Sub) (l : Nat) : run (raises s f.params) (motiveTy key f l) = motiveTy key f l := by
  simp only [familyScoped,Bool.and_eq_true] at h
  have all := UK3.motiveFixed (fixedRun h.1.1)
  have := peel (as := f.shape.indices.take f.params) (t := motiveTy key f l) 0 (fun s => by
    have e : (f.shape.indices.take f.params).foldr (Expr.pi .many .index) (motiveTy key f l) = UK2.motiveTy key f.shape l := by
      unfold motiveTy UK2.motiveTy
      rw [← List.foldr_append,List.take_append_drop]
    rw [e]; exact all _ _) s
  simpa [Nat.min_eq_left le] using this

theorem uniformLength {n : Nat} {f : Family} (h : uniform n f = true) : n ≤ f.indices.length := by
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1

structure Kept (n : Nat) (f : Family) (row : Row) : Prop where
  fields : row.fields.take n = (f.indices.take n).map fun a => .stored (.index a)
  children : uniformFields n 0 (row.fields.drop n) = true
  result : row.result.take n = paramVars n (row.fields.length-n)

theorem isParamsOK : ∀ {as fs}, isParams as fs = true → fs = as.map fun a => .stored (.index a)
  | [],[],_ => rfl
  | a::as,.stored b::fs,h => by
    simp only [isParams,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨m,t⟩ := b
    obtain ⟨⟨rfl,rfl⟩,h⟩ := h
    rw [isParamsOK h]; rfl
  | [],_::_,h | _::_,[],h | _::_,.child _ _::_,h => by simp [isParams] at h

theorem uniformRow {n : Nat} {f : Family} (h : uniform n f = true) {row} (m : row ∈ f.rows) : Kept n f row := by
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  have := h.2 row m
  exact ⟨isParamsOK this.1.1,this.1.2,this.2⟩

theorem Kept.length {n f row} (h : Kept n f row) (le : n ≤ (Family.indices f).length) : n ≤ row.fields.length := by
  have := congrArg List.length h.fields
  simp at this; omega

/-- Reading the parameters back from the values of all fields. -/
theorem paramValues {n : Nat} {xs : List Expr} (le : n ≤ xs.length) :
    (paramVars n (xs.length-n)).map (UK2.subst xs.reverse) = xs.take n := by
  apply List.ext_getElem?
  intro i
  by_cases l : i < n
  · simp only [paramVars,List.map_map,List.getElem?_map]
    rw [List.getElem?_reverse (by simpa using l),List.length_range,List.getElem?_range (by omega)]
    simp only [Option.map_some,Function.comp_apply,← runPlug,runVar,plug]
    rw [List.getElem?_reverse (by omega),show xs.length - 1 - (n - 1 - i + (xs.length - n)) = i by omega,
      List.getElem?_eq_getElem (by omega),List.getElem?_take_of_lt l,List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simp [paramVars]; omega),List.getElem?_eq_none (by simp; omega)]
end Param
