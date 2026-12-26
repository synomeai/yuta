import Yuta.Kernel.Parameters.Usage

/-! Reduction keeps the account of a term, up to `Within`: a use that is
counted exactly stays, and an unbounded one may shrink. Here every body is in
its place, so the only constants are the holes. -/
namespace Param
open UK2 UK3 Expr
open YutaUsage (D Q Mode Fits Rig rank)
open UK3.Usage (trans scale down fits cap Upper Lighter replaceTop replaceLinear replaceInsert replaceFirst weight)

/-- The column of the holes alone. No name has a body. -/
def flat (d : Sig) : Column := ⟨d,d.holes.map fun c => {c with body := none}⟩

theorem flatView (d : Sig) : (flat d).view = {} := by
  have none : ∀ k, ((flat d).slot? k).bind Slot.body = none := by
    intro k
    cases h : (flat d).slot? k with
    | none => rfl
    | some s =>
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
      rfl
  simp only [Column.view,none,Option.getD_none]

@[simp] theorem flatAct (d : Sig) (t : Expr) : (flat d).view.act t = t := by rw [flatView,SigMap.actId]
theorem flatClosed (d : Sig) : (flat d).view.Closed := by rw [flatView]; exact fun _ _ => runGlobal _ _

variable {d : Sig} {g h : Ctx} {u v w : Uses} {b : Binder}

abbrev frame (d : Sig) (g : Ctx) := resources (flat d) g

/-! ## The two substitutions of a step -/

theorem plugFlat (xs : List Expr) : (flat d).view.act ∘ plug xs = plug xs := by funext i; simp

theorem plugOne {x} (ty : Types d g x b.ty) (paid : b.mode.consumes = true → Spends (flat d) g x u)
    (hi : Upper (frame d g) (times b.mode.weight u)) : Partial (flat d) (plug [x]) (b::g) g (replaceTop u) := by
  refine ⟨?_,⟨replaceLinear u,?_,?_⟩,?_⟩
  · rw [plugFlat]
    intro i z e
    cases i with
    | zero => simp at e; subst z; erw [skipLift [x] 0,lift_zero]; exact ty
    | succ i => erw [skipLift [x] (i+1)]; exact .var (i := i) e
  · intro e i _
    rw [List.length_cons,Nat.succ_add,deltaSucc,replaceInsert]
  · intro v cap i z e
    rcases cap (i+1) z e with ok|skip
    · exact .inl ok
    change _ ∨ (v 0).get 0 * (u i).get 0 + (v (i+1)).get 0 = 0
    rw [skip,Rig.ac,Rig.za]
    rcases cap 0 b rfl with m|off
    · exact (hi.reusable m i z e).imp_right (fun h => by rw [h,Rig.mc,Rig.zm])
    · exact .inr (by rw [off,Rig.zm])
  · intro i z e c
    cases i with
    | zero => simp at e; subst z; rw [replaceFirst]; exact paid c
    | succ i => rw [deltaSucc,replaceInsert]; exact .var (i := i) e

theorem changeType (sig : Tidy d) {m A B t} (eq : Join A B) (use : Spends (flat d) (⟨m,A⟩::g) t u) :
    Spends (flat d) (⟨m,B⟩::g) t u := by
  refine changeUse sig (flatClosed d) use rfl fun i b e => ?_
  cases i with
  | zero => cases e; exact ⟨_,rfl,rfl,eq.symm.map (lift 1) (fun h => h.shifted 1)⟩
  | succ i => exact ⟨b,e,rfl,.refl _⟩

theorem changePair (sig : Tidy d) {m n A B C E t} (eq : Join A B) (eq' : Join C E)
    (use : Spends (flat d) (⟨n,C⟩::⟨m,A⟩::g) t u) : Spends (flat d) (⟨n,E⟩::⟨m,B⟩::g) t u := by
  refine changeUse sig (flatClosed d) use rfl fun i b e => ?_
  match i with
  | 0 => cases e; exact ⟨_,rfl,rfl,eq'.symm.map (lift 1) (fun h => h.shifted 1)⟩
  | 1 => cases e; exact ⟨_,rfl,rfl,eq.symm.map (lift 2) (fun h => h.shifted 2)⟩
  | i+2 => exact ⟨b,e,rfl,.refl _⟩

def Reduced (d : Sig) (g : Ctx) (t : Expr) (u : Uses) := ∃ v, Spends (flat d) g t v ∧ Within v u

theorem beta (sig : Tidy d) {x t k m A l c B U Y} (fn : Types d g (.lam k m A t) U) (view : Join U (.pi l c B Y))
    (arg : Types d g x B) (body : Spends (flat d) g (.lam k m A t) u) (xs : Actuals (flat d) g [c] [x] v)
    (hi : Upper (frame d g) (plus u v)) : Reduced d g (UK2.subst [x] t) (plus u v) := by
  obtain ⟨_,_,p⟩ := fn.form
  obtain ⟨rfl,rfl,e,_⟩ := (p.trans view).pi
  cases body with
  | lam tUse close _ =>
    rw [flatAct] at tUse
    cases xs with
    | cons xUse rest =>
      cases rest
      rw [plusZero] at hi ⊢
      have a := plugOne (b := ⟨m,A⟩) (arg.cast e.symm) xUse hi.right
      have z := spendSub sig (flatClosed d) tUse a (hi.left.bind close)
      rw [runPlug] at z
      refine ⟨_,z,?_⟩
      rw [plusComm]
      exact Usage.add (weight close _) (Usage.self _)

theorem pair (sig : Tidy d) {x y t S U m n A B} (subj : Types d g (.pack S x y) U) (view : Join U (.sigma m n A B))
    (vals : Spends (flat d) g (.pack S x y) u) (body : Spends (flat d) (⟨n,B⟩::⟨m,A⟩::g) t v)
    (c1 : Fits m (v 1)) (c0 : Fits n (v 0)) (hi : Upper (frame d g) (plus u (tail (tail v)))) :
    Reduced d g (UK2.subst [y,x] t) (plus u (tail (tail v))) := by
  obtain ⟨_,_,_,_,z,args,p⟩ := subj.form
  have want := p.trans view
  obtain ⟨rfl,rfl,e,r⟩ := (want.symm.trans z).sigma
  cases args with
  | cons a rest =>
    cases rest with
    | cons h _ =>
      rw [runEmpty,id_eq] at a
      cases vals with
      | pack vis pays =>
        rw [flatAct] at vis
        obtain ⟨rfl,rfl,_,_⟩ := (want.symm.trans vis).sigma
        cases pays with
        | @cons _ _ wx _ _ _ _ px more =>
          cases more with
          | @cons _ _ wy _ _ _ _ py endArgs =>
            cases endArgs
            rw [plusZero] at hi ⊢
            have ax := plugOne (b := ⟨m,A⟩) (a.cast e.symm) px hi.left.left
            have ay := plugOne (b := ⟨n,UK2.subst [x] B⟩) (h.cast (r.symm.plugBoth _)) py hi.left.right
            have h1 := spendSub sig (flatClosed d) body (ax.next sig (flatClosed d) ⟨n,B⟩) ((hi.right.bind c1).bind c0)
            have h2 : Upper (frame d g) (replaceTop wx (tail v)) := by
              have upper : Upper (frame d g) (plus (times m.weight wx) (tail (tail v))) := by
                rw [plusAssoc,plusLeft] at hi
                exact hi.right
              exact upper.lower (Usage.add (weight c1 _) (Usage.self _))
            rw [plugFlat,onBinder,runPlug] at h1
            have h3 := spendSub sig (flatClosed d) h1 ay (h2.bind c0)
            rw [runPlug,openOne] at h3
            refine ⟨_,h3,?_⟩
            rw [plusAssoc,plusLeft]
            exact Usage.add (weight c0 _) (Usage.add (weight c1 _) (Usage.self _))

theorem Reduced.weaken {t} (p : Reduced d g t u) (h : Within u v) : Reduced d g t v := by
  obtain ⟨_,x,k⟩ := p
  exact ⟨_,x,trans k h⟩

/-! ## What `elim` pays on a constructor -/

theorem appendActual {d : Column} {ms xs v ns ys w} (a : Actuals d g ms xs v) (b : Actuals d g ns ys w) :
    Actuals d g (ms ++ ns) (xs ++ ys) (plus v w) := by
  induction ms generalizing xs v with
  | nil => cases a; rw [zeroPlus]; exact b
  | cons _ _ ih =>
    cases a with
    | cons x tail => rw [plusAssoc]; exact .cons x (ih tail)

theorem splitActual {d : Column} {ms ns xs u} (a : Actuals d g (ms ++ ns) xs u) :
    ∃ v w, Actuals d g ms (xs.take ms.length) v ∧ Actuals d g ns (xs.drop ms.length) w ∧ u = plus v w := by
  induction ms generalizing xs u with
  | nil => exact ⟨_,_,.nil,a,(zeroPlus _).symm⟩
  | cons m ms ih =>
    cases a with
    | cons x tail => obtain ⟨_,_,l,r,rfl⟩ := ih tail; exact ⟨_,_,.cons x l,r,(plusAssoc ..).symm⟩

/-- Parameters are handed over without any cost. -/
theorem idleActual {d : Column} {ms xs u} (a : Actuals d g ms xs u) (all : ∀ m ∈ ms, m = .index) : u = zero := by
  induction ms generalizing xs u with
  | nil => cases a; rfl
  | cons m ms ih =>
    cases a with
    | cons _ tail =>
      rw [all m (List.mem_cons_self ..),ih tail fun m h => all m (List.mem_cons_of_mem _ h),plusZero]
      exact funext fun _ => Rig.zm _

theorem spendGiven {k} : ∀ {Ps ps : List Expr} {seen past ys f a}, Types d g f (given k seen Ps ps a) →
    Insts d g past (Ps.map Binder.index) ys → Meet seen past → Meet ps ys → Spends (flat d) g f u →
    Spends (flat d) g (apps f ys) u
  | [],_,_,_,_,_,_,_,i,_,_,s => by cases i; exact s
  | P::Ps,_,_,_,_,_,_,h,.cons (x := y) x r,m,.cons z zs,s => by
    rw [given] at h
    have call := Spends.app (d := flat d) (b := .index) (by rw [flatAct]; exact h) (.refl _) s
      (.cons (x := y) (b := .index) (u := zero) (fun e => by contradiction) .nil)
    have one := Types.app h (.refl _) (.cons (by simpa using x.cast (m.inst P).symm) .nil)
    rw [dropOne] at one
    have free : times Mode.index.weight zero = zero := funext fun _ => Rig.zm _
    rw [free,plusZero,plusZero] at call
    have done := spendGiven one r (.cons z m) zs call
    exact done

theorem spendList {seen bs xs f u v} (args : Insts d g seen bs xs) (use : Actuals (flat d) g (bs.map Binder.mode) xs v)
    (a : Expr) (fn : Types d g f (UK2.subst seen (arrows bs a))) (paid : Spends (flat d) g f u) :
    Spends (flat d) g (apps f xs) (plus u v) := by
  induction bs generalizing seen xs f u v with
  | nil => cases args; cases use; rw [plusZero]; exact paid
  | cons b ms ih =>
    cases args with
    | @cons _ x _ _ _ _ head tail =>
      cases use with
      | @cons _ _ w _ _ _ _ paidX rest =>
        rw [← runPlug,show arrows (b::ms) a = .pi .once b.mode b.ty (arrows ms a) from rfl,runPi,runPlug] at fn
        have next := Types.app fn (.refl _) (x := x) (.cons (by simpa using head) .nil)
        rw [openOne] at next
        have call := Spends.app (d := flat d) (by rw [flatAct]; exact fn) (.refl _) paid
          (Actuals.cons (x := x) (u := w) (b := b.mode) paidX .nil)
        rw [plusZero] at call
        rw [← plusAssoc]
        simpa [apps] using ih tail rest next call

section
variable {key : String} {p : Routes} {m : Expr} {bs : List Expr} {f : Decl} {ps : List Expr}

theorem growCosts (E : Elimination d g key p m bs f ps) {qs} {k : Uses}
    (arms : Alternatives (flat d) g f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) qs) (bill : Bill qs k)
    {fs bits xs s out u vs v} (scope : UK2.grow key m s fs bits = .ok out)
    (src : Actuals (flat d) g ((fs.map (Field.binding key)).map Binder.mode) xs u)
    (pre : Actuals (flat d) g (s.ctx.reverse.map Binder.mode) vs (plus v (calls k s.recursive))) :
    Actuals (flat d) g (out.ctx.reverse.map Binder.mode) (vs ++ inputs key p m bs xs bits)
      (plus (plus v u) (calls k out.recursive)) := by
  induction fs generalizing s bits xs u vs v with
  | nil =>
    cases src
    cases bits with
    | cons => simp [UK2.grow,throw] at scope
    | nil =>
      rw [UK2.grow] at scope
      cases scope
      simpa [inputs] using pre
  | cons field fs ih =>
    cases src with
    | @cons _ x w _ _ rest _ px tail =>
      cases bits with
      | nil => simp [UK2.grow,throw] at scope
      | cons r rs =>
        cases r with
        | false =>
          rw [UK2.grow] at scope
          have a := appendActual pre (Actuals.cons (x := x) (b := (field.binding key).mode) (u := w) px .nil)
          rw [plusZero,plusAssoc,plusComm (calls _ _),← plusAssoc] at a
          have next := ih (vs := vs ++ [x]) (v := plus v (times (field.binding key).mode.weight w))
            scope tail (by simpa [Branch.push,Branch.arg] using a)
          simpa [inputs,plusAssoc] using next
        | true =>
          cases field with
          | stored => rw [UK2.grow] at scope; contradiction
          | child mode ix =>
            rw [UK2.grow] at scope
            let y := Expr.elim key p m bs x
            have py : mode.consumes = true → Spends (flat d) g y (plus w k) :=
              fun h => .elim E.found E.routes E.arms (px h) arms bill
            have px' : (keep mode).consumes = true → Spends (flat d) g x w := fun h => px (keepConsumes h)
            have a := appendActual pre (Actuals.cons (b := keep mode) (u := w) (x := x)
              px' (Actuals.cons (b := mode) py .nil))
            rw [plusZero,scaleAdd,← plusAssoc (times (keep mode).weight w),
              show plus (times (keep mode).weight w) (times mode.weight w) = times mode.weight w from
                funext fun i => keepDemand mode (w i),
              plusAssoc,plusLeft (calls _ _),← plusAssoc v,plusComm (calls _ _)] at a
            have next := ih (vs := vs ++ [x,y]) (v := plus v (times mode.weight w))
              scope tail (by simpa [Branch.push,Branch.arg,Binder.descend,Binder.index,calls] using a)
            simpa [inputs,plusAssoc,y,Field.binding] using next

theorem branchPaid {d : Column} {cs : Cases} {n k} {qs} (ok : Alternatives d g n key cs qs) (bill : ∀ p ∈ qs, UK3.Pays p.1 p.2 k)
    {row j bits arm s ps} (mem : ((row,j),bits,arm) ∈ cs) (scope : branchScope n key ps row bits m = .ok s) :
    ∃ w, Spends d g arm w ∧ UK3.Pays s.recursive w k := by
  induction cs generalizing qs with
  | nil => contradiction
  | cons c cs ih =>
    cases ok with
    | branch h term rest =>
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        rw [sameRec (scopeOK scope).2.2 (scopeOK h).2.2 rfl]
        exact ⟨_,term,bill _ (List.mem_cons_self ..)⟩
      · exact ih rest (fun p m => bill p (List.mem_cons_of_mem _ m)) tail

theorem payBranch (sig : Tidy d) (E : Elimination d g key p m bs f ps) {j xs ty ix fn bits k qs}
    (subj : Types d g (.intro key j xs) ty) (view : Join ty (.fam key ix)) (same : ix.take f.params = ps)
    (paid : Spends (flat d) g (.intro key j xs) w)
    (arms : Alternatives (flat d) g f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) qs) (bill : Bill qs k)
    (arm : bs[j]? = some fn) (route : p[j]? = some bits) :
    ∃ v, Spends (flat d) g (apps fn (inputs key p m bs xs bits)) v ∧ Within v (plus w k) := by
  obtain ⟨row,s,tag,scope,body,le,size,_,near,front,reach⟩ := armParts sig E subj view same arm route
  have z : f.shape.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  have mem := List.mem_of_getElem? (zipAt z (zipAt route arm))
  obtain ⟨_,pay,cap⟩ := branchPaid arms (fun _ => bill.pays) mem scope
  obtain ⟨b1,_,grow⟩ := scopeOK scope
  cases paid with
  | intro found tag' src =>
    rw [show (flat d).sig.find key = d.find key from rfl,E.found] at found; cases found
    rw [tag] at tag'; cases tag'
    have kept := uniformRow (sig.fams _ _ E.found).1 (List.mem_of_getElem? tag)
    rw [← List.take_append_drop f.params row.fields,List.map_append,List.map_append] at src
    obtain ⟨a,b,l,r,rfl⟩ := splitActual src
    have lt : (((row.fields.take f.params).map (Field.binding key)).map Binder.mode).length = f.params := by simp; omega
    rw [lt] at l r
    have none : a = zero := idleActual l (by
      rw [kept.fields]; simp only [List.map_map,List.mem_map]; rintro _ ⟨_,_,rfl⟩; rfl)
    subst none
    have use := growCosts E arms bill (v := zero) (vs := []) grow r (by rw [zeroPlus]; exact .nil)
    rw [List.nil_append,zeroPlus] at use
    have typed := reach.typed
    rw [List.reverse_reverse] at typed
    have fn' := applyGiven body front .nil near.symm
    have pay' := spendGiven body front .nil near.symm pay
    refine ⟨_,?_,by rw [zeroPlus]; exact withinCharge cap b⟩
    rw [← inputsSkip key p m fn bs le b1]
    refine spendList typed use (s.goal key j row m) ?_ pay'
    rw [runEmpty,id_eq]
    simpa [arrows,Branch.expected,List.foldr_reverse] using fn'
end

theorem Types.elimination {key p m bs x a} (j : Types d g (.elim key p m bs x) a) :
    ∃ f ty ix, Elimination d g key p m bs f (ix.take f.params) ∧ Types d g x ty ∧ Join ty (.fam key ix) := by
  generalize e : Expr.elim key p m bs x = t at j
  induction j using Types.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | conv _ _ ih => exact ih e
  | elim f r l j v len i mt ms => cases e; exact ⟨_,_,_,⟨f,r,l,len,i,⟨_,mt⟩,ms⟩,j,v⟩
  | _ => first | trivial | contradiction

/-! ## The theorem -/

theorem parallelUse (sig : Tidy d) {t a t'} (j : Types d g t a) (p : Par t t') (use : Spends (flat d) g t u)
    (hi : Upper (frame d g) u) : Reduced d g t' u := by
  induction j using Types.rec
    (motive_2 := fun g _ bs xs _ => ∀ {ys u}, Pars xs ys → Actuals (flat d) g (bs.map Binder.mode) xs u →
      Upper (frame d g) u → ∃ v, Actuals (flat d) g (bs.map Binder.mode) ys v ∧ Within v u)
    (motive_3 := fun g n _ key _ _ cs _ => ∀ {ds u}, CasePar cs ds → Alternatives (flat d) g n key cs u →
      (∀ p ∈ u, Upper (frame d g) p.2) → ∃ v, Alternatives (flat d) g n key ds v ∧ Lighter v u) generalizing u t' with
  | var | global | univ => cases p; exact ⟨_,use,Usage.self _⟩
  | pi => cases use; cases p; exact ⟨_,.pi,Usage.self _⟩
  | sigma => cases use; cases p; exact ⟨_,.sigma,Usage.self _⟩
  | fam => cases use; cases p; exact ⟨_,.fam,Usage.self _⟩
  | conv _ _ ih => exact ih p use hi
  | lam _ _ _ ih =>
    cases use with
    | lam body close capture =>
      rw [flatAct] at body
      cases p with
      | lam a t =>
        obtain ⟨_,cur,h⟩ := ih t body (hi.bind close)
        exact ⟨_,.lam (by rw [flatAct]; exact changeType sig a.join cur) (fits h 0 close)
          (fun e => cap (down h) (capture e)),down h⟩
  | app fn view args l r =>
    cases use with
    | app other alternate fUse paid =>
      rw [flatAct] at other
      obtain ⟨_,eq,_,_⟩ := (view.symm.trans ((typeUnique fn other).trans alternate)).pi
      cases eq
      cases p with
      | app f x =>
        obtain ⟨_,fn',hf⟩ := l f fUse hi.left
        obtain ⟨_,args',hx⟩ := r (.cons x .nil) paid hi.right
        exact ⟨_,.app (by rw [flatAct]; exact parallelType sig fn f) view fn' args',Usage.add hf hx⟩
      | beta t x =>
        obtain ⟨_,fn',hf⟩ := l (.lam (.same _) t) fUse hi.left
        obtain ⟨_,args',hx⟩ := r (.cons x .nil) paid hi.right
        cases args with
        | cons arg _ =>
          rw [runEmpty,id_eq] at arg
          exact (beta sig (parallelType sig fn (.lam (.same _) t)) view (parallelType sig arg x)
            fn' args' (hi.lower (Usage.add hf hx))).weaken (Usage.add hf hx)
  | pack _ view _ _ r =>
    cases use with
    | pack other paid =>
      rw [flatAct] at other
      obtain ⟨rfl,rfl,_,_⟩ := (view.symm.trans other).sigma
      cases p with
      | pack s x y =>
        obtain ⟨_,args',h⟩ := r (.cons x (.cons y .nil)) paid hi
        exact ⟨_,.pack (by rw [flatAct]; exact s.join.symm.trans view) args',h⟩
  | split subj view _ _ l _ r =>
    cases use with
    | split other alternate val body close1 close0 =>
      rw [flatAct] at other
      obtain ⟨rfl,rfl,e,f⟩ := (alternate.symm.trans ((typeUnique other subj).trans view)).sigma
      have cur := changePair sig e f body
      cases p with
      | split x _ z =>
        obtain ⟨_,val',h⟩ := l x val hi.left
        obtain ⟨_,body',k⟩ := r z cur ((hi.right.bind close1).bind close0)
        exact ⟨_,.split (by rw [flatAct]; exact parallelType sig subj x) view val' body' (fits k 1 close1) (fits k 0 close0),
          Usage.add h (down (down k))⟩
      | pair z x y =>
        obtain ⟨_,val',h⟩ := l (.pack (.same _) x y) val hi.left
        obtain ⟨_,body',k⟩ := r z cur ((hi.right.bind close1).bind close0)
        have bound := Usage.add h (down (down k))
        exact (pair sig (parallelType sig subj (.pack (.same _) x y)) view val' body'
          (fits k 1 close1) (fits k 0 close0) (hi.lower bound)).weaken bound
  | intro f tag _ r =>
    cases use with
    | intro other row paid =>
      rw [show (flat d).sig.find _ = d.find _ from rfl,f] at other; cases other
      rw [tag] at row; cases row
      cases p with
      | intro xs =>
        obtain ⟨_,args',h⟩ := r xs paid hi
        exact ⟨_,.intro f tag args',h⟩
  | elim f routes arms subj view len i motive methods l _ r =>
    cases use with
    | elim other _ _ val choices bill =>
      rw [show (flat d).sig.find _ = d.find _ from rfl,f] at other; cases other
      cases p with
      | elim a b x =>
        obtain ⟨_,val',h⟩ := l x val hi.left
        obtain ⟨_,alt,light⟩ := r (zipPar b _ _) choices fun _ m => hi.right.arm (bill.pays m)
        exact ⟨_,.elim f routes (b.size.symm.trans arms) val' alt (light.bill bill),Usage.add h (Usage.self _)⟩
      | iota a b xs arm path _ =>
        obtain ⟨_,val',h⟩ := l (.intro xs) val hi.left
        obtain ⟨_,alt,light⟩ := r (zipPar b _ _) choices fun _ m => hi.right.arm (bill.pays m)
        obtain ⟨f',_,_,E,s,v⟩ := (parallelType sig (.elim f routes arms subj view len i motive methods) (.elim a b (.intro xs))).elimination
        cases f.symm.trans E.found
        obtain ⟨_,out,bound⟩ := payBranch sig E s v rfl val' alt (light.bill bill) arm path
        exact ⟨_,out,trans bound (Usage.add h (Usage.self _))⟩
  | nil =>
    rename_i _ _ par a _
    cases a; cases par; exact ⟨_,.nil,Usage.self _⟩
  | @cons _ _ _ _ _ b _ _ head tail =>
    rename_i _ _ par a upper
    cases par with
    | cons x xs =>
      cases a with
      | cons paid rest =>
        obtain ⟨_,rest',h⟩ := tail xs rest upper.right
        by_cases c : b.mode.consumes = true
        · obtain ⟨_,v,k⟩ := head x (paid c) (upper.left.arg c)
          exact ⟨_,.cons (fun _ => v) rest',Usage.add (scale _ k) h⟩
        · exact ⟨_,.cons (fun e => False.elim (c e)) rest',Usage.add (Usage.self _) h⟩
  | empty => rename_i _ _ par a _; cases par; cases a; exact ⟨_,.empty,.nil⟩
  | branch _ _ _ _ l r =>
    rename_i _ _ par a upper
    cases par with
    | cons x xs =>
      cases a with
      | branch scope paid rest =>
        obtain ⟨_,pay',h⟩ := l x paid (upper _ (List.mem_cons_self ..))
        obtain ⟨_,rest',k⟩ := r xs rest fun _ m => upper _ (List.mem_cons_of_mem _ m)
        exact ⟨_,.branch scope pay' rest',.cons h k⟩

theorem multiUse (sig : Tidy d) {t a t'} (j : Types d g t a) (p : Star t t') (use : Spends (flat d) g t u)
    (hi : Upper (frame d g) u) : Reduced d g t' u := by
  induction p generalizing u with
  | refl => exact ⟨_,use,Usage.self _⟩
  | cons l _ ih =>
    obtain ⟨_,s,h⟩ := parallelUse sig j l use hi
    exact (ih (parallelType sig j l) s (hi.lower h)).weaken h

#print axioms multiUse
end Param
