import JointResult

/-! Order freedom at a common argument boundary. A Job is a proof index.
The executable scheduler only needs a list of fragments in stack order. -/
namespace Schedule
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena
open YutaUsage (Grant)

structure Job where
  mode : Grant
  term : Expr
  code : Option Tree
  cost : Uses

def Good (d : Param.Column) (g : Ctx) (j : Job) : Prop :=
  match j.code with
  | none => j.mode.live = false
  | some e => j.mode.live = true ∧ Paid d g j.term e j.cost

def charge (j : Job) := times j.mode.weight j.cost
def bill : List Job → Uses
  | [] => zero
  | j::js => plus (charge j) (bill js)

def trees : List Job → Trees
  | [] => .nil
  | j::js => match j.code with
    | none => trees js
    | some t => .cons t (trees js)

variable {d : Param.Column} {g : Ctx} {ms : List Grant} {xs : List Expr}
  {ts : Trees} {u : Uses} {js ks : List Job}

theorem extract (p : PaidArgs d g ms xs ts u) :
    ∃ js : List Job, js.map Job.mode = ms ∧ js.map Job.term = xs ∧
      trees js = ts ∧ bill js = u ∧ ∀ j ∈ js, Good d g j := by
  induction p using PaidArgs.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True) with
  | nil => exact ⟨[],rfl,rfl,rfl,rfl,by simp⟩
  | @skip _ _ _ _ _ m x w off _ ih =>
    obtain ⟨l,rfl,rfl,rfl,rfl,all⟩ := ih
    refine ⟨⟨m,x,none,w⟩::l,rfl,rfl,rfl,rfl,?_⟩
    exact List.forall_mem_cons.mpr ⟨off,all⟩
  | @keep _ x e w _ _ _ _ m on p _ _ ih =>
    obtain ⟨l,rfl,rfl,rfl,rfl,all⟩ := ih
    refine ⟨⟨m,x,some e,w⟩::l,rfl,rfl,rfl,rfl,?_⟩
    exact List.forall_mem_cons.mpr ⟨by exact And.intro on p,all⟩
  | _ => trivial

theorem assemble (all : ∀ j ∈ js, Good d g j) :
    PaidArgs d g (js.map Job.mode) (js.map Job.term) (trees js) (bill js) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp all
    rcases j with ⟨m,x,_|e,w⟩
    · exact .skip ok (ih rest)
    · simp only [Good] at ok
      exact .keep ok.1 ok.2 (ih rest)

def reads (j : Job) (i : Nat) := match j.code with
  | none => false
  | some e => e.reads i

theorem reads_cons (j : Job) (js : List Job) (i : Nat) :
    (trees (j::js)).reads i = (reads j i || (trees js).reads i) := by
  rcases j with ⟨_,_,_|e,_⟩ <;> rfl

theorem invariant (p : js.Perm ks) :
    bill js = bill ks ∧ (trees js).reads = (trees ks).reads := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons j _ ih => exact ⟨by rw [bill,bill,ih.1],by funext; rw [reads_cons,reads_cons,ih.2]⟩
  | swap x y l =>
    refine ⟨plusLeft _ _ _,?_⟩
    funext i
    simp only [reads_cons]
    cases reads x i <;> cases reads y i <;> simp
  | trans _ _ h k => exact ⟨h.1.trans k.1,h.2.trans k.2⟩

variable {D : Fams} {b : Book} {σ : UK3.Sub} {r : Rho}

theorem ready (p : js.Perm ks) (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (trees js).reads) :
    PaidArgs (Param.flat D.sig) g (ks.map Job.mode) (ks.map Job.term) (trees ks) (bill js) ∧
    Stock D.sig b g σ r (bill js) (trees ks).reads ∧
    burn (trees ks).reads r = burn (trees js).reads r := by
  obtain ⟨cost,use⟩ := invariant p
  refine ⟨?_,use ▸ st,by rw [use]⟩
  rw [cost]
  exact assemble fun j m => all j (p.mem_iff.mpr m)

theorem split (l q : List Job) :
    bill (l ++ q) = plus (bill l) (bill q) ∧
    (trees (l ++ q)).reads = fun i => (trees l).reads i || (trees q).reads i := by
  induction l with
  | nil => exact ⟨(zeroPlus _).symm,by funext; rfl⟩
  | cons j l ih =>
    constructor
    · simp only [List.cons_append,bill,ih.1,plusAssoc]
    · funext i
      simp only [List.cons_append,reads_cons,ih.2,Bool.or_assoc]

-- In every partition of a legal order, an overlapping read must be reusable.
-- The same partition admits either order of debiting ownership rights.
theorem independent {l q : List Job} (order : js.Perm (l ++ q))
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (st : Stock D.sig b g σ r (bill js) (trees js).reads) :
    (∀ i, (trees l).reads i = true → (trees q).reads i = true →
      ∃ x, r[i]? = some (some x) ∧ x.mode = reuse) ∧
    ∀ f,
      (Conserve.due f (bill js) r).Perm
        (Conserve.due f (bill l) r ++ Conserve.due f (bill q) r) := by
  have al := assemble (js := l) (fun j m => all j (order.mem_iff.mpr (List.mem_append_left _ m)))
  have aq := assemble (js := q) (fun j m => all j (order.mem_iff.mpr (List.mem_append_right _ m)))
  obtain ⟨c,z⟩ := invariant order
  obtain ⟨a,u⟩ := split l q
  rw [c,a,z,u] at st
  rw [c,a]
  exact Conserve.siblings al.tracks aq.tracks st

-- One normal form per input term, independent of evaluation order and allocation.
noncomputable def normalOf (t : Expr) : Expr := by
  classical
  exact if sn : SN t then M1.Total.nf t sn else t

theorem normals {ys} (h : Compute.Stars xs ys) (ok : ∀ x ∈ xs, SN x) :
    Compute.Stars ys (xs.map normalOf) := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys head _ ih =>
    have sn := ok x (.head _)
    have n := M1.Total.reaches sn
    refine .cons ?_ (ih fun _ m => ok _ (.tail _ m))
    rw [normalOf,dite_eq_left sn]
    exact Surface.Machine.meets head n.1 n.2

theorem simulate {s h w rr out vs} (e : EvalArgs s h rr ts w out vs) :
    RunsArgs s h rr ts w out vs := by
  induction e using EvalArgs.rec
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ _ _ _ _ => True) with
  | nil =>
    refine ⟨rfl,?_⟩
    intro p g bs _ a xs tail rel lay ok
    exact ⟨a,xs,rel,lay,.refl,ok,.nil⟩
  | cons _ x xs _ => exact xs.cons x.simulate
  | _ => intros; trivial

-- The order list gives slots from the top of the final stack. Frag.args
-- evaluates the rightmost job first. An erased job generates no instructions.
def program (ts : Trees) : Program :=
  let (ops,bs) := Frag.args ts.lower [] []
  ⟨ops,bs⟩

abbrev terms (σ : UK3.Sub) (js : List Job) := (js.map Job.term).map (UK3.run σ)

def Results (σ : UK3.Sub) (js : List Job) (c : Book) (vs : List Value) :=
  ∃ ys, Compute.Stars (terms σ js) ys ∧
    Compute.Stars ys ((terms σ js).map normalOf) ∧
    vs.length = ((js.map Job.mode).filter Grant.live).length ∧
    FieldsAt c (js.map Job.mode) (paintValues (js.map Job.mode) vs) ys

-- Arbitrary open arguments, including dependent and shared reads. The
-- original substitution is fixed; no reordering of binder declarations.
theorem anyOrder (tab : Tabled D) (maps : Param.Maps D.sig σ g [])
    (all : ∀ j ∈ js, Good (Param.flat D.sig) g j)
    (ok : ∀ j ∈ js, Checked D (UK3.run σ j.term))
    (st : Stock D.sig b g σ r (bill js) (trees js).reads)
    (book : SoundBook D.sig b) (perm : js.Perm ks) :
    ∃ c vs, Ext b c ∧ SoundBook D.sig c ∧ Results σ ks c vs ∧
      RunsArgs (shareAt D.sig c.ty) b.objs r (trees ks) c.objs (burn (trees js).reads r) vs := by
  obtain ⟨paid,stock,same⟩ := ready perm all st
  have chk : ∀ x ∈ ks.map Job.term, Checked D (UK3.run σ x) := by
    intro x mem
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mem
    exact ok j (perm.mem_iff.mpr m)
  have sn : ∀ x ∈ terms σ ks, SN x := by
    intro x mem
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,ty⟩ := (chk y m).has
    exact tab.table.2.ready.strong .nil ty
  have tasks : ∀ x ∈ ks.map Job.term, Yuta.Memory.Task D (UK3.run σ x) ∧ Checked D (UK3.run σ x) :=
    fun x mem => ⟨(fullEval tab (sn _ (List.mem_map_of_mem mem))).1,chk x mem⟩
  obtain ⟨c,vs,ys,ext,sound,path,len,fields,ev⟩ := evalArgs paid maps tasks b r stock book
  exact ⟨c,vs,ext,sound,⟨ys,path,normals path sn,len,fields⟩,same ▸ simulate (ev _ _ (.refl _))⟩

-- Closed batches use exactly the existing multi-result stack loop.
def execute (sig : Param.Sig) (p : Program) (n : Nat) :=
  CommonStep.Machine.loop (Live.retire sig) p.blocks ⟨⟨0,[]⟩,[],p.entry⟩ n

def Safe (sig : Param.Sig) (p : Program) (c : Book) (vs : List Value) :=
  ∃ hist f s, Records (shareAt sig c.ty) p c.objs hist ∧
    Conserve.Conserved p hist (shareAt sig c.ty) f ∧
    Live.Sound ⟨hist,temps vs,[]⟩ s ∧ Pop.OwnedStore s ∧
    ∃ n, ∀ m ≥ n, execute sig p m = some ⟨s,temps vs,[]⟩

theorem safeRun {sig c vs} (ok : SoundBook sig c)
    (ev : RunsArgs (shareAt sig c.ty) [] [] ts c.objs [] vs) : Safe sig (program ts) c vs := by
  let p := program ts
  have win : Window p [] (Frag.args ts.lower [] []).2 := fun _ _ _ => rfl
  obtain ⟨a,ys,rel,_,fix,_,path⟩ := ev.2 p [] [] win [] [] []
    ⟨rfl,by simp [Records]⟩ ⟨.nil,by simp⟩ (by simp [SlotsOK])
  have eq := List.length_eq_zero_iff.mp fix.size
  subst ys
  simp only [List.append_nil] at path
  have tr : Path (shareAt sig c.ty) p.blocks (start p) ⟨a,temps vs,[]⟩ := path
  let init : Pop.Store := ⟨0,[]⟩
  have cov : Live.Sound (start p) init :=
    ⟨fun _ => False,⟨.nil,rfl,by simp⟩,by simp [Live.Holds,start,vals]⟩
  have valid : Arena.Valid (start p) := by simp [Arena.Valid,start,Ordered,Arena.Below,vals]
  have own : Pop.OwnedStore init := Pop.OwnedStore.empty
  obtain ⟨f,law⟩ := Flow.derive (Arena.invariant tr.trace valid).1 rel.records
  obtain ⟨n,s,sound,owned,done⟩ := Live.complete (past := []) ok.typed rel.records law tr
    (by simp [SlotsOK,start]) (by simp [Flow.Balance,Flow.issued,Flow.held,vals,start]) valid cov own rfl
  refine ⟨a,f,s,rel.records,⟨law,?_⟩,sound,owned,n,?_⟩
  · intro mid pre
    obtain ⟨_,valid',slots,past,h⟩ := Arena.Uniqueness.suffix tr rfl law valid (by simp [start,SlotsOK])
      (past := []) (by simp [Flow.Balance,Flow.issued,Flow.held,vals,start]) pre
    exact ⟨⟨past,Conserve.allIff.mpr h⟩,fun _ mem => Conserve.alias law slots valid' mem⟩
  · intro m ge
    rw [execute,CommonStep.Machine.loop]
    exact done m ge

theorem closedReads (all : ∀ j ∈ js, Good d [] j) (i : Nat) :
    (trees js).reads i = false := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp all
    rw [reads_cons,ih rest,Bool.or_false]
    rcases j with ⟨m,t,_|e,w⟩
    · rfl
    · simp only [Good] at ok
      exact ok.2.scoped i (Nat.zero_le _)

theorem closed (tab : Tabled D) (all : ∀ j ∈ js, Good (Param.flat D.sig) [] j)
    (ok : ∀ j ∈ js, Checked D j.term) (perm : js.Perm ks) :
    ∃ c vs, SoundBook D.sig c ∧ Results Expr.var ks c vs ∧
      Safe D.sig (program (trees ks)) c vs := by
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have st : Stock D.sig b [] Expr.var [] (bill js) (trees js).reads := by
    refine ⟨rfl,?_⟩
    intro i hit
    have none := closedReads all i
    simp [none] at hit
  obtain ⟨c,vs,_,sound,res,run⟩ := anyOrder tab (by intro i x h; simp at h) all
    (fun j m => by rw [idRun,id_eq]; exact ok j m) st (by simp [SoundBook,b]) perm
  exact ⟨c,vs,sound,res,safeRun sound run⟩

-- Match live results to their original terms. Erased fields have no slot.
def Answers (σ : UK3.Sub) (c : Book) : List Job → List Value → Prop
  | [],vs => vs = []
  | j::rest,vs =>
    if j.mode.live then
      match vs with
      | [] => False
      | v::tail =>
        (∃ w, Points c v w ∧ Star w (normalOf (UK3.run σ j.term))) ∧ Answers σ c rest tail
    else Answers σ c rest vs

theorem answer {c vs} (res : Results σ js c vs) : Answers σ c js vs := by
  obtain ⟨ys,path0,paths,len,fs⟩ := res
  clear path0
  induction js generalizing ys vs with
  | nil => simpa [Answers] using len
  | cons j js ih =>
    cases paths with
    | cons red rest =>
      cases live : j.mode.live with
      | false =>
        simp only [List.map_cons,paintValues,List.filter_cons,live,Bool.false_eq_true,↓reduceIte] at fs len
        generalize hfs : List.zipWith _ _ _ = slots at fs
        cases fs with
        | skip _ tail => subst slots; simpa [Answers,live] using ih _ rest len tail
        | keep on => simp [live] at on
      | true =>
        simp only [List.map_cons,List.filter_cons,live,↓reduceIte,List.length_cons] at len
        cases vs with
        | nil => contradiction
        | cons v vs =>
          simp only [List.map_cons,paintValues,List.filter_cons,live,↓reduceIte,List.zipWith_cons_cons] at fs
          cases fs with
          | skip off => simp [live] at off
          | keep _ point tail =>
            simp only [Answers,live,↓reduceIte]
            exact ⟨⟨_,point,red⟩,ih _ rest (Nat.succ.inj len) tail⟩

def swapTop : List Value → List Value
  | x::y::vs => y::x::vs
  | vs => vs

-- The wiring is chosen before execution. It neither tests values nor looks
-- up addresses. A backend can implement it as a permutation of operands.
theorem wiring (perm : js.Perm ks) :
    ∃ restore : List Value → List Value,
      (∀ vs, (restore vs).Perm vs) ∧
      ∀ σ c vs, Answers σ c ks vs → Answers σ c js (restore vs) := by
  induction perm with
  | nil => exact ⟨id,fun _ => .refl _,fun _ _ _ h => h⟩
  | cons j _ ih =>
    obtain ⟨f,p,q⟩ := ih
    cases on : j.mode.live with
    | false => exact ⟨f,p,fun σ c vs => by simpa only [Answers,on,Bool.false_eq_true,↓reduceIte] using q σ c vs⟩
    | true =>
      refine ⟨fun vs => match vs with | [] => [] | x::xs => x::f xs,?_,?_⟩
      · rintro (_|⟨x,xs⟩)
        · exact .nil
        · exact .cons x (p xs)
      · intro σ c vs
        cases vs <;> simp only [Answers,on,↓reduceIte]
        · exact id
        · exact fun h => ⟨h.1,q σ c _ h.2⟩
  | swap x y tail =>
    by_cases both : x.mode.live = true ∧ y.mode.live = true
    · refine ⟨swapTop,?_,?_⟩
      · rintro (_|⟨a,_|⟨b,vs⟩⟩) <;> first | exact .refl _ | exact .swap _ _ _
      · intro σ c vs
        rcases vs with _|⟨a,_|⟨b,vs⟩⟩ <;> simp only [Answers,both.1,both.2,↓reduceIte,swapTop]
        all_goals grind
    · refine ⟨id,fun _ => .refl _,?_⟩
      intro σ c vs
      cases hx : x.mode.live <;> cases hy : y.mode.live <;> cases vs <;>
        simp [Answers,hx,hy] at both ⊢
  | trans _ _ left right =>
    obtain ⟨f,p,q⟩ := left
    obtain ⟨g,h,k⟩ := right
    exact ⟨f ∘ g,fun vs => (p _).trans (h vs),fun σ c vs z => q σ c _ (k σ c vs z)⟩

-- Generate directly from ordered modes and source terms. Neither Job.cost
-- nor the proof tree is an input to the executable function.
def emit (tab : Tabled D) (modes : List Grant) (args : List Expr)
    (ck : ∀ x ∈ args, Checked D x) : Program :=
  let cs := Direct.args modes args (fun x mem =>
    Direct.emit (Generate.ready tab) .nil x (ck x mem).has)
  let (ops,bs) := Frag.args cs.val [] []
  ⟨ops,bs⟩

theorem eraseArgs (p : PaidArgs d g ms xs ts u) :
    EraseArgs d g ms xs ts.lower := by
    induction p using PaidArgs.rec
      (motive_1 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ _ => True) with
    | nil => exact .nil
    | skip off _ ih => exact .skip off ih
    | keep on head _ _ ih => exact .keep on head.tree.lower ih
    | _ => trivial

theorem emit_eq (tab : Tabled D) (p : PaidArgs (Param.flat D.sig) [] ms xs ts u)
    (ck : ∀ x ∈ xs, Checked D x) : emit tab ms xs ck = program ts := by
  have er := eraseArgs p
  have eq := (Direct.args ms xs (fun x mem =>
    Direct.emit (Generate.ready tab) .nil x (ck x mem).has)).property (fun _ _ k => ⟨_,k,.refl _⟩) er
  unfold program
  rw [eq]; rfl

def Schedulable (D : Fams) (xs : List Expr) (u : Uses) :=
  ∃ js : List Job, js.map Job.term = xs ∧ bill js = u ∧
    (∀ j ∈ js, Good (Param.flat D.sig) [] j ∧ Checked D j.term)

theorem fromPaid (p : PaidArgs (Param.flat D.sig) [] ms xs ts u)
    (check : ∀ x ∈ xs, Checked D x) : Schedulable D xs u := by
  obtain ⟨js,_,rfl,_,rfl,good⟩ := extract p
  exact ⟨js,rfl,rfl,fun j m => ⟨good j m,check _ (List.mem_map_of_mem m)⟩⟩

-- The enclosing typing derivation already discharges the child checks.
theorem pack {s x y tree} (ck : Checked D (.pack s x y))
    (p : Paid (Param.flat D.sig) [] (.pack s x y) tree u) : Schedulable D [x,y] u := by
  obtain ⟨_,_,_,_,_,_,jx,jy⟩ := Param.packNeeds ck.has
  cases p with
  | imm bad => cases bad
  | pack _ args =>
    apply fromPaid args
    cases ck.shown with
    | pack _ _ sx sy _ _ =>
      intro z m
      simp at m
      rcases m with rfl|rfl
      · exact ⟨⟨_,jx⟩,sx⟩
      · exact ⟨⟨_,jy⟩,sy⟩

theorem node {k j tree} (ck : Checked D (.intro k j xs))
    (p : Paid (Param.flat D.sig) [] (.intro k j xs) tree u) : Schedulable D xs u := by
  obtain ⟨_,_,_,_,args,_⟩ := ck.has.choose_spec.form
  cases p with
  | imm bad => cases bad
  | intro _ _ pay =>
    apply fromPaid pay
    cases ck.shown with
    | intro _ _ sh _ _ => exact fun x m => ⟨Param.instHas args _ m,sh _ m⟩

-- For each permitted order the output wiring is fixed in advance.
theorem schedule (tab : Tabled D) (source : Schedulable D xs u) :
    ∃ js : List Job, js.map Job.term = xs ∧ bill js = u ∧
      ∀ ks, js.Perm ks →
      ∃ (ck : ∀ x ∈ ks.map Job.term, Checked D x) (restore : List Value → List Value),
        (∀ vs, (restore vs).Perm vs) ∧
        ∃ c vs, SoundBook D.sig c ∧ Answers Expr.var c js (restore vs) ∧
          Safe D.sig (emit tab (ks.map Job.mode) (ks.map Job.term) ck) c vs := by
  obtain ⟨l,rfl,rfl,ok⟩ := source
  refine ⟨l,rfl,rfl,?_⟩
  intro ks perm
  have ck : ∀ x ∈ ks.map Job.term, Checked D x := by
    intro x m
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp m
    exact (ok j (perm.mem_iff.mpr mem)).2
  obtain ⟨f,wire,back⟩ := wiring perm
  obtain ⟨c,vs,sound,res,safe⟩ := closed tab (fun j m => (ok j m).1) (fun j m => (ok j m).2) perm
  refine ⟨ck,f,wire,c,vs,sound,back _ _ _ (answer res),?_⟩
  rw [emit_eq tab (assemble (js := ks) (fun j m => (ok j (perm.mem_iff.mpr m)).1))]
  exact safe

variable {kernel : Surface.Kernel} {x ty e : Expr} {o : Fused.Output}

-- Any finite, legal kernel reduction prefix. The program may be different
-- at every cut. Its meaning is compared to the single original Fused output.
theorem anyCut (hit : Fused.compile kernel x ty = some o)
    (path : Star (Generate.Entry kernel x) e) :
    let ok := Fused.certified hit
    let p := Direct.compileAt ok.2.1 ok.1 e path
    (∃ s v n, ∀ m ≥ n, CommonStep.Machine.run (Live.retire kernel.fams.sig) p m = some (s,v)) ∧
    ∀ n s v, CommonStep.Machine.run (Live.retire kernel.fams.sig) p n = some (s,v) →
      Conserve.Scoped s v ∧ ∃ w, Live.ResultOf kernel.fams.sig p s v w ∧
        Star (Generate.Entry kernel x) w ∧ Star w (o.normalize ()) := by
  obtain ⟨whole,ok,cert⟩ := Fused.certified hit
  let tr := Generate.deriveAt ok whole e path
  obtain ⟨u,_,paid⟩ := tr.property
  have gen : Prepared kernel x ty tr.val := ⟨whole,ok,e,u,path,paid⟩
  dsimp only
  rw [Direct.at_eq]
  simp only [CommonStep.Machine.run]
  constructor
  · obtain ⟨s,v,_,_,n,_,_⟩ := Live.checked gen
    exact ⟨s,v,n⟩
  · intro n s v h
    obtain ⟨sc,w,nf,rep,red,last,k,done⟩ := Conserve.successFrom gen h
    have sn := kernel.log.tabled.table.2.ready.strong
      (kernel.module.eq ▸ kernel.module.known : Known kernel.fams (scope kernel.module.items)).formed
      cert.inferred
    rw [cert.normal sn,M1.Total.agrees sn (done k (Nat.le_refl _))]
    exact ⟨sc,w,rep,red,last⟩

theorem atConstructor (hit : Fused.compile kernel x ty = some o)
    (path : Star (Generate.Entry kernel x) e) :
    ∃ u, Param.Spends (Param.flat kernel.fams.sig) [] e u ∧
      (∀ s l r, e = .pack s l r → Schedulable kernel.fams [l,r] u) ∧
      (∀ k j args, e = .intro k j args → Schedulable kernel.fams args u) := by
  obtain ⟨whole,ok,_⟩ := Fused.certified hit
  have ck := (Generate.atCut ok whole path).1
  obtain ⟨u,sp,paid⟩ := (Generate.deriveAt ok whole e path).property
  refine ⟨u,sp,?_,?_⟩
  · rintro s l r rfl; exact pack ck paid
  · rintro k j args rfl; exact node ck paid

#print axioms independent
#print axioms anyOrder
#print axioms safeRun
#print axioms schedule
#print axioms anyCut
#print axioms atConstructor
end Schedule
