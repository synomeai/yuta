import RecursiveRelease

namespace InlineRelease
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena Arena.Pop Arena.Live
open Arena.OriginDrop
open Arena.Lifetime (inputs)
open ReadSub (Need Route keeps)
open BindingRelease (locations issued ScopeCode)
open ContextRelease (routes touches)

-- A statically bound operand, never an instruction offset. The release
-- continuation runs only after a successful return with a value on top.
abbrev Machine := Arena.Frame Store
abbrev Loc := Nat → Nat
-- A structure keeps the compiler from eta-expanding lower into the runtime.
structure Cleanup where
  exec : Loc → Machine → Option Machine
instance : CoeFun Cleanup (fun _ => Loc → Machine → Option Machine) := ⟨Cleanup.exec⟩
abbrev Guard := Route → Bool

def skip : Cleanup := ⟨fun _ y => some y⟩

def free (j : Nat) (next : Cleanup) : Cleanup := ⟨fun loc y => do
  let v::tail := y.stack | none
  let z ← dropOwner ⟨y.store,v::loan (loc j)::tail,.drop 1::y.code⟩
  next loc z⟩

-- Specialize the instruction stream before the runtime receives loc.
@[noinline] def lower (ρ : ReadSub.Sub) (take : Guard) : List Nat → Cleanup
  | [] => skip
  | j::js =>
    let tail := lower ρ take js
    if take (ρ j) then free j tail else tail

@[noinline] def emit (sc : ScopeCode) (take : Guard) :=
  lower (routes sc) take (issued sc)

-- The reference list is ghost data.
noncomputable def chosen (sc : ScopeCode) (take : Guard) :=
  (issued sc).filter fun j => take (routes sc j)

theorem lowerEq (ρ take ids loc s v tail ops) :
    lower ρ take ids loc ⟨s,v::tail,ops⟩ =
      some ⟨ReadSub.execute (ids.filter fun j => take (ρ j)) loc s,v::tail,ops⟩ := by
  induction ids generalizing s with
  | nil => rfl
  | cons j js ih =>
    cases h : take (ρ j) with
    | false => simp [lower,h,ih]
    | true =>
      simp only [lower,h,ite_true,List.filter_cons]
      exact ih (Live.release s (loc j))

theorem emitEq (sc take loc s v tail ops) :
    emit sc take loc ⟨s,v::tail,ops⟩ =
      some ⟨ReadSub.execute (chosen sc take) loc s,v::tail,ops⟩ :=
  lowerEq ..

-- The child that still reads through any alias takes the entire ticket.
def beforeNext (g : Guard) (n : Need) : Guard :=
  fun path => !(touches n.use path) && g path
def inNext (g : Guard) (n : Need) : Guard :=
  fun path => touches n.use path && g path
def close (n : Need) : Guard := fun path => !(keeps n path)

theorem partition (sc g n) :
    (chosen sc (inNext g n) ++ chosen sc (beforeNext g n)).Perm (chosen sc g) := by
  have p := List.filter_append_perm (fun j => touches n.use (routes sc j)) (chosen sc g)
  simpa only [chosen,List.filter_filter,inNext,beforeNext] using p

theorem earlyEq (sc p q) :
    chosen sc (beforeNext (close (ReadSub.join p q)) q) = ContextRelease.early p q sc := by
  simp only [chosen,beforeNext,close,ContextRelease.early,ContextRelease.candidates,
    ReadSub.drops,List.filter_filter]
theorem lateEq (sc p q) :
    chosen sc (inNext (close (ReadSub.join p q)) q) = ContextRelease.later p q sc := by
  simp only [chosen,inNext,close,ContextRelease.later,ContextRelease.candidates,
    ReadSub.drops,List.filter_filter]

-- Statically emit a return continuation for an ordinary machine fragment.
abbrev Exec := Loc → Stack → Store → Nat → Option Machine
structure UnitCode where
  blocks : Blocks
  exec : Exec

def directProgram (q : ReadSub.Output) (r : Rho) (bs : Blocks) : Program :=
  let env := selectEnv q.rights.use r
  let (ops,blocks) := q.frag.code (Yuta.Memory.dense env) bs
  ⟨ops ++ Frag.cleanup (env.filterMap id).length,blocks⟩

theorem programEq (q r bs) : directProgram q r bs = StockRoute.program q r bs := rfl

@[noinline] def attach (program : Program) (args : Stack) (cleanup : Cleanup) : UnitCode :=
  ⟨program.blocks,fun loc rest s fuel => do
    let y ← OriginDrop.run program.blocks ⟨s,args ++ rest,program.entry⟩ fuel
    cleanup loc y⟩

def leaf (q : ReadSub.Output) (sc : ScopeCode) (r : Rho) (bs : Blocks) (g : Guard) : UnitCode :=
  attach (directProgram q r bs) (inputs q.rights.use r) (emit sc g)

-- No positions to link. A returned value from the first fragment becomes
-- a stack root while the second runs.
def seqCode (x y : UnitCode) (q : Need) (r : Rho) : UnitCode :=
  ⟨y.blocks,fun loc rest s fuel => do
    let mid ← x.exec loc (inputs q.use r ++ rest) s fuel
    let v::_ := mid.stack | none
    y.exec loc (ret v.val::rest) mid.store fuel⟩

def two (p q : ReadSub.Output) (sc : ScopeCode) (r : Rho) (bs : Blocks) :=
  let g := close (ReadSub.join p.rights q.rights)
  let x := leaf p sc r bs (beforeNext g q.rights)
  let y := leaf q sc r x.blocks (inNext g q.rights)
  seqCode x y q.rights r

-- No successful empty-stack premise is needed for the compiler. For the
-- simulation, the reference run supplies the returned value.
theorem leafEq {q sc r bs g loc rest s fuel post v tail ops}
    (h : (ContextRelease.phase q r bs rest (chosen sc g)).run loc s fuel =
      some ⟨post,v::tail,ops⟩) :
    (leaf q sc r bs g).exec loc rest s fuel = some ⟨post,v::tail,ops⟩ := by
  unfold ReadSub.Plan.run ReadSub.finishRun ContextRelease.phase at h
  simp only [leaf,attach,programEq]
  cases e : OriginDrop.run (StockRoute.program q r bs).blocks
      ⟨s,inputs q.rights.use r ++ rest,(StockRoute.program q r bs).entry⟩ fuel with
  | none => simp [e] at h
  | some z =>
    rcases z with ⟨st,stk,code⟩
    simp [e] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact emitEq ..

theorem twoEq {p q sc vs r bs rest s fuel post v tail ops}
    (h : ContextRelease.run p q sc vs r bs rest s fuel = some ⟨post,v::tail,ops⟩) :
    (two p q sc r bs).exec (locations vs) rest s fuel = some ⟨post,v::tail,ops⟩ := by
  unfold ContextRelease.run at h
  cases e : (ContextRelease.first p q sc r bs rest).run (locations vs) s fuel with
  | none => simp [e] at h
  | some y =>
    rcases y with ⟨mid,stack,code⟩
    cases stack with
    | nil => simp [e] at h
    | cons x xs =>
      simp only [e] at h
      unfold ContextRelease.first at e
      rw [← earlyEq] at e
      have a := leafEq e
      change (ContextRelease.phase q r (StockRoute.program p r bs).blocks (ret x.val::rest)
        (ContextRelease.later p.rights q.rights sc)).run (locations vs) mid fuel = _ at h
      rw [← lateEq] at h
      simp only [two,seqCode,a]
      exact leafEq h


variable {D : Fams} {g : Ctx} {u v : Uses} {σ : UK3.Sub} {b : Book}
    {a : History} {xs : ScopeCode} {vs : List Value} {store : Store} {r : Rho}
    {rest : Stack} {bs : Blocks} {H : Owner.Memory} {L : Owner.Tickets}
    {t e : Expr} {tr tr' : Tree}

def single (q : ReadSub.Output) (sc : ScopeCode) (r : Rho) (bs : Blocks) :=
  leaf q sc r bs (close q.rights)

theorem singleOK {c : ReadSub.Code D.sig g t}
    (ok : StockRoute.Ready (D := D) c u tr σ b r a bs rest store H L)
    (prior : BindingRelease.Valid xs vs a r rest store) :
    let q := ReadSub.emit c
    ∃ b' x w z post h l N,
      Star (UK3.run σ t) w ∧ Points b' x w ∧
      Sound (resumed z x rest []) post ∧ Owner.Tracks post h l ∧
      (∀ i ∈ (chosen xs (close q.rights)).map (locations vs),
        ∀ d, Trace (single q xs r bs).blocks (resumed z x rest []) d → ¬Visible d i) ∧
      ∀ n ≥ N, (single q xs r bs).exec (locations vs) rest store n =
        some (Pop.frame post (resumed z x rest [])) := by
  intro q
  obtain ⟨b',x,w,z,pre,h,l,N,red,pt,_,sound,track,future,run⟩ :=
    BindingRelease.finish ok prior
  refine ⟨b',x,w,z,_,_,_,N,red,pt,sound,track,future,?_⟩
  intro n hn
  exact leafEq (q := q) (g := close q.rights) (sc := xs) (r := r) (bs := bs)
    (rest := rest) (run n hn)

theorem checked (c : ReadSub.Code D.sig g t) (d : ReadSub.Code D.sig g e)
    (tab : Tabled D) (left : Paid (Param.flat D.sig) g t tr u)
    (right : Paid (Param.flat D.sig) g e tr' v)
    (stock : Stock D.sig b g σ r (plus u v) (fun k => tr.reads k || tr'.reads k))
    (maps : Param.Maps D.sig σ g []) (book : SoundBook D.sig b)
    (ct : Checked D (UK3.run σ t)) (ce : Checked D (UK3.run σ e))
    (ord : Ordered a) (initial : Sound ⟨a,r.filterMap id ++ rest,[]⟩ store)
    (link : Corresponds (shareAt D.sig b.ty) ⟨[],bs⟩ b.objs a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest)
    (own : Owner.Tracks store H L) (prior : BindingRelease.Valid xs vs a r rest store) :
    let p := ReadSub.emit c
    let q := ReadSub.emit d
    let loc := locations vs
    ∃ b' x y w w' z z' mid post h l N,
      Star (UK3.run σ t) w ∧ Star (UK3.run σ e) w' ∧
      Points b' x w ∧ Points b' y w' ∧
      Sound (resumed z x (inputs q.rights.use r ++ rest) []) mid ∧
      Sound (resumed z' y (ret x::rest) []) post ∧ Owner.Tracks post h l ∧
      (∀ i, i < store.next → l i =
        if i ∈ (ContextRelease.candidates p.rights q.rights xs).map loc then none else L i) ∧
      ∀ n ≥ N, (two p q xs r bs).exec loc rest store n =
        some (Pop.frame post (resumed z' y (ret x::rest) [])) := by
  intro p q loc
  obtain ⟨b',x,y,w,w',z,z',mid,post,h,l,N,red,red',pt,pt',sm,sp,own',ticket,run⟩ :=
    ContextRelease.checked c d tab left right stock maps book ct ce ord initial link caller own prior
  refine ⟨b',x,y,w,w',z,z',mid,post,h,l,N,red,red',pt,pt',sm,sp,own',ticket,?_⟩
  intro n hn
  exact twoEq (p := p) (q := q) (sc := xs) (r := r) (bs := bs) (vs := vs)
    (rest := rest) (run n hn)

-- The arguments arrive in evaluation order (right, then left).
def pack (c : UnitCode) : UnitCode :=
  ⟨c.blocks,fun loc rest s fuel => do
    let y ← c.exec loc rest s fuel
    dispatch sparse c.blocks {y with code := [.pack linear linear]}⟩

def packed (z : History) (x y : Value) (tail : Stack) : Config :=
  resumed (z ++ [(.pair,[ret y,ret x])]) (.ptr z.length) tail []

theorem packOK {z x y post h l} (c : UnitCode) (loc : Loc) (tail : Stack)
    (live : Sound (resumed z y (ret x::tail) []) post)
    (own : Owner.Tracks post h l)
    {initial fuel}
    (run : c.exec loc tail initial fuel = some (Pop.frame post (resumed z y (ret x::tail) []))) :
    ∃ h' l', let s := push post (.pair,[ret y,ret x])
             Sound (packed z x y tail) s ∧ Owner.Tracks s h' l' ∧
             (pack c).exec loc tail initial fuel = some (Pop.frame s (packed z x y tail)) := by
  let start := resumed z y (ret x::tail) [.pack linear linear]
  have step : Rule c.blocks start (packed z x y tail) :=
    Rule.new (args := [ret y,ret x]) (xs := tail) (a := z) (ops := []) .pack rfl
      (by simp [ret]; decide)
  have before : Sound start post := live
  obtain ⟨s,_,eq,safe⟩ := Live.advance step before
  have size := (exactGuard live).size
  have raw : dispatch sparse c.blocks (Pop.frame post start) =
      some (Pop.frame (push post (.pair,[ret y,ret x])) (packed z x y tail)) := by
    change some (Arena.Frame.mk (push post (.pair,[ret y,ret x])) (ret (.ptr post.next)::tail) []) = _
    rw [size]; rfl
  have same := congrArg Arena.Frame.store (Option.some.inj (eq.symm.trans raw))
  change s = push post (.pair,[ret y,ret x]) at same
  subst s
  obtain ⟨h',l',_,track⟩ := Owner.fresh (exactGuard live).sorted own (.pair,[ret y,ret x])
  refine ⟨h',l',safe,track,?_⟩
  simp only [pack,run]
  exact raw

-- Reuse the typed pair target. No inspection of syntax or generated opcodes.
def compilePair (q : ContextRelease.Two) (sc : ScopeCode) (r : Rho) (bs : Blocks) :=
  pack (two q.2 q.1 sc r bs)

def build (d : Surface.Kernel) (params : List Binder) (body ty : Expr) :=
  (ContextRelease.build d params body ty).map compilePair

theorem buildOK {d params body ty f} (hit : build d params body ty = some f) :
    ∃ q, ContextRelease.Certified d.fams (ReadSub.under (OneContext.scope d.module.items)
      (params.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩))
      (d.writeAt params.length body) (d.writeAt params.length ty) q ∧ compilePair q = f := by
  obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨q,ContextRelease.buildOK found,rfl⟩


theorem pairChecked (c : ReadSub.Code D.sig g t) (d : ReadSub.Code D.sig g e)
    (tab : Tabled D) (left : Paid (Param.flat D.sig) g t tr u)
    (right : Paid (Param.flat D.sig) g e tr' v)
    (stock : Stock D.sig b g σ r (plus u v) (fun k => tr.reads k || tr'.reads k))
    (maps : Param.Maps D.sig σ g []) (book : SoundBook D.sig b)
    (ct : Checked D (UK3.run σ t)) (ce : Checked D (UK3.run σ e))
    (ord : Ordered a) (initial : Sound ⟨a,r.filterMap id ++ rest,[]⟩ store)
    (link : Corresponds (shareAt D.sig b.ty) ⟨[],bs⟩ b.objs a)
    (caller : SlotsOK (shareAt D.sig b.ty) rest)
    (own : Owner.Tracks store H L) (prior : BindingRelease.Valid xs vs a r rest store) :
    let p := ReadSub.emit c
    let q := ReadSub.emit d
    let loc := locations vs
    ∃ b' x y w w' z z' mid post h l N,
      Star (UK3.run σ t) w ∧ Star (UK3.run σ e) w' ∧
      Points b' x w ∧ Points b' y w' ∧
      Sound (resumed z x (inputs q.rights.use r ++ rest) []) mid ∧
      Sound (packed z' x y rest) post ∧ Owner.Tracks post h l ∧
      ∀ n ≥ N, (compilePair (q,p) xs r bs).exec loc rest store n =
        some (Pop.frame post (packed z' x y rest)) := by
  intro p q loc
  obtain ⟨b',x,y,w,w',z,z',mid,s,h,l,N,red,red',pt,pt',sm,sp,track,_,run⟩ :=
    checked c d tab left right stock maps book ct ce ord initial link caller own prior
  have packAt := fun n hn => packOK (two p q xs r bs) loc rest sp track (run n hn)
  obtain ⟨h',l',safe,owns,_⟩ := packAt N (Nat.le_refl _)
  refine ⟨b',x,y,w,w',z,z',mid,_,h',l',N,red,red',pt,pt',sm,safe,owns,?_⟩
  intro n hn
  obtain ⟨_,_,_,_,done⟩ := packAt n hn
  exact done

-- General unnumbered linker. A destination can plug cleanup into its
-- current return continuation. The reference stream is proof-only.
namespace Link
open ReadSub (bind both)
abbrev Row := ReadSub.Mask
abbrev Test := Row → Guard
abbrev Sink := Cleanup → UnitCode → UnitCode
structure Pass where
  carry : Test → Guard → Guard
  put : Test → Guard → ScopeCode → Sink → UnitCode → UnitCode

def idle : Pass := ⟨fun _ g => g, fun _ _ _ _ c => c⟩
def one (m : Row) : Pass where
  carry t g := fun path => !(t m path) && g path
  put t g sc sink := sink (emit sc (fun path => t m path && g path))
def seqP (p q : Pass) : Pass where
  carry t := p.carry t ∘ q.carry t
  put t g sc sink c := q.put t g sc sink (p.put t (q.carry t g) sc sink c)
def underRow (f : Row → Row) (p : Pass) : Pass :=
  ⟨fun t => p.carry (t ∘ f),fun t => p.put (t ∘ f)⟩

structure Out where
  result : Need
  pass : Pass

def finish (x : Out) := seqP x.pass (one (x.result.ask true))

def protect (x : Out) (later : Row) :=
  underRow (fun m => both m later) (finish x)
def serial (x y : Out) :=
  seqP (protect x y.result.use) (protect y (x.result.ask true))
def splitP (x t : Out) :=
  seqP (protect x (bind t.result.use 2))
    (underRow (fun m => both (x.result.ask true) (bind m 2)) (finish t))

def alg : Fused.Algebra where
  Term := Out
  Args := Out
  Arms := Row
  Result := Out
  var j := ⟨ReadSub.alg.var j,idle⟩
  imm := ⟨ReadSub.alg.imm,idle⟩
  fn k m src t := ⟨ReadSub.alg.fn k m src t.result,idle⟩
  call f xs := ⟨ReadSub.alg.call f.result xs.result,serial xs f⟩
  pair b c xs := ⟨ReadSub.alg.pair b c xs.result,finish xs⟩
  node k j ms xs := ⟨ReadSub.alg.node k j ms xs.result,finish xs⟩
  split b c x t := ⟨ReadSub.alg.split b c x.result t.result,splitP x t⟩
  dispatch k x bs := ⟨ReadSub.alg.dispatch k x.result bs,protect x bs⟩
  nil := ⟨ReadSub.alg.nil,idle⟩
  cons x xs := ⟨ReadSub.alg.cons x.result xs.result,serial xs x⟩
  empty := ReadSub.zero
  branch ms bits x xs := ReadSub.alg.branch ms bits x.result xs
  finish := id


def weave (p : Pass) (t : Test) (g : Guard) (sc : ScopeCode) (sink : Sink)
    (c : UnitCode) : UnitCode :=
  p.put t g sc sink (sink (emit sc (p.carry t g)) c)

def link (o : Out) (sc : ScopeCode) (sink : Sink) (c : UnitCode) :=
  weave o.pass (fun m => keeps (ReadSub.fixed o.result.use m)) (close o.result) sc sink c

noncomputable def fold : List Row → Pass
  | [] => idle
  | m::ms => seqP (one m) (fold ms)
noncomputable def spec (p : RecursiveRelease.Plan) : Out := ⟨p.result,fold p.rows⟩

theorem cat (ms ns) : fold (ms ++ ns) = seqP (fold ms) (fold ns) := by
  induction ms with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,fold,fold,ih]; rfl

theorem mapped (f : Row → Row) (ms) :
    fold (ms.map f) = underRow f (fold ms) := by
  induction ms with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,fold,fold,ih]; rfl

theorem endRow (p : RecursiveRelease.Plan) : fold p.all = finish (spec p) := by
  rw [RecursiveRelease.Plan.all,cat]; rfl

theorem saved (p : RecursiveRelease.Plan) (m) : fold (RecursiveRelease.protect p m) = protect (spec p) m := by
  rw [RecursiveRelease.protect,mapped,endRow]; rfl
theorem serialEq (p q : RecursiveRelease.Plan) : fold (RecursiveRelease.serial p q) = serial (spec p) (spec q) := by
  rw [RecursiveRelease.serial,cat,saved,saved]; rfl
theorem splitEq (p q : RecursiveRelease.Plan) : fold (RecursiveRelease.splitRows p q) = splitP (spec p) (spec q) := by
  rw [RecursiveRelease.splitRows,cat,saved,mapped,endRow]; rfl

noncomputable abbrev term (t : Tree) : Out := alg.eval t
noncomputable abbrev args (t : Trees) : Out := alg.args t
noncomputable abbrev arms (t : Methods) : Row := alg.arms t

mutual
theorem fusion (t : Tree) : term t = spec (RecursiveRelease.term t) := by
  cases t with
  | var | imm => rfl
  | fn k m a e t =>
    change alg.fn k m (fun _ => (a,e)) (term t) = _
    rw [fusion t]; rfl
  | call f xs =>
    change alg.call (term f) (args xs) = _
    rw [fusion f,fusionArgs xs]
    exact congrArg (Out.mk _) (serialEq (RecursiveRelease.args xs) (RecursiveRelease.term f)).symm
  | pair b c xs =>
    change alg.pair b c (args xs) = _
    rw [fusionArgs xs]
    exact congrArg (Out.mk _) (endRow (RecursiveRelease.args xs)).symm
  | node k j ms xs =>
    change alg.node k j ms (args xs) = _
    rw [fusionArgs xs]
    exact congrArg (Out.mk _) (endRow (RecursiveRelease.args xs)).symm
  | split b c x t =>
    change alg.split b c (term x) (term t) = _
    rw [fusion x,fusion t]
    exact congrArg (Out.mk _) (splitEq (RecursiveRelease.term x) (RecursiveRelease.term t)).symm
  | dispatch k x bs =>
    change alg.dispatch k (term x) (arms bs) = _
    rw [fusion x,fusionArms bs]
    exact congrArg (Out.mk _) (saved (RecursiveRelease.term x) (RecursiveRelease.arms bs).uses).symm
theorem fusionArgs (xs : Trees) : args xs = spec (RecursiveRelease.args xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change alg.cons (term x) (args xs) = _
    rw [fusion x,fusionArgs xs]
    exact congrArg (Out.mk _) (serialEq (RecursiveRelease.args xs) (RecursiveRelease.term x)).symm
theorem fusionArms (bs : Methods) : arms bs = (RecursiveRelease.arms bs).uses := by
  cases bs with
  | nil => rfl
  | cons ms bits x xs =>
    change alg.branch ms bits (term x) (arms xs) = _
    rw [fusion x,fusionArms xs]; rfl
end



noncomputable def reference (ids : List Nat) : Cleanup := ids.foldr free skip
theorem referenceEq (ρ take js) :
    lower ρ take js = reference (js.filter fun j => take (ρ j)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases h : take (ρ j) <;> simp [lower,h,ih,reference]

theorem atReturn (sc g) : emit sc g = reference (chosen sc g) := referenceEq ..

-- This foldr, like batches, occurs only in the equality specification.
theorem weaveEq (ms : List Row) (u : Row) (g : Guard) (sc sink c) :
    weave (fold ms.reverse) (fun m => keeps (ReadSub.fixed u m)) g sc sink c =
      (RecursiveRelease.batches u (routes sc) ms (chosen sc g)).foldr
        (fun ids out => sink (reference ids) out) c := by
  induction ms generalizing g with
  | nil =>
    change sink (emit sc g) c = sink (reference (chosen sc g)) c
    rw [atReturn]
  | cons m ms ih =>
    let live := keeps (ReadSub.fixed u m)
    let yes : Guard := fun p => live p && g p
    let no : Guard := fun p => !live p && g p
    rw [List.reverse_cons,cat,RecursiveRelease.batches,List.foldr_cons]
    change sink (emit sc yes) (weave (fold ms.reverse) (fun n => keeps (ReadSub.fixed u n))
      no sc sink c) = _
    rw [atReturn,ih]
    simp only [chosen,List.filter_filter,yes,no,live]

theorem exactStream (t sc sink c) :
    link (term t) sc sink c =
      (RecursiveRelease.schedule (RecursiveRelease.term t) sc).foldr
        (fun ids out => sink (reference ids) out) c := by
  rw [fusion]
  have eq := weaveEq (RecursiveRelease.term t).rows.reverse
    (RecursiveRelease.term t).result.use (close (RecursiveRelease.term t).result) sc sink c
  rw [List.reverse_reverse] at eq
  exact eq

def Local (s : Param.Sig) (t : Tree) :=
  RecursiveRelease.Local s t ∧ ∀ sc sink c,
    link (term t) sc sink c =
      (RecursiveRelease.schedule (RecursiveRelease.term t) sc).foldr
        (fun ids out => sink (reference ids) out) c
def All (s : Param.Sig) (t : Tree) := Local s t ∧ RecursiveRelease.Rules (Local s) t
theorem allPaid {s g e u} (p : Paid (Param.flat s) g e tr u) : All s tr :=
  ⟨⟨RecursiveRelease.localOK p,exactStream tr⟩,RecursiveRelease.recursive _ p
    (fun h => ⟨RecursiveRelease.localOK h,exactStream _⟩)⟩

theorem project (t : Tree) : (term t).result = ReadSub.need t := by
  rw [fusion]; exact RecursiveRelease.project t

abbrev backend := Fused.Algebra.machine.product alg
abbrev target := Fused.runtime backend
abbrev Code := Fused.Code backend
structure Output where
  frag : Frag
  out : Out

def output {s g t} (c : Code s g t) : Output :=
  let q : Frag × Out := c.gen id
  ⟨q.1,q.2⟩

def erase {s g t} (c : Code s g t) : ReadSub.Code s g t where
  gen r := ((c.gen r).1, (c.gen r).2.result)
  correct := by
    intro r h t maps tree
    rw [Fused.Algebra.product_eval,← c.correct maps tree,Fused.Algebra.product_eval,project]

theorem emitted {s g t u} (c : Code s g t) (p : Paid (Param.flat s) g t tr u) :
    output c = ⟨tr.lower,term tr⟩ := by
  rw [output,← c.atId p.tree,Fused.Algebra.product_eval,Fused.Algebra.lower]

open Param
open ReadSub (Funded)
variable {D : Fams} {S : Scope}
def compile {D : Fams} {S : Scope} (tab : Tabled D) (n : Known D S)
    (env : WalkWith.Bindings (Fused.Code backend) D.sig S) (t a : Expr) : Option Output :=
  match Fused.check (src := target) tab n env t a with
  | .no _ => none
  | .yes o => some (output o.term)
def visit {S : Scope} (tab : Tabled D) (ctx : Fused.Context target D S)
    (body result : Expr) : List Binder → Option Output
  | [] => compile tab ctx.known ctx.env body result
  | b::bs =>
    let ok := tab.table.2.ready
    match (OneContext.walk ok ctx.known b.ty).sorted ok ctx.known.formed with
    | .no _ => none
    | .yes ty _ l j =>
      let x := Binder.mk b.mode ty.out
      match asksR ok ctx.known.formed x ⟨l,j⟩, Via.existsR (ty.use false) with
      | .isTrue _,.isTrue _ =>
        visit tab ⟨ctx.known.bind ok x ⟨l,j⟩,WalkWith.Bindings.bind target ctx.env x⟩ body result bs
      | _,_ => none

def build (d : Surface.Kernel) (params : List Binder) (body result : Expr) : Option Output :=
  if w : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built (List.all_eq_true.mp w)
    visit tab ctx (d.writeAt params.length body) (d.writeAt params.length result)
      (params.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩)
  else none

def Certified (D : Fams) (S : Scope) (body result : Expr) (q : Output) :=
  Types D.sig S.ctx (S.at_ body) (S.at_ result) ∧
  ∃ u tr, ∃ c : Code D.sig S.ctx (S.at_ body),
    Spends (flat D.sig) S.ctx (S.at_ body) u ∧
    Paid (flat D.sig) S.ctx (S.at_ body) tr u ∧ All D.sig tr ∧ output c = q

theorem certified {tab : Tabled D} {ctx : Fused.Context target D S} {t a q}
    (f : Funded D S) (hit : compile tab ctx.known ctx.env t a = some q) :
    Certified D S t a q := by
  unfold compile at hit
  split at hit
  · contradiction
  · rename_i o _
    cases hit
    obtain ⟨F,pay,budget⟩ := f
    have T := tab.table.2
    obtain ⟨u,sp,le⟩ := o.checked.admit.pays T.ready rfl ⟨_,o.checked.typed⟩ pay
      (Usage.upperBudget (budget_iff.mpr o.checked.budget))
      (Usage.upperBudget (budget_iff.mpr (budget _ o.checked.budget)))
    obtain ⟨tr,paid⟩ := erasePaid (by simp [flat,T.closed]) sp
    exact ⟨o.checked.typed,u,tr,o.term,sp,paid,allPaid paid,rfl⟩
theorem visitOK {D S} {tab : Tabled D} {ctx : Fused.Context target D S} {t a q bs}
    (f : Funded D S) (hit : visit tab ctx t a bs = some q) :
    Certified D (ReadSub.under S bs) t a q := by
  induction bs generalizing S with
  | nil => exact certified (ctx := ctx) (tab := tab) f hit
  | cons b bs ih =>
    rw [visit] at hit
    dsimp only at hit
    split at hit
    · contradiction
    · rename_i ty _ _ _ _
      split at hit
      · rw [ReadSub.under,← ty.eq]
        exact ih (f.bind tab _) hit
      · contradiction

theorem buildOK {d bs t a q} (hit : build d bs t a = some q) :
    Certified d.fams (ReadSub.under (scope d.module.items)
      (bs.zipIdx.map fun (b,j) => ⟨b.mode,d.writeAt j b.ty⟩))
      (d.writeAt bs.length t) (d.writeAt bs.length a) q := by
  unfold build at hit
  split at hit
  · obtain ⟨F,bd⟩ := d.module.built.bounds d.log.tabled.table.2
    exact visitOK ⟨F,bd.toPays,bd.budget⟩ hit
  · contradiction


-- An executable destination for a fragment whose internal stack cuts are
-- opaque. Attach the generated actions to its certified outer return.
@[noinline] def appendReturn : Sink := fun clean c =>
  ⟨c.blocks,fun loc rest st fuel => do
    let y ← c.exec loc rest st fuel
    clean loc y⟩

def deferred (q : Output) (sc : ScopeCode) (r : Rho) (bs : Blocks) :=
  let p := directProgram ⟨q.frag,q.out.result⟩ r bs
  link q.out sc appendReturn
    ⟨p.blocks,fun _ rest s fuel =>
      OriginDrop.run p.blocks ⟨s,inputs q.out.result.use r ++ rest,p.entry⟩ fuel⟩

theorem generated {s g t u tr} (c : Code s g t) (p : Paid (Param.flat s) g t tr u)
    (sc sink start) :
    link (output c).out sc sink start =
      (RecursiveRelease.schedule (RecursiveRelease.term tr) sc).foldr
        (fun ids out => sink (reference ids) out) start := by
  rw [emitted c p]
  exact exactStream tr sc sink start
end Link

-- Generic concrete safety lemma at any return for which the corresponding
-- stack and authority conditions are established.
theorem safeReturn {take : Guard} {x : Value} {ops : List Op} {start : Store}
    (prior : BindingRelease.Valid xs vs a r rest start)
    {z : History} {tail : Stack} (safe : Sound (resumed z x tail ops) store)
    (own : Owner.Tracks store H L)
    (live : ∀ j ∈ chosen xs take, Has store (locations vs j))
    (gone : ∀ j ∈ chosen xs take, ¬Visible (resumed z x tail ops) (locations vs j))
    (blocks : Blocks) :
    let ids := (chosen xs take).map (locations vs)
    ∃ post, emit xs take (locations vs) (Pop.frame store (resumed z x tail ops)) =
        some (Pop.frame post (resumed z x tail ops)) ∧
      Sound (resumed z x tail ops) post ∧
      Owner.Tracks post (Uniqueness.returnCells ids H) (Uniqueness.returnRights ids L) ∧
      ∀ i ∈ ids, ∀ d, Trace blocks (resumed z x tail ops) d → ¬Visible d i := by
  intro ids
  have nd : ids.Nodup := prior.distinct.sublist (List.filter_sublist.map _)
  refine ⟨_,emitEq ..,Uniqueness.freeRegion safe own nd ?_ ?_⟩
  · intro i hit
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hit
    exact live j m
  · intro i hit
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hit
    exact gone j m


namespace Link

theorem removeComm (i j : Nat) (xs : List (Nat × Arena.Row)) :
    Live.remove i (Live.remove j xs) = Live.remove j (Live.remove i xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,y⟩ := x
    by_cases a : i = n <;> by_cases b : j = n <;> simp [Live.remove,a,b,ih]

theorem permute {is js : List Nat} (eq : is.Perm js) (loc : Loc) (s : Store) :
    ReadSub.execute is loc s = ReadSub.execute js loc s := by
  induction eq generalizing s with
  | nil => rfl
  | cons j _ ih => exact ih (Live.release s (loc j))
  | swap i j xs =>
    have h : Live.release (Live.release s (loc j)) (loc i) =
        Live.release (Live.release s (loc i)) (loc j) := by
      simp [Live.release,removeComm (loc i) (loc j)]
    simp [ReadSub.execute,h]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

theorem refEq (ids : List Nat) (loc : Loc) (s : Store) (x : Slot) (tail : Stack) (ops : List Op) :
    reference ids loc ⟨s,x::tail,ops⟩ =
      some ⟨ReadSub.execute ids loc s,x::tail,ops⟩ := by
  induction ids generalizing s with
  | nil => rfl
  | cons i ids ih => exact ih (Live.release s (loc i))

theorem afterAll (ls : List (List Nat)) (c : UnitCode) {loc rest s n mid x tail ops}
    (hit : c.exec loc rest s n = some ⟨mid,x::tail,ops⟩) :
    (ls.foldr (fun ids out => appendReturn (reference ids) out) c).exec loc rest s n =
      some ⟨ReadSub.execute ls.flatten loc mid,x::tail,ops⟩ := by
  induction ls with
  | nil => exact hit
  | cons ids ls ih =>
    rw [List.foldr_cons, List.flatten_cons,permute List.perm_append_comm]
    rw [appendReturn]
    dsimp only
    rw [ih]
    simp only [ReadSub.execute,List.map_append,List.foldl_append]
    exact refEq ids loc (ReadSub.execute ls.flatten loc mid) x tail ops

theorem deferredEq {s g t u tr} (c : Code s g t) (p : Paid (Param.flat s) g t tr u)
    {sc r bs rest loc st fuel post x tail ops}
    (hit : (BindingRelease.generate (ReadSub.emit (erase c)) sc r bs rest).run loc st fuel =
      some ⟨post,x::tail,ops⟩) :
    (deferred (output c) sc r bs).exec loc rest st fuel = some ⟨post,x::tail,ops⟩ := by
  let q := ReadSub.emit (erase c)
  let base : UnitCode := ⟨(StockRoute.program q r bs).blocks,fun _ rest s fuel =>
    OriginDrop.run (StockRoute.program q r bs).blocks
      ⟨s,inputs q.rights.use r ++ rest,(StockRoute.program q r bs).entry⟩ fuel⟩
  change (link (output c).out sc appendReturn base).exec loc rest st fuel = _
  rw [generated c p]
  have perm : (RecursiveRelease.schedule (RecursiveRelease.term tr) sc).flatten.Perm
      (ReadSub.drops q.rights (routes sc) (issued sc)) := by
    have e : q.rights = (RecursiveRelease.term tr).result := by
      unfold q
      rw [ReadSub.emitted _ p, RecursiveRelease.project]
    rw [e]
    exact RecursiveRelease.partition ..
  change (base.exec loc rest st fuel).bind (fun y =>
    some {y with store := ReadSub.execute (ReadSub.drops q.rights (routes sc) (issued sc)) loc y.store})
      = some ⟨post,x::tail,ops⟩ at hit
  cases h : base.exec loc rest st fuel with
  | none => simp [h] at hit
  | some result =>
    obtain ⟨a,z,d⟩ := result
    simp [h] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    rw [← permute perm]
    exact afterAll _ _ h
end Link


#print axioms Link.allPaid
#print axioms Link.generated
#print axioms Link.buildOK
#print axioms Link.deferredEq
#print axioms singleOK
#print axioms pairChecked
#print axioms safeReturn
#print axioms buildOK
end InlineRelease
