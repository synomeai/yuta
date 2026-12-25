import research.Parameters.Audit

/-! Random families with parameters and random terms over them. What the new
checker accepts is written out again without parameters, one family for each
instance, and the unchanged kernel UK2 checks that. -/
namespace ParameterSearch
open Param
open UK2 (Expr E lift subst mapVars apps lin Ctx Binder Field Row Family compute)
open UK2.Expr
open YutaUsage (Mode Calls)

abbrev G := OptionT (StateM StdGen)
deriving instance Inhabited for YutaUsage.Mode, YutaUsage.Calls, UK2.Row, UK2.Family, UK2.Binder, Param.Decl
def pick (n : Nat) : G Nat := do
  let (x,s) := randNat (← get) 0 (n-1)
  set s
  return x
def oneOf [Inhabited α] (xs : List α) : G α := do
  if xs.isEmpty then failure
  return xs[← pick xs.length]!
def chance (p : Nat) : G Bool := return (← pick 100) < p

/-! ## Writing instances out -/

structure Out where
  env : UK2.Env := {}
  names : List ((String × List Expr) × String) := []

def closed (t : Expr) : Bool := UK2.fixedAt 0 t
/-- A branch may name its copies of the parameters, so they are put in. -/
def strip : List Expr → Expr → E Expr
  | [],t => .ok t
  | p::ps,.lam _ _ _ t => strip ps (subst [p] t)
  | _,_ => .error "open"

mutual
/-- `loose` lets the instances be named while a family is being written out. -/
partial def inst (d : Table) (k : String) (ps : List Expr) : StateT Out E String := do
  let ps ← ps.mapM fun p => (compute p : E Expr)
  unless ps.all closed do throw "open"
  if let some n := (← get).names.lookup (k,ps) then return n
  let some f := d.find k | throw s!"no family {k}"
  let n := f.params
  let seen := ps.reverse
  -- Variables of `ps` are gone, own fields stay: put `ps` above `i` own binders.
  let put := fun (i : Nat) (t : Expr) => mapVars (fun dep j => if j < i then .var (j+dep) else
    match seen[j-i]? with | some p => lift (i+dep) p | none => .var (j-n+dep)) 0 t
  let ix ← (f.shape.indices.drop n).zipIdx.mapM fun (a,i) => mono d (put i a)
  let rows ← f.shape.rows.mapM fun r => do
    let fs ← (r.fields.drop n).zipIdx.mapM fun (x,i) => match x with
      | .stored b => return Field.stored ⟨b.mode,← mono d (put i b.ty)⟩
      | .child m xs => return Field.child m (← (xs.drop n).mapM fun a => mono d (put i a))
    return (⟨fs,← (r.result.drop n).mapM fun a => mono d (put (r.fields.length-n) a)⟩ : Row)
  let copy := match f.share with | some s => s.all fun i => (ps[i]?.map (shares d 100 fun _ => false)).getD false | none => false
  let s ← get
  let name := if n == 0 then k else s!"{k}#{s.names.length}"
  let g : Family := ⟨ix,rows⟩
  let env ← if copy then UK2.declareData s.env name g else UK2.declare s.env name g
  set ({env,names := ((k,ps),name)::s.names} : Out)
  return name
partial def mono (d : Table) : Expr → StateT Out E Expr
  | .univ l => return .univ l
  | .var i => return .var i
  | .global k => return .global k
  | .pi k b a t => return .pi k b (← mono d a) (← mono d t)
  | .lam k b a t => return .lam k b (← mono d a) (← mono d t)
  | .app f x => return .app (← mono d f) (← mono d x)
  | .sigma b c a t => return .sigma b c (← mono d a) (← mono d t)
  | .pack s x y => return .pack (← mono d s) (← mono d x) (← mono d y)
  | .split x m t => return .split (← mono d x) (← mono d m) (← mono d t)
  | .fam k xs => do
    let n := ((d.find k).map (·.params)).getD 0
    let name ← inst d k (xs.take n)
    return .fam name (← (xs.drop n).mapM (mono d))
  | .intro k j xs => do
    let n := ((d.find k).map (·.params)).getD 0
    let name ← inst d k (xs.take n)
    return .intro name j (← (xs.drop n).mapM (mono d))
  | .elim k p m bs x => do
    let some f := d.find k | throw "no family"
    let n := f.params
    let rec subject : Nat → Expr → E Expr
      | 0,.lam _ _ a _ => .ok a
      | i+1,.lam _ _ _ t => subject i (subst [univ 7] t)
      | _,_ => .error "open"
    let .fam _ xs ← subject f.shape.indices.length m | throw "open"
    let name ← inst d k (xs.take n)
    return .elim name (p.map (·.drop n)) (← mono d (← strip (xs.take n) m)) (← bs.mapM fun b => do mono d (← strip (xs.take n) b)) (← mono d x)
end

/-! ## Generators -/

def reuse := Mode.pass .reuse
def ghost := Mode.pass .ghostReuse
def erased := Mode.pass .erased
def N := fam "N" []
def z := intro "N" 0 []
def s (x : Expr) := intro "N" 1 [x]
def par (a : Expr) : Field := .stored (.index a)

def base : Table := Sig.fams <| ([⟨"N",0,some [],[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩,
  ⟨"T",0,none,[],[⟨[],[]⟩]⟩,
  ⟨"L",1,some [0],[univ 0],[⟨[par (univ 0)],[.var 0]⟩,⟨[par (univ 0),.stored ⟨lin,.var 0⟩,.child lin [.var 1]],[.var 2]⟩]⟩,
  ⟨"V",1,some [0],[univ 0,N],[⟨[par (univ 0)],[.var 0,z]⟩,
    ⟨[par (univ 0),.stored (.index N),.stored ⟨lin,.var 1⟩,.child lin [.var 2,.var 1]],[.var 3,s (.var 2)]⟩]⟩,
  ⟨"=",2,some [],[univ 0,.var 0,.var 1],[⟨[par (univ 0),par (.var 0)],[.var 1,.var 0,.var 0]⟩]⟩] : List Decl).foldl
    (fun d f => match add d f with | .ok d => d | .error _ => {}) {}

def nm (t : Expr) : G Expr := match UK2.computeAt 300 t with | .ok t => pure t | _ => failure
def types (g : Ctx) : List (Expr × Expr) := g.zipIdx.map fun (b,i) => (.var i,lift (i+1) b.ty)

def modeFor (d : Table) (a : Expr) : G Mode := do
  if (← chance 10) || shares d 100 (fun _ => false) a then oneOf [reuse,reuse,lin,ghost,.index,erased] else oneOf [lin,lin,.index,erased]
def calls : G Calls := oneOf [.many,.many,.once]

mutual
/-- `vars` says that a parameter may be filled with something that mentions a variable. -/
partial def genTy (d : Table) (vars : Bool) (g : Ctx) (n : Nat) : G Expr := do
  let heads := (types g).filterMap fun (t,a) => if a == univ 0 then some t else none
  if !heads.isEmpty && (← chance 35) then return ← oneOf heads
  if n > 0 && (← chance 25) then
    let a ← genTy d vars g (n-1)
    let b ← modeFor d a
    let t ← genTy d vars (⟨b,a⟩::g) (n-1)
    if ← chance 50 then return .pi (← calls) b a t else return .sigma b (← modeFor d t) a t
  let f ← oneOf (if n == 0 then d.filter (·.shape.indices.isEmpty) else d)
  let mut xs : List Expr := []
  for (a,i) in f.shape.indices.zipIdx do
    let a := subst xs.reverse a
    xs := xs ++ [← if i < f.params && !vars then (if a == univ 0 then genTy d false [] (n-1) else gen d [] a (n-1))
      else if a == univ 0 then genTy d vars g (n-1) else gen d g a (n-1)]
  return .fam f.name xs

partial def spine (d : Table) (g : Ctx) (goal t a : Expr) (n fuel : Nat) : G Expr := do
  let a ← nm a
  if a == goal then return t
  match fuel,a with
  | f+1,.pi _ _ x e => do let u ← gen d g x (n-1); spine d g goal (.app t u) (subst [u] e) n f
  | _,_ => failure

partial def genElim (d : Table) (g : Ctx) (goal : Expr) (n : Nat) : G Expr := do
  let (x,a) ← (do let (t,a) ← oneOf (types g); return (t,← nm a)) <|>
    (do let a ← genTy d false g 1; return (← gen d g a (n-1),← nm a))
  let .fam k ix := a | failure
  let some f := d.find k | failure
  let ps := ix.take f.params
  let body := match x,ix.length == f.params with
    | .var i,true => mapVars (fun d j => if j == i+1 then .var d else .var (j+d)) 0 (lift 1 goal)
    | _,_ => lift 1 goal
  let rec lams : Nat → Expr → Expr
    | 1,.pi c b a _ => .lam c b a (mapVars (fun d j => if j == 0 then .var d else .var (j+(ix.length-f.params)+d)) 0 body)
    | i+1,.pi c b a t => .lam c b a (lams i t)
    | _,t => t
  -- The unused binders, typed as the parameters are.
  let wrap := fun (c : YutaUsage.Calls) (t : Expr) => ((f.shape.indices.take f.params).zipIdx.foldr (fun (a,i) t => .lam c .index (subst (ps.take i).reverse a) (lift 1 t)) t)
  let m := wrap .many (lams (ix.length-f.params+1) (subst ps.reverse (motiveTy k f 0)))
  let mut routes := []
  let mut arms := []
  for (r,j) in f.shape.rows.zipIdx do
    let bits ← r.fields.mapM fun | .child .. => (do chance 50 : G Bool) | _ => pure false
    let .ok sc := branchScope f.params k ps r bits m | failure
    let arm ← gen d (sc.ctx ++ g) (sc.goal k j r m) (n-1)
    routes := routes ++ [bits]
    arms := arms ++ [wrap .once (sc.abstractBody arm)]
  return .elim k routes m arms x

partial def gen (d : Table) (g : Ctx) (goal : Expr) (n : Nat) : G Expr := do
  let goal ← nm goal
  let heads := types g
  let direct : G Expr := do
    oneOf (← heads.filterMapM fun (t,a) => (do if (← nm a) == goal then return some t else return none : G _))
  let build : G Expr := match goal with
    | .univ 0 => genTy d false g (n-1)
    | .pi k b a t => do return .lam k b a (← gen d (⟨b,a⟩::g) t (n-1))
    | .sigma _ _ a t => do
      let x ← gen d g a (n-1)
      return .pack goal x (← gen d g (subst [x] t) (n-1))
    | .fam k ix => do
      let some f := d.find k | failure
      if f.shape.rows.isEmpty then failure
      let j ← pick f.shape.rows.length
      let r := f.shape.rows[j]!
      if n == 0 && !(r.fields.drop f.params).isEmpty then failure
      let mut xs := ix.take f.params
      for fd in r.fields.drop f.params do
        -- An index of a vector or of a proof is read from the goal.
        let guess := match k,ix.getLast? with
          | "V",some (.intro "N" 1 [m]) => if xs.length == 1 then some m else none
          | _,_ => none
        xs := xs ++ [← match guess with | some m => pure m | none => gen d g (subst xs.reverse (fd.binding k).ty) (n-1)]
      let out ← nm (.fam k (r.result.map (subst xs.reverse)))
      unless out == goal do failure
      return .intro k j xs
    | _ => failure
  if n == 0 then return ← direct <|> build
  let deep : G Expr := do
    match ← pick 8 with
    | 0 | 1 => direct
    | 2 | 3 => do let (t,a) ← oneOf heads; spine d g goal t a n 3
    | 4 => do
      let a ← genTy d false g 1
      let b ← modeFor d a
      return .app (.lam (← calls) b a (← gen d (⟨b,a⟩::g) (lift 1 goal) (n-1))) (← gen d g a (n-1))
    | _ => genElim d g goal n
  if ← chance 50 then build <|> deep <|> direct else deep <|> build <|> direct
end

def genDecl (d : Table) (i : Nat) (mu : Mutation) : G Decl := do
  let name := s!"F{i}"
  let n ← oneOf [0,1,1,1,2]
  let ps := List.replicate n (univ 0)
  let pctx : Ctx := ps.map .index
  let ix ← if ← chance 40 then pure [← genTy d true pctx 1] else pure []
  let mut rows : List Row := []
  for _ in List.range (1 + (← pick 3)) do
    let mut g : Ctx := pctx
    let mut fs : List Field := ps.map par
    for _ in List.range (← pick 4) do
      let depth := g.length - n
      if ← chance 25 then
        let keep := paramVars n depth
        let keep ← if n > 0 && (← chance (if mu == .uniform then 50 else 5)) then keep.mapM fun _ => genTy d true g 1 else pure keep
        let xs ← ix.mapM fun a => gen d g (mapVars (fun dep j => .var (j+depth+dep)) 0 a) 1
        let f := Field.child (← oneOf [lin,reuse,.index]) (keep ++ xs)
        fs := fs ++ [f]
        g := f.binding self :: g
      else
        let a ← if mu == .small && (← chance 20) then pure (univ 0) else genTy d true g 1
        let b : Binder := ⟨← modeFor d a,a⟩
        fs := fs ++ [.stored b]
        g := b::g
    let depth := g.length - n
    rows := rows ++ [⟨fs,paramVars n depth ++ (← ix.mapM fun a => gen d g (lift depth a) 1)⟩]
  let share ← if ← chance 70 then some <$> (List.range n).filterM fun _ => (chance 70 : G Bool) else pure none
  return ⟨name,n,share,ps++ix,rows⟩

structure Stats where
  tables : Nat := 0
  proposed : Nat := 0
  accepted : Nat := 0
  withParams : Nat := 0
  tried : Nat := 0
  terms : Nat := 0
  openTerms : Nat := 0
  instances : Nat := 0
  bad : Nat := 0
  deriving Repr
def Stats.add (a b : Stats) : Stats := ⟨a.tables+b.tables,a.proposed+b.proposed,a.accepted+b.accepted,a.withParams+b.withParams,
  a.tried+b.tried,a.terms+b.terms,a.openTerms+b.openTerms,a.instances+b.instances,a.bad+b.bad⟩

/-- The mutation that forgets which parameters a copy depends on. -/
def forget (mu : Mutation) (d : Table) : Table := if mu == .share then d.map fun f => {f with share := f.share.map fun _ => []} else d

def attempt (mu : Mutation) (size : Nat) : G (Stats × Option String) := do
  let mut d := base
  let mut st : Stats := {tables := 1}
  for i in List.range size do
    let some f ← (some <$> genDecl d i mu) <|> pure none | continue
    st := {st with proposed := st.proposed+1}
    match add d f mu with
    | .error _ => continue
    | .ok d' => d := d'.fams; st := {st with accepted := st.accepted+1, withParams := st.withParams + if f.params > 0 then 1 else 0}
  let ch := forget mu d
  for _ in List.range 10 do
    let some (a,t) ← (some <$> (do let a ← genTy ch false [] 2; return (a,← gen ch [] a 4))) <|> pure none | continue
    st := {st with tried := st.tried+1}
    let ok := match infer ch 512 true [] t with
      | .ok p => (UK2.same p.ty a).isOk
      | _ => false
    if !ok then continue
    match (do let t ← mono d t; let a ← mono d a; return (t,a) : StateT Out E _).run {} with
    | .error "open" => st := {st with openTerms := st.openTerms+1}
    | .error m => return ({st with bad := st.bad+1},some s!"[instance: {m}] {repr t} : {repr a}\n{"\n".intercalate (d.map fun f => s!"{f.name} {f.params} {repr f.share} {repr f.shape.indices} {f.shape.rows.map fun r => (r.fields.map fun | .stored b => s!"{repr b}" | .child m xs => s!"child {repr m} {repr xs}", repr r.result)}")}")
    | .ok ((t',a'),o) =>
      st := {st with terms := st.terms+1, instances := st.instances + (o.names.filter fun ((_,ps),_) => !ps.isEmpty).length}
      if let .error m := (do o.env.audit true; let p ← UK2.infer o.env 512 true [] t'; UK2.same p.ty a' : E Unit) then
        return ({st with bad := st.bad+1},some s!"[term: {m}] {repr t} : {repr a}")
  return (st,none)

def campaign (mu : Mutation) (seed rounds size : Nat) : IO Stats := do
  let mut st : Stats := {}
  let mut g := mkStdGen seed
  let mut shown := false
  for _ in List.range rounds do
    let (r,g') := (attempt mu size).run g |>.run
    g := g'
    if let some (s,why) := r then
      st := st.add s
      if let some w := why then unless shown do
        shown := true
        IO.println (w.take 2500)
  IO.println s!"seed {seed}: {repr st}"
  return st

/-! ## Columns: families with parameters, holes and definitions together

The column checker accepts a term that names holes and definitions. Then the
bodies are put in, instances are written out, a hidden type becomes a family
without constructors, and the kernel must accept what is left with its count. -/

axiom ready (c : Column) : c.Ready
axiom declared (c : Column) : Declared c.sig

inductive Slip where | none | capture | share deriving BEq

/-- `slip` leaves one condition out, to see that the search notices. -/
def push (slip : Slip) (c : Column) (i : Item) : Option Column :=
  let ok := fun s => (constR (ready c) s).decide
  match i with
  | .data f => if (familyR (declared c) (ready c) f).decide then some (c.push i) else .none
  | .const s =>
    if ok s || (slip == .capture && ok {s with binding.mode := .index}) || (slip == .share && ok {s with share := .none})
    then some (c.push i) else .none

/-- A hidden type is a family for the kernel. -/
partial def hide (ks : List String) (t : Expr) : Expr :=
  let h := hide ks
  match t with
  | .global k => if ks.contains k then .fam k [] else t
  | .univ _ | .var _ => t
  | .pi k b a t => .pi k b (h a) (h t)
  | .lam k b a t => .lam k b (h a) (h t)
  | .app f x => .app (h f) (h x)
  | .sigma b c a t => .sigma b c (h a) (h t)
  | .pack s x y => .pack (h s) (h x) (h y)
  | .split x m t => .split (h x) (h m) (h t)
  | .fam k xs => .fam k (xs.map h)
  | .intro k j xs => .intro k j (xs.map h)
  | .elim k p m bs x => .elim k p (h m) (bs.map h) (h x)

structure ColStats where
  columns : Nat := 0
  proposed : Nat := 0
  holes : Nat := 0
  bodies : Nat := 0
  tried : Nat := 0
  terms : Nat := 0
  naming : Nat := 0
  skipped : Nat := 0
  bad : Nat := 0
  deriving Repr

def ColStats.add (a b : ColStats) : ColStats := ⟨a.columns+b.columns,a.proposed+b.proposed,a.holes+b.holes,a.bodies+b.bodies,
  a.tried+b.tried,a.terms+b.terms,a.naming+b.naming,a.skipped+b.skipped,a.bad+b.bad⟩

/-- Oracle: the kernel on the term without names of definitions. -/
def kernel (c : Column) (a t : Expr) : E Unit := do
  let types := c.sig.holes.filter (·.binding.ty == univ 0)
  let ks := types.map (·.name)
  let d : Table := types.map (fun h => ⟨h.name,0,if h.share.isSome then some [] else .none,[],[]⟩) ++ c.sig.fams
  let run : StateT Out E (Expr × Expr × List UK2.Entry) := do
    for k in ks do discard <| inst d k []
    let gs ← (c.sig.holes.filter fun h => !ks.contains h.name).mapM fun h => do
      return ({name := h.name, binding := ⟨h.binding.mode,← mono d (hide ks h.binding.ty)⟩, source := .moduleInput} : UK2.Entry)
    return (← mono d (hide ks (c.view.act t)),← mono d (hide ks (c.view.act a)),gs)
  let ((t,a,gs),o) ← run.run {}
  let env := {o.env with globals := gs}
  env.audit false
  let p ← UK2.infer env 512 true [] t
  UK2.same p.ty a
  unless gs.zipIdx.all fun (e,i) => decide (YutaUsage.Fits e.binding.mode (p.use i)) do throw "budget"

def attemptColumn (slip : Slip) : G (ColStats × Option String) := do
  let mut c : Column := {}
  for f in base.reverse do
    let some c' := push .none c (.data f) | return ({bad := 1},some "base")
    c := c'
  let mut d := base
  for i in List.range 2 do
    let some f ← (some <$> genDecl d i .none) <|> pure .none | continue
    if let some c' := push .none c (.data f) then c := c'; d := f::d
  let mut st : ColStats := {columns := 1}
  -- The constants as variables, for the generator, and their names, newest first.
  let mut g : Ctx := []
  let mut names : List Expr := []
  let anyMode : G Mode := oneOf [lin,lin,reuse,ghost,.index,erased]
  for i in List.range 7 do
    let k := s!"c{i}"
    let made : G (Binder × Slot) := do
      match ← pick 5 with
      | 0 => return (.index (univ 0),{name := k, binding := .index (univ 0), share := if ← chance 50 then some 0 else .none})
      | 1 =>
        let a ← genTy d true g 1
        let m ← anyMode
        return (⟨m,a⟩,{name := k, binding := ⟨m,subst names a⟩})
      | 2 =>
        let t ← genTy d true g 1
        return (.index (univ 0),{name := k, binding := .index (univ 0), share := if ← chance 50 then some 0 else .none, body := some (subst names t)})
      | _ =>
        let a ← genTy d true g 2
        let t ← gen d g a 3
        let m ← anyMode
        return (⟨m,a⟩,{name := k, binding := ⟨m,subst names a⟩, body := some (subst names t)})
    let some (b,s) ← (some <$> made) <|> pure .none | continue
    st := {st with proposed := st.proposed+1}
    let some c' := push slip c (.const s) | continue
    c := c'; g := b::g; names := .global k::names
    st := if s.body.isSome then {st with bodies := st.bodies+1} else {st with holes := st.holes+1}
  for _ in List.range 12 do
    let some (a,t) ← (some <$> (do let a ← genTy d true g 2; return (subst names a,subst names (← gen d g a 4)))) <|> pure .none | continue
    st := {st with tried := st.tried+1}
    unless (requestR (ready c) ⟨[],a⟩ t).decide do continue
    match kernel c a t with
    | .ok _ => st := {st with terms := st.terms+1, naming := st.naming + if c.view.act t != t then 1 else if hide (c.sig.holes.map (·.name)) t != t then 1 else 0}
    | .error m =>
      -- The kernel has no family that names a constant.
      if m == "open" || m == "unknown global" || m == UK2.checkingExhausted then st := {st with skipped := st.skipped+1} else
      return ({st with bad := st.bad+1},some s!"[{m}] {repr t}\n : {repr a}\n{"\n".intercalate (c.slots.map fun s => s!"{s.name} [{repr s.binding.mode}] {repr s.share} : {repr s.binding.ty} := {repr s.body}")}")
  return (st,.none)

def columns (slip : Slip) (seed rounds : Nat) : IO ColStats := do
  let mut st : ColStats := {}
  let mut g := mkStdGen seed
  let mut shown := false
  for _ in List.range rounds do
    let (r,g') := (attemptColumn slip).run g |>.run
    g := g'
    if let some (s,why) := r then
      st := st.add s
      if let some w := why then unless shown do
        shown := true
        IO.println (w.take 3000)
  IO.println s!"columns, seed {seed}: {repr st}"
  return st
end ParameterSearch

def main (args : List String) : IO UInt32 := do
  let [mu,seed,rounds] := args | return 2
  if let some slip := [("columns",ParameterSearch.Slip.none),("columns-capture",.capture),("columns-share",.share)].lookup mu then
    let s ← ParameterSearch.columns slip seed.toNat! rounds.toNat!
    return if slip == .none && s.bad > 0 then 1 else 0
  let some m := [("none",Param.Mutation.none),("uniform",.uniform),("small",.small),("share",.share),("stored",.stored)].lookup mu | return 2
  let s ← ParameterSearch.campaign m seed.toNat! rounds.toNat! 5
  return if mu == "none" && s.bad > 0 then 1 else 0
