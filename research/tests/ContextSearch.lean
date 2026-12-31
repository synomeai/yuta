import research.tests.ParameterSearch
import Tests.ContextChecker

/-! Counterexamples for one context `Γ, x^s :ᵐ A [:= t]`, where `λ`, `Π`, `Σ`,
fields and parameters may carry the copy mark as well, and the term of a redex
is visible under its binder. For a random accepted `Γ ⊢ t : A`:

* every reduct of `t` is accepted at `A` and stays within the budget of `Γ`;
* a term put for the oldest variable keeps `t` accepted;
* a body given to a variable, as linking does, keeps `t` accepted;
* what is accepted when a redex hides its term is accepted when it shows it;
* a normal form without marks is accepted by the checker without marks. -/
namespace ContextSearch
open Yuta.Term (Expr E lift subst mapVars apps Ctx Binder Field Row Family compute lin)
open Yuta.Term.Expr
open Yuta.Typing (Decl Table)
open OneContextTrial
open ParameterSearch (G pick oneOf chance reuse ghost erased N z s par calls)
open YutaUsage (Grant Calls Fits)
local instance : Inhabited Grant := ⟨.index⟩

def o (slip : Slip) : Mode' := {slip}

/-- Families whose own parameters are marked, next to those without marks. -/
def base : Table := ([⟨"N",0,some [],[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩,
  ⟨"T",0,none,[],[⟨[],[]⟩]⟩,
  ⟨"L",1,some [0],[univ 0],[⟨[par (univ 0)],[.var 0]⟩,⟨[par (univ 0),.stored ⟨lin,.var 0⟩,.child lin [.var 1]],[.var 2]⟩]⟩,
  -- Copies of `A` are kept in a field that may be used many times.
  ⟨"M",1,some [],[mark 0 (univ 0)],[⟨[par (mark 0 (univ 0)),.stored ⟨reuse,.var 0⟩],[.var 1]⟩]⟩,
  -- The mark of a type that has an argument.
  ⟨"C",1,some [],[mark 1 (pi .many .index (fam "N" []) (univ 0))],
    [⟨[par (mark 1 (pi .many .index (fam "N" []) (univ 0))),.stored (.index N),.stored ⟨reuse,.app (.var 1) (.var 0)⟩],[.var 2]⟩]⟩,
  ⟨"=",2,some [],[univ 0,.var 0,.var 1],[⟨[par (univ 0),par (.var 0)],[.var 1,.var 0,.var 0]⟩]⟩] : List Decl).foldl
    (fun d f => match accept d {} f with | .ok _ => f::d | .error m => dbgTrace s!"{f.name}: {m}" fun _ => d) []

def nm (g : Tel) (t : Expr) : G Expr := match Yuta.Term.computeAt 300 (view g t) with | .ok t => pure t | _ => failure
def types (g : Tel) : List (Expr × Expr) := g.zipIdx.map fun (e,i) => (.var i,lift (i+1) (unmark e.binding.ty).2)
def bind (b : Binder) (g : Tel) : Tel := {binding := b}::g

def modeFor (d : Table) (g : Tel) (a : Expr) : G Grant := do
  if (← chance 6) || copies d .none 100 (free g) a then oneOf [reuse,reuse,reuse,lin,ghost,.index,erased] else oneOf [lin,lin,.index,erased]

def star : Expr := univ 0
def family1 : Expr := pi .many .index N star

/-- What a type variable of a module or a function may be. -/
def genSort : G Expr := do
  oneOf [mark 0 star,mark 0 star,star,mark 1 family1,mark 1 family1,family1]

mutual
partial def spine (d : Table) (g : Tel) (goal t a : Expr) (n fuel : Nat) : G Expr := do
  let a ← nm g a
  if a == goal then return t
  match fuel,a with
  | f+1,.pi _ _ x e => do let u ← gen d g (unmark x).2 (n-1); spine d g goal (.app t u) (subst [u] e) n f
  | _,_ => failure

partial def genTy (d : Table) (g : Tel) (n : Nat) : G Expr := do
  let heads ← (types g).filterMapM fun (t,a) => do
    match ← nm g a with
    | .univ 0 => return some t
    | .pi _ _ x (.univ 0) => (do return some (.app t (← gen d g x (n-1)))) <|> pure none
    | _ => return none
  if !heads.isEmpty && (← chance 55) then return ← oneOf heads
  if n > 0 && (← chance 25) then
    let a ← genTy d g (n-1)
    let b ← modeFor d g (← nm g a)
    let t ← genTy d (bind ⟨b,a⟩ g) (n-1)
    if ← chance 50 then return .pi (← calls) b a t else return .sigma b (← modeFor d (bind ⟨b,a⟩ g) t) a t
  let f ← oneOf (if n == 0 then d.filter (·.shape.indices.isEmpty) else d)
  let mut xs : List Expr := []
  for a in f.shape.indices do xs := xs ++ [← gen d g (unmark (subst xs.reverse a)).2 (n-1)]
  return .fam f.name xs

/-- A type above `Type`: a function or a pair whose first part is a type. -/
partial def genPoly (d : Table) (g : Tel) (n : Nat) : G Expr := do
  let a ← genSort
  let h := bind (.index a) g
  let t ← if n > 1 && (← chance 25) then genPoly d h (n-1) else genTy d h n
  if ← chance 65 then return .pi (← calls) .index a t
  return .sigma .index (← modeFor d h (← nm h t)) a t

partial def genElim (d : Table) (g : Tel) (goal : Expr) (n : Nat) : G Expr := do
  let (x,a) ← (do let (t,a) ← oneOf (types g); return (t,← nm g a)) <|>
    (do let a ← genTy d g 1; return (← gen d g a (n-1),← nm g a))
  if let .sigma b c a e := a then
    let h : Tel := bind ⟨c,e⟩ (bind ⟨b,a⟩ g)
    return .split x (lift 1 goal) (← gen d h (← nm h (lift 2 goal)) (n-1))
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
  let wrap := fun (c : Calls) (t : Expr) => ((f.shape.indices.take f.params).zipIdx.foldr (fun (a,i) t => .lam c .index (subst (ps.take i).reverse a) (lift 1 t)) t)
  let m := wrap .many (lams (ix.length-f.params+1) (subst ps.reverse (Yuta.Typing.motiveTy k f 0)))
  let mut routes := []
  let mut arms := []
  for (r,j) in f.shape.rows.zipIdx do
    let bits ← r.fields.mapM fun | .child .. => (do chance 50 : G Bool) | _ => pure false
    let .ok sc := Yuta.Typing.branchScope f.params k ps r bits m | failure
    let h := sc.ctx.map (fun b => ({binding := b} : Ent)) ++ g
    let arm ← gen d h (sc.goal k j r m) (n-1)
    routes := routes ++ [bits]
    arms := arms ++ [wrap .once (sc.abstractBody arm)]
  return .elim k routes m arms x

partial def genLet (d : Table) (g : Tel) (goal : Expr) (n : Nat) : G Expr := do
  let (a,x) ← (do
    if ← chance 60 then
      let a ← genSort
      return (a,← gen d g (unmark a).2 (n-1))
    let a ← if ← chance 25 then genPoly d g 1 else genTy d g 1
    return (a,← gen d g a (n-1)))
  let b ← modeFor d g (← nm g (unmark a).2)
  let h : Tel := {binding := ⟨b,a⟩,body := some (view g x)}::g
  return .app (.lam (← calls) b a (← gen d h (← nm h (lift 1 goal)) n)) x

partial def gen (d : Table) (g : Tel) (goal : Expr) (n : Nat) : G Expr := do
  let goal ← nm g goal
  let heads := types g
  let direct : G Expr := do
    oneOf (← heads.filterMapM fun (t,a) => (do if (← nm g a) == goal then return some t else return none : G _))
  let build : G Expr := match goal with
    | .univ 0 => genTy d g (n-1)
    | .pi k b a t => do return .lam k b a (← gen d (bind ⟨b,a⟩ g) t (n-1))
    | .sigma _ _ a t => do
      let x ← gen d g (unmark a).2 (n-1)
      return .pack goal x (← gen d g (subst [x] t) (n-1))
    | .fam k ix => do
      let some f := d.find k | failure
      if f.shape.rows.isEmpty then failure
      let j ← pick f.shape.rows.length
      let r := f.shape.rows[j]!
      if n == 0 && !(r.fields.drop f.params).isEmpty then failure
      let mut xs := ix.take f.params
      for fd in r.fields.drop f.params do
        xs := xs ++ [← gen d g (unmark (subst xs.reverse (fd.binding k).ty)).2 (n-1)]
      let out ← nm g (.fam k (r.result.map (subst xs.reverse)))
      unless out == goal do failure
      return .intro k j xs
    | _ => failure
  if n == 0 then return ← direct <|> build
  let deep : G Expr := do
    match ← pick 9 with
    | 0 | 1 => direct
    | 2 | 3 | 4 => do let (t,a) ← oneOf heads; spine d g goal t a n 3
    | 5 | 6 => genLet d g goal n
    | _ => genElim d g goal n
  if ← chance 50 then build <|> deep <|> direct else deep <|> build <|> direct
end

/-- A random family. Its parameters are types, families of types and values, and
may be marked. -/
def genDecl (d : Table) (i : Nat) : G Decl := do
  let mut tel : Tel := []
  let mut ps : List Expr := []
  for _ in List.range (← oneOf [0,1,1,2,2,3]) do
    let a ← if ← chance 75 then genSort else genTy d tel 1
    ps := ps ++ [a]
    tel := bind (.index a) tel
  let n := ps.length
  let params := tel
  let ix ← if ← chance 40 then pure [← genTy d params 1] else pure []
  let mut rows : List Row := []
  for _ in List.range (1 + (← pick 2)) do
    let mut g := params
    let mut fs : List Field := ps.map par
    for _ in List.range (← oneOf [0,1,2,2,3]) do
      let depth := g.length - n
      let f ← if ← chance 20 then
          let xs ← ix.mapM fun a => gen d g (lift depth a) 1
          pure (Field.child (← oneOf [lin,reuse,.index]) (Yuta.Typing.paramVars n depth ++ xs))
        else if ← chance 10 then pure (.stored ⟨← oneOf [lin,.index],← genPoly d g 1⟩)
        else do
          let a ← genTy d g 1
          pure (.stored ⟨← modeFor d g (← nm g a),a⟩)
      fs := fs ++ [f]
      g := bind (f.binding s!"F{i}") g
    let depth := g.length - n
    rows := rows ++ [⟨fs,Yuta.Typing.paramVars n depth ++ (← ix.mapM fun a => gen d g (lift depth a) 1)⟩]
  let share ← if ← chance 65 then some <$> (List.range n).filterM fun _ => (chance 40 : G Bool) else pure none
  return ⟨s!"F{i}",n,share,⟨ps++ix,rows⟩⟩

/-- One step at any place. -/
partial def reducts (t : Expr) : List Expr :=
  let many := fun (xs : List Expr) => (List.range xs.length).flatMap fun i => (reducts xs[i]!).map fun x => xs.set i x
  (Yuta.Term.step t).toList ++ match t with
  | .pi k b a t => (reducts a).map (.pi k b · t) ++ (reducts t).map (.pi k b a ·)
  | .lam k b a t => (reducts a).map (.lam k b · t) ++ (reducts t).map (.lam k b a ·)
  | .app f x => (reducts f).map (.app · x) ++ (reducts x).map (.app f ·)
  | .sigma b c a t => (reducts a).map (.sigma b c · t) ++ (reducts t).map (.sigma b c a ·)
  | .pack x y z => (reducts x).map (.pack · y z) ++ (reducts y).map (.pack x · z) ++ (reducts z).map (.pack x y ·)
  | .split x m e => (reducts x).map (.split · m e) ++ (reducts m).map (.split x · e) ++ (reducts e).map (.split x m ·)
  | .fam k xs => (many xs).map (.fam k)
  | .intro k j xs => (many xs).map (.intro k j)
  | .elim k p m bs x => (reducts m).map (.elim k p · bs x) ++ (many bs).map (.elim k p m · x) ++ (reducts x).map (.elim k p m bs ·)
  | _ => []

partial def anyIn (p : Expr → Bool) (t : Expr) : Bool :=
  let h := anyIn p
  p t || match t with
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => h a || h t
  | .pack x y z | .split x y z => h x || h y || h z
  | .fam _ xs | .intro _ _ xs => xs.any h
  | .elim _ _ m bs x => h m || bs.any h || h x
  | _ => false
def isMark (t : Expr) : Bool := (unmark t).1.isSome
def marks (d : Table) (t : Expr) : Bool := anyIn (fun
  | .fam k _ | .intro k .. | .elim k .. => ((d.find k).map fun f => f.shape.indices.any isMark).getD false
  | t => isMark t) t
def isLet (t : Expr) : Bool := t matches .app (.lam ..) _

/-- The whole judgment: `Γ ⊢ t : a`, within the budget of `Γ`. -/
def judge (d : Table) (slip : Slip) (g : Tel) (t a : Expr) (live := true) : E Got := do
  let p ← infer d (o slip) live g t
  let (a,_) ← sort d (o slip) g a
  Yuta.Term.same p.ty a
  if live then for (e,i) in g.zipIdx do
    unless Fits e.binding.mode (p.use i) do throw "budget"
  return p

/-- A context whose entries stand as those of a module do. -/
def genTel (d : Table) (slip : Slip) (n : Nat) : G Tel := do
  let mut g : Tel := []
  for i in List.range n do
    let sorts ← chance (if i == 0 then 65 else 35)
    let a ← if sorts then genSort else if ← chance 15 then genPoly d g 1 else genTy d g 2
    let m ← if sorts then oneOf [.index,.index,reuse] else if ← chance 20 then oneOf [reuse,reuse,ghost,.index] else modeFor d g (← nm g a)
    let body ← if ← chance 20 then some <$> gen d g (unmark a).2 2 else pure none
    match assume d (o slip) g ⟨m,a⟩ body with
    | .ok e => g := e::g
    | .error _ => pure ()
  return g

/-- `x` for the oldest variable. -/
def fill (g : Tel) (x : Expr) : Tel :=
  let n := g.length-1
  (g.take n).zipIdx.map fun (e,i) =>
    let put := fun t => mapVars (fun d j => if j+1 == n-i then lift (j+d) x else .var (j+d)) 0 t
    {binding := {e.binding with ty := put e.binding.ty}, body := e.body.map put, term := e.term.map put}

def one (b : Bool) : Nat := if b then 1 else 0

structure Stats where
  families : Nat := 0
  /-- Of these, with a marked parameter. -/
  over : Nat := 0
  tried : Nat := 0
  accepted : Nat := 0
  lets : Nat := 0
  marked : Nat := 0
  poly : Nat := 0
  steps : Nat := 0
  fills : Nat := 0
  fillsMarked : Nat := 0
  bare : Nat := 0
  /-- Fillings that would not be arguments: the mode has no evidence. -/
  loose : Nat := 0
  /-- Accepted without looking at the term of a redex. -/
  plain : Nat := 0
  bad : Nat := 0
  deriving Repr
def Stats.add (a b : Stats) : Stats := ⟨a.families+b.families,a.over+b.over,a.tried+b.tried,a.accepted+b.accepted,a.lets+b.lets,a.marked+b.marked,a.poly+b.poly,
  a.steps+b.steps,a.fills+b.fills,a.fillsMarked+b.fillsMarked,a.bare+b.bare,a.loose+b.loose,a.plain+b.plain,a.bad+b.bad⟩

def showTel (g : Tel) : String := "\n".intercalate (g.map fun e => s!"  [{repr e.binding.mode}] {repr e.binding.ty} := {repr e.term}")

def attempt (slip : Slip) : G (Stats × Option String) := do
  let mut table := base
  let mut st : Stats := {}
  for i in List.range 3 do
    if let some f ← (some <$> genDecl table i) <|> pure none then
      if (accept table (o slip) f).isOk then
        table := f::table
        st := {st with families := st.families+1, over := st.over + one (f.shape.indices.any isMark)}
  let d := table
  let mut g ← genTel d slip (← pick 5)
  for _ in List.range 8 do
    let poly ← chance 25
    let some (a,t) ← (some <$> (do
      let a ← if poly then genPoly d g 2 else genTy d g 2
      return (← nm g a,← gen d g a 4))) <|> pure none | continue
    st := {st with tried := st.tried+1}
    -- The budget of a random term seldom fits, so it is given to the context.
    let .ok p := infer d (o slip) true g t |
      if (infer d {slip,lets := false} true g t).isOk then return ({st with bad := st.bad+1},some s!"[only with hidden redexes] {repr t}")
      continue
    let fit := g.zipIdx.map fun (e,i) =>
      if e.body.isSome || Fits e.binding.mode (p.use i) then e else
        match [Grant.index,ghost,erased,lin,reuse].find? fun m => Fits m (p.use i) with
        | some m => {e with binding := {e.binding with mode := m}}
        | none => e
    let .ok _ := judge d slip fit t a | continue
    st := {st with accepted := st.accepted+1, poly := st.poly + one (poly), lets := st.lets + one (anyIn isLet t), marked := st.marked + one (anyIn isMark t || fit.any (isMark ·.binding.ty))}
    let say := fun (why : String) (u : Expr) => some s!"[{why}]\nΓ (newest first)\n{showTel fit}\nt = {repr t}\n: {repr a}\nover {(d.take (d.length-base.length)).map fun f => s!"{f.name} {f.params} {repr f.share} {repr f.shape.indices} {f.shape.rows.map fun r => (r.fields.map fun | .stored b => s!"{repr b}" | .child m xs => s!"child {repr m} {repr xs}", repr r.result)}"}\nbecomes\n{repr u}"
    if let .ok q := infer d {slip,lets := false} true fit t then
      st := {st with plain := st.plain+1}
      if let .error m := (do Yuta.Term.same q.ty p.ty; if (List.range fit.length).any fun i => (p.use i).get 0 != (q.use i).get 0 || (p.use i).get 1 != (q.use i).get 1 then throw "demand" : E Unit) then
        return ({st with bad := st.bad+1},say s!"hidden redex: {m.take 200}" t)
    let rs := reducts t
    for _ in List.range (min 6 rs.length) do
      let u ← oneOf rs
      st := {st with steps := st.steps+1}
      if let .error m := judge d slip fit u a then return ({st with bad := st.bad+1},say s!"step: {m.take 200}" u)
    -- Fill the context from the oldest variable on, until nothing is left.
    let mut h := fit
    let mut u := t
    let mut c := a
    for _ in List.range fit.length do
      let some e := h.getLast? | break
      let ty := (unmark e.binding.ty).2
      let x ← match e.term with
        | some x => pure (some x)
        | none => (do
          let mut found := none
          for _ in List.range 3 do
            if found.isSome then continue
            let some x ← (some <$> gen d [] ty 3) <|> pure none | continue
            let .ok p := judge d slip [] x ty e.binding.mode.consumes | continue
            if (keeps d slip (fun _ => none) e.binding.ty p.out).isOk then found := some x
          pure found : G _)
      let some x := x | break
      if e.body.isNone then
        let given := h.dropLast ++ [{e with body := some x, term := some x}]
        let later := given.zipIdx.map fun (e,i) =>
          let put := view (given.drop (i+1))
          let ty := match unmark e.binding.ty with
            | (some n,a) => mark n (put a)
            | (none,a) => put a
          {e with binding := ⟨e.binding.mode,ty⟩, body := e.body.map put}
        if let .error m := judge d slip later u c then return ({st with bad := st.bad+1},say s!"body: {m.take 200}" x)
      let n := h.length-1
      let put := fun t => mapVars (fun d j => if j == n then lift d x else .var (j+d)) 0 t
      h := fill h x; u := put u; c := put c
      st := {st with fills := st.fills+1, fillsMarked := st.fillsMarked + one (isMark e.binding.ty), loose := st.loose + one (!(validate d {} (fun _ => none) e.binding).isOk)}
      if let .error m := judge d slip h u c then
        return ({st with bad := st.bad+1},(say s!"filling: {m.take 200}" u).map (· ++ s!"\nwith {repr x}"))
    if h.isEmpty then
      if let .ok v := Yuta.Term.computeAt 2000 u then
        unless marks d v || marks d c do
          st := {st with bare := st.bare+1}
          match Yuta.Typing.infer d Yuta.Term.limit true [] v with
          | .error m => return ({st with bad := st.bad+1},say s!"without marks: {m}" v)
          | .ok q => if let .error m := Yuta.Term.same q.ty c then return ({st with bad := st.bad+1},say s!"without marks: {m.take 200}" v)
  return (st,none)

def main (args : List String) : IO UInt32 := do
  let [slip,seed,rounds] := args | return 2
  let some slip := [("none",Slip.none),("claim",.claim),("spend",.spend),("arity",.arity),("evidence",.evidence)].lookup slip | return 2
  let mut st : Stats := {}
  let mut r := mkStdGen seed.toNat!
  let mut shown := false
  for _ in List.range rounds.toNat! do
    let (x,r') := (attempt slip).run r |>.run
    r := r'
    if let some (s,why) := x then
      st := st.add s
      if let some w := why then unless shown do
        shown := true
        IO.println (w.take 5000)
  IO.println s!"{args.head!} seed {seed}: {repr st}"
  return if (slip == .none || slip == .arity) && st.bad > 0 then 1 else 0
end ContextSearch

def main := ContextSearch.main
