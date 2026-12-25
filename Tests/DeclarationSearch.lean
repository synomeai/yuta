import research.Declarations.Column

/-! Random columns of declarations. Each declaration is checked in a view that
hides a random choice of the older bodies. Then every body is unfolded, and the
unchanged kernel UK2 checks the families and the term. -/
namespace DeclarationSearch
open Decl
open UK2 (Expr E lift subst mapVars apps)
open UK2.Expr
open YutaUsage (Mode Calls Fits D Q rank)

abbrev G := OptionT (StateM StdGen)
deriving instance Inhabited for YutaUsage.Mode, YutaUsage.Calls, Row, Family, Binder, Entry
def pick (n : Nat) : G Nat := do
  let s ← get
  let (x,s) := randNat s 0 (n-1)
  set s
  return x
def oneOf [Inhabited α] (xs : List α) : G α := do
  if xs.isEmpty then failure
  return xs[← pick xs.length]!
def chance (p : Nat) : G Bool := return (← pick 100) < p
def tries (n : Nat) (g : G α) : G α := match n with
  | 0 => failure
  | n+1 => g <|> tries n g

def reuse := Mode.pass .reuse
def ghost := Mode.pass .ghostReuse
def erased := Mode.pass .erased
def N := fam "N" []
def z := intro "N" 0 []
def s (x : Expr) := intro "N" 1 [x]
def vec (i : Expr) := fam "V" [i]
def eqn (a b : Expr) := fam "=N" [a,b]

def base : E Env := do
  let d ← Env.add {} (.data "N" true ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩) true
  let d ← d.add (.data "V" true ⟨[N],[⟨[],[z]⟩,⟨[.stored (.index N),.stored ⟨lin,N⟩,.child lin [.var 1]],[s (.var 2)]⟩]⟩) true
  let d ← d.add (.data "=N" true ⟨[N,N],[⟨[.stored (.index N)],[.var 0,.var 0]⟩]⟩) true
  let d ← d.add (.data "T" false ⟨[],[⟨[],[]⟩]⟩) true
  d.add (.data "O" true ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩) true

def nm (d : Env) (t : Expr) : G Expr := match UK2.computeAt 300 (d.act t) with | .ok t => pure t | _ => failure

def entryTypes (d : Env) (g : Ctx) : List (Expr × Expr) :=
  g.zipIdx.map (fun (b,i) => (.var i,lift (i+1) b.ty)) ++ d.globals.map fun e => (.global e.name,e.binding.ty)

def modeFor (d : Env) (a : Expr) : G Mode := do
  if shareShape d.data (← nm d a) then oneOf [reuse,reuse,lin,ghost,.index,erased] else oneOf [lin,lin,.index,erased]
def calls : G Calls := oneOf [.many,.many,.once]

mutual
partial def genTy (d : Env) (g : Ctx) (n : Nat) : G Expr := do
  let atoms := N :: (d.families.filter fun (_,_,f) => f.indices.isEmpty).map (fam ·.1 [])
  let formers := d.globals.filter fun e => match e.binding.ty with | .pi _ _ _ (.univ 0) => true | _ => false
  let indexed := d.families.filter fun (k,_,f) => f.indices.length == 1 && k != "V"
  if n > 0 && !formers.isEmpty && (← chance 15) then
    return .app (.global (← oneOf formers).name) (← gen d g N (n-1))
  if n > 0 && !indexed.isEmpty && (← chance 15) then
    let (k,_,f) ← oneOf indexed
    return .fam k [← gen d g f.indices.head! (n-1)]
  let tyHeads := (entryTypes d g).filterMap fun (t,a) => if (match a with | .univ 0 => true | _ => false) then some t else none
  match ← pick (if n == 0 then 4 else 9) with
  | 0 | 1 => oneOf atoms
  | 2 => if tyHeads.isEmpty then oneOf atoms else oneOf tyHeads
  | 3 => if n == 0 then return N else return vec (← gen d g N (n-1))
  | 4 => return vec (← gen d g N (n-1))
  | 5 => return eqn (← gen d g N (n-1)) (← gen d g N (n-1))
  | 6 | 7 => do
    let a ← genTy d g (n-1)
    let b ← modeFor d a
    return .pi (← calls) b a (← genTy d (⟨b,a⟩::g) (n-1))
  | _ => do
    let a ← genTy d g (n-1)
    let b ← modeFor d a
    let t ← genTy d (⟨b,a⟩::g) (n-1)
    return .sigma b (← modeFor d t) a t

/-- Apply a head to generated arguments until its type is the goal. -/
partial def spine (d : Env) (g : Ctx) (goal t a : Expr) (n fuel : Nat) : G Expr := do
  let a ← nm d a
  if a == goal then return t
  match fuel,a with
  | f+1,.pi _ _ x e => do
    let u ← gen d g x (n-1)
    spine d g goal (.app t u) (subst [u] e) n f
  | _,_ => failure

partial def genElim (d : Env) (g : Ctx) (goal : Expr) (n : Nat) : G Expr := do
  let heads := entryTypes d g
  let (x,a) ← (do
    let (t,a) ← oneOf heads
    let rec go (t a : Expr) : Nat → G (Expr × Expr)
      | 0 => failure
      | f+1 => do
        match ← nm d a with
        | .fam k ix => return (t,.fam k ix)
        | .pi _ _ x e => do let u ← gen d g x (n-1); go (.app t u) (subst [u] e) f
        | _ => failure
    go t a 4) <|> (do let a ← genTy d g 0; return (← gen d g a (n-1),← nm d a))
  let .fam k ix := a | failure
  let .ok f := family d k | failure
  let body := match x,ix with
    | .var i,[] => mapVars (fun d j => if j == i+1 then .var d else .var (j+d)) 0 (lift 1 goal)
    | _,_ => lift (ix.length+1) goal
  let xs := (List.range ix.length).reverse.map Expr.var
  let m := f.indices.foldr (Expr.lam .many .index) (.lam .many .index (.fam k xs) body)
  let mut routes := []
  let mut arms := []
  for (r,j) in f.rows.zipIdx do
    let bits ← r.fields.mapM fun | .child .. => (do chance 50 : G Bool) | _ => pure false
    let .ok sc := branchScope k r bits m | failure
    let arm ← gen d (sc.ctx ++ g) (sc.goal k j r m) (n-1)
    routes := routes ++ [bits]
    arms := arms ++ [sc.abstractBody arm]
  return .elim k routes m arms x

partial def gen (d : Env) (g : Ctx) (goal : Expr) (n : Nat) : G Expr := do
  let goal ← nm d goal
  let heads := entryTypes d g
  let direct : G Expr := do
    let hits ← heads.filterMapM fun (t,a) => (do
      if (← nm d a) == goal then return some t else return none : G _)
    oneOf hits
  let build : G Expr := match goal with
    | .univ 0 => genTy d g (n-1)
    | .pi k b a t => do return .lam k b a (← gen d (⟨b,a⟩::g) t (n-1))
    | .sigma _ _ a t => do
      let x ← gen d g a (n-1)
      return .pack goal x (← gen d g (subst [x] t) (n-1))
    | .fam "N" [] => do if n == 0 || (← chance 40) then return z else return s (← gen d g N (n-1))
    | .fam "V" [i] => match i with
      | .intro "N" 0 [] => return .intro "V" 0 []
      | .intro "N" 1 [m] => do return .intro "V" 1 [m,← gen d g N (n-1),← gen d g (vec m) (n-1)]
      | _ => failure
    | .fam "=N" [a,b] => do if a == b then return .intro "=N" 0 [a] else failure
    | .fam k [] => do
      let .ok f := family d k | failure
      if f.rows.isEmpty then failure
      let j ← pick f.rows.length
      if n == 0 && !f.rows[j]!.fields.isEmpty then failure
      let mut xs : List Expr := []
      for fd in f.rows[j]!.fields do
        xs := xs ++ [← gen d g (subst xs.reverse (fd.binding k).ty) (n-1)]
      return .intro k j xs
    | _ => failure
  if n == 0 then return ← direct <|> build
  let deep : G Expr := do
    match ← pick 9 with
    | 0 | 1 => direct
    | 2 | 3 | 4 => do let (t,a) ← oneOf heads; spine d g goal t a n 4
    | 5 => do
      let a ← genTy d g 1
      let b ← modeFor d a
      return .app (.lam (← calls) b a (← gen d (⟨b,a⟩::g) (lift 1 goal) (n-1))) (← gen d g a (n-1))
    | 6 => do
      let pairs ← heads.filterMapM fun (t,a) => (do
        match ← nm d a with | .sigma b c x e => return some (t,b,c,x,e) | _ => return none : G _)
      let (t,b,c,x,e) ← oneOf pairs
      return .split t (lift 1 goal) (← gen d (⟨c,e⟩::⟨b,x⟩::g) (lift 2 goal) (n-1))
    | _ => genElim d g goal n
  if ← chance 45 then build <|> deep <|> direct else deep <|> build <|> direct
end


def hide (all : Env) (seen : List String) : Env := {all with defs := all.defs.filter fun (k,_) => seen.contains k}

def genBody (d : Env) (a : Expr) : G Expr := do
  match ← nm d a with
  | .univ 0 => genTy d [] 1
  | .pi _ _ x (.univ 0) => do
    if ← chance 50 then
      let l ← genTy d [] 0; let r ← genTy d [] 0
      return .lam .many .index x (.elim "O" [[],[]] (.lam .many .index (fam "O" []) (univ 0)) [l,r] (.intro "O" (← pick 2) []))
    if ← chance 50 then
      let l ← genTy d [] 0; let r ← genTy d [] 0
      return .lam .many .index x (.elim "N" [[],[false]] (.lam .many .index N (univ 0)) [l,.lam .once lin N (lift 1 r)] (.var 0))
    return .lam .many .index x (← genTy d [⟨.index,x⟩] 1)
  | a => gen d [] a 3

def genField (d : Env) (g : Ctx) (self : Bool) (ix : List Expr) : G Field := do
  if self && (← chance 30) then
    return .child (← oneOf [lin,reuse,.index]) (← ix.mapM fun a => gen d g a 1)
  let a ← genTy d g 1
  return .stored ⟨← modeFor d a,a⟩

/-- A declaration that the view `d` should accept, most of the time. -/
def genDecl (d : Env) (i : Nat) : G Declaration := do
  match ← pick 10 with
  | 0 | 1 => do
    let a ← oneOf [univ 0,univ 0,.pi .many .index N (univ 0)]
    return .const {name := s!"X{i}", binding := ⟨← oneOf [.index,reuse],a⟩, body := some (← genBody d a), share := ← chance 50}
  | 2 | 3 | 4 => do
    let key := s!"F{i}"
    let ix ← if ← chance 40 then pure [← genTy d [] 0] else pure []
    let mut rows : List Row := []
    for _ in List.range (← pick 3) do
      let mut g : Ctx := []
      let mut fs : List Field := []
      for _ in List.range (← pick 3) do
        let f ← genField d g true ix
        fs := fs ++ [f]
        g := f.binding key :: g
      rows := rows ++ [⟨fs,← ix.mapM fun a => gen d g (lift g.length a) 1⟩]
    return .data key (← chance 60) ⟨ix,rows⟩
  | _ => do
    let a ← genTy d [] 2
    let m ← if ← chance 25 then pure Mode.index else modeFor d a
    -- A proof that counts nothing: generate it with every binder in reach.
    return .const {name := s!"c{i}", binding := ⟨m,a⟩, body := some (← genBody d a)}

structure Stats where
  columns : Nat := 0
  proposed : Nat := 0
  accepted : Nat := 0
  hiddenViews : Nat := 0
  /-- Families that mention an older constant. -/
  dependent : Nat := 0
  terms : Nat := 0
  touched : Nat := 0
  badFull : Nat := 0
  badFlat : Nat := 0
  badTerm : Nat := 0
  deriving Repr

def Stats.add (a b : Stats) : Stats := ⟨a.columns+b.columns,a.proposed+b.proposed,a.accepted+b.accepted,a.hiddenViews+b.hiddenViews,
  a.dependent+b.dependent,a.terms+b.terms,a.touched+b.touched,a.badFull+b.badFull,a.badFlat+b.badFlat,a.badTerm+b.badTerm⟩

def toBinder (b : Binder) : UK2.Binder := ⟨b.mode,b.ty⟩
def Declaration.act (d : Env) : Declaration → Option (String × Bool × UK2.Family)
  | .const _ => none
  | .data k s f => some (k,s,⟨f.indices.map d.act,f.rows.map fun r => ⟨r.fields.map (fun
      | .stored b => .stored ⟨b.mode,d.act b.ty⟩
      | .child m xs => .child m (xs.map d.act)),r.result.map d.act⟩⟩)

def flat (e : UK2.Env) (d : Env) (x : Declaration) : E UK2.Env :=
  match Declaration.act d x with
  | none => return e
  | some (k,s,f) => if s then UK2.declareData e k f else UK2.declare e k f

def lower (t : Expr) : Expr := subst [z] t

def showDecl : Declaration → String
  | .data k s f => s!"data {k} share={s} {repr f.indices} " ++ toString (f.rows.map fun r => (r.fields.map (fun | .stored b => s!"{repr b}" | .child m xs => s!"child {repr m} {repr xs}"),repr r.result))
  | .const e => s!"{e.name} share={e.share} {repr e.binding} := {repr e.body}"

def attempt (mu : Mutation) (size : Nat) : G (Stats × Option String) := do
  let .ok b := base | failure
  let mut full := b
  -- The view that is honest, without the mutation, is `full`.
  let mut st : Stats := {columns := 1}
  let mut e : UK2.Env := {}
  let mut log : List String := []
  for (k,s,f) in b.families.reverse do
    let .ok e' := flat e {} (.data k s f) | failure
    e := e'
  for i in List.range size do
    let seen ← full.defs.filterMapM fun (k,_) => (do if ← chance 50 then return some k else return none : G _)
    let view := hide full seen
    let some x ← (some <$> genDecl view i) <|> pure none | continue
    st := {st with proposed := st.proposed+1}
    if !(view.add x true mu).isOk then continue
    log := log ++ [s!"sees {seen}: {showDecl x}"]
    let mentions : Bool := match x with
      | .data _ _ f => (Declaration.act {defs := full.globals.map fun g => (g.name,.univ 7)} x).any fun (_,_,g) =>
          !(g.indices == f.indices) || (g.rows.zip f.rows).any fun (a,b) => !(a.result == b.result) || (a.fields.zip b.fields).any fun
            | (.stored p,.stored q) => !(p.ty == q.ty) | (.child _ p,.child _ q) => !(p == q) | _ => false
      | _ => false
    st := {st with accepted := st.accepted+1, hiddenViews := st.hiddenViews + (if seen.length < full.defs.length then 1 else 0), dependent := st.dependent + if mentions then 1 else 0}
    -- More visible bodies must not make an accepted declaration wrong.
    match full.add x true mu with
    | .error m => return ({st with badFull := st.badFull+1},some s!"[full view: {m}]\n{"\n".intercalate log}")
    | .ok next =>
      match flat e full x with
      | .error m => return ({st with badFlat := st.badFlat+1},some s!"[flat: {m}]\n{"\n".intercalate log}")
      | .ok e' => e := e'; full := next
  if let .error m := e.audit true then return ({st with badFlat := st.badFlat+1},some s!"[audit: {m}]\n{"\n".intercalate log}")
  for _ in List.range 12 do
    let seen ← full.defs.filterMapM fun (k,_) => (do if ← chance 50 then return some k else return none : G _)
    let view := hide full seen
    let some (a,t) ← (some <$> (do 
      let a ← if ← chance 60 then (do
          let e ← oneOf view.globals
          match ← nm view e.binding.ty with | .pi _ _ _ t => return lower t | t => return t) else genTy view [] 2
      return (a,← gen view [] a 4))) <|> pure none | continue
    let ok := match infer view 512 true [] t with
      | .ok p => (same view p.ty a).isOk && full.globals.zipIdx.all fun (g,i) => mu == .liveLaw || decide (Fits g.binding.mode (p.use i))
      | _ => false
    if !ok then continue
    st := {st with terms := st.terms+1, touched := st.touched + if full.act t == t then 0 else 1}
    let r := do
      let p ← UK2.infer e 512 true [] (full.act t)
      UK2.same p.ty (full.act a)
    if let .error m := r then
      return ({st with badTerm := st.badTerm+1},some s!"[term: {m}]\n{"\n".intercalate log}\n sees {seen}: {repr t}\n : {repr a}")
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
      if let some w := why then
        unless shown do
          shown := true
          IO.println s!"--- {repr mu}\n{(w.take 3000)}"
  IO.println s!"{repr mu} seed {seed}: {repr st}"
  return st
end DeclarationSearch

def main (args : List String) : IO UInt32 := do
  let [mu,seed,rounds] := args | return 2
  let some m := [("none",Decl.Mutation.none),("claim",.noClaim),("live",.liveLaw),("stored",.noStored)].lookup mu | return 2
  let s ← DeclarationSearch.campaign m seed.toNat! rounds.toNat! 9
  return if mu == "none" && s.badFull+s.badFlat+s.badTerm > 0 then 1 else 0
