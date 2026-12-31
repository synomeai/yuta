import Yuta.Surface.WindowRows

/-! Replay deletion in source. Split on observations, and use only facts
proved for earlier deletions. -/
namespace Surface.Window
open Yuta.Term
private abbrev Facts := List (String × Expr)
private abbrev Questions := List (String × Column)
private abbrev Leaf := String × List String
private abbrev Tree := StateT (Nat × List String) (Except String)

private def Query.atName (s : String) (q : Query) := term (if q.root == ":input" then s else q.root) q.path

private def hyp (hyps : Facts) (x : String) : String :=
  ((hyps.findIdx? (·.1 == x)).map fun k => s!"h{k}").getD "refl"

-- Give each state returned by a constructor its own pattern variable.
private partial def bindSlots (id : Nat) : Expr → StateM (List String) Expr
  | .global ":hole" => do
    let vars ← get
    let x := s!"dest{id}_{vars.length}"
    set (x::vars)
    return .global x
  | .intro k j xs => do return .intro k j (← xs.mapM (bindSlots id))
  | .pack t a b => do return .pack t (← bindSlots id a) (← bindSlots id b)
  | e => pure e

private partial def slots : Expr → List String
  | .global x => [x]
  | .intro _ _ xs => xs.flatMap slots
  | .pack _ a b => slots a ++ slots b
  | _ => []

private def ask (p : Problem) (x : String) : Questions :=
  p.window.map fun w => (term x w,p.sensor w)

private partial def splitTree (p : Problem) (leaf : Facts → Option Leaf)
    (todo : Questions) (known : Facts) : Tree String := do
    let (n,defs) ← get
    if n == 0 then throw "work limit"
    set (n-1,defs)
    if let some (body,more) := leaf known then
      set (n-1,more ++ defs)
      return body
    let (x,c)::xs := todo |
      throw (", ".intercalate (p.i.laws.map FnDecl.name) ++ ": no printable contradiction for this branch")
    if (known.lookup x).isSome then return ← splitTree p leaf xs known
    if !c.values.any containsState then
      let arms ← c.values.mapM fun v => do
        return (p.text v,← splitTree p leaf xs ((x,v)::known))
      return casesOn x arms
    -- Match before binding the continuations, so that even for a pair
    -- the equality in their domain is refined to reflexivity.
    let split := s!"split{n}"
    let eq := s!"shape{n}"
    let ks := c.values.zipIdx.map fun (_,j) => s!"k{j}"
    let mut types := []
    let mut arms := []
    let mut cases := []
    for (v,k) in c.values.zip ks do
      let (pat,vars) := (bindSlots n v).run []
      let args := vars.map (· ++ ": " ++ p.i.state)
      let shape := p.text pat
      types := types ++ [k ++ ": (" ++ ", ".intercalate (args ++ ["e: v == " ++ shape]) ++ ") -> Never"]
      arms := arms ++ [(shape,app "fn" ks ++ " { " ++ app k (vars ++ ["refl"]) ++ " }")]
      let facts := (":eq" ++ x,Expr.global eq)::(x,pat)::known
      let body ← splitTree p leaf (vars.flatMap (ask p) ++ xs) facts
      cases := cases ++ [app "fn" (vars ++ [eq]) ++ " { " ++ body ++ " }"]
    let defn := "law " ++ split ++ "(v: " ++ result c.fn ++ "): (" ++ ", ".intercalate types ++
      ") -> Never { " ++ casesOn "v" arms ++ " }\n"
    modify fun (fuel,ds) => (fuel,defn::ds)
    return app split (x::cases)

-- For evaluation only, turn the fresh variables into their observed tuples.
private def observed (p : Problem) (known : Facts) (e : Expr) : Option Expr := do
  let mut v := e
  for x in slots e do
    let u ← p.window.mapM fun w => known.lookup (term x w)
    v := replace (.global x) (state u) 0 v
  return v

-- The diagnostic printer abbreviates a split to "(open ...)". In a
-- lemma type the actual projections must be printed.
private partial def projections (p : Problem) (n : Nat) : Expr → Expr
  | .split x _ t =>
    let a := s!"part{n}"
    let b := s!"rest{n}"
    let print := fun e => p.w.print [] (projections p (n+1) e)
    .global ("{ let (" ++ a ++ ", " ++ b ++ ") = " ++ print x ++ "; " ++
      print (subst [.global b,.global a] t) ++ " }")
  | .app f a => .app (projections p n f) (projections p n a)
  | .fam k xs => .fam k (xs.map (projections p n))
  | .intro k j xs => .intro k j (xs.map (projections p n))
  | .sigma k u a b => .sigma k u (projections p n a) (projections p n b)
  | e => e

-- Use different variables even for two indices that compute to the
-- same constructor. Rewriting one must not accidentally move the other.
private def transport (p : Problem) (r : Rule) (t : Expr) (nm : String) : String :=
  let qs := r.queries.zipIdx
  let vars : String → List String := fun a => qs.map fun (q,j) => s!"index {a}{j}: {result (p.sensor q.path).fn}"
  let claim := fun (a : String) => p.w.print [] (projections p 0 (qs.foldl (fun e (q,j) => replace q.expr (.global s!"{a}{j}") 0 e) t))
  let eqs := qs.map fun (_,j) => s!"u{j}: x{j} == y{j}"
  let body := String.join (qs.map fun (_,j) => s!"rewrite <- u{j}; ")
  "law " ++ app nm (vars "x" ++ vars "y" ++ eqs ++ ["proof: " ++ claim "x"]) ++
    ": " ++ claim "y" ++ " { " ++ body ++ "proof }\n"

private def move (r : Rule) (s : String) (hyps : Facts) (known : Facts) (p : Problem)
    (nm value : String) (back : Bool) : String :=
  let xs := r.queries.map (Query.atName s)
  let ys := xs.map fun x => p.text ((known.lookup x).getD default)
  let es := xs.map fun x =>
    match known.lookup (":eq" ++ x) with
    | some (.global h) => h
    | _ => hyp hyps x
  if es.all (· == "refl") then value
  else app nm ((if back then ys ++ xs else xs ++ ys) ++
    (if back then es.map fun h => if h == "refl" then h else "match " ++ h ++ " { refl => refl; }" else es) ++ [value])

-- An empty indexed family need not have an empty constructor list.
-- Abstract its indices before splitting the evidence, then refine each
-- constructor's indices with the known equations.
private def exclude (p : Problem) (k : String) (ix : List Expr) (proof : String) : Option Leaf := do
  let d ← p.i.data.find? (fun d => p.key d.name == k)
  let cs ← d.ctors
  let vals := ix.map p.text
  let nm := "reject" ++ d.name ++ String.join (vals.map fun x => "_" ++ String.join (x.toList.map fun c => toString c.toNat ++ "_"))
  let vars := d.indices.zipIdx.map fun (q,j) => s!"index ix{j}: {ty q}"
  let names := ix.zipIdx.map fun (_,j) => s!"ix{j}"
  let eqs := vals.zipIdx.map fun (v,j) => s!"e{j}: ix{j} == {v}"
  let args := vars ++ ["fact: " ++ app d.name names] ++ eqs
  let arms ← cs.mapM fun c => do
    let (_,res) ← c.result.bind unpack
    let mut seen := []
    let mut checks := []
    let mut mismatch := none
    for ((a,v),j) in (res.zip vals).zipIdx do
      if c.fields.any (·.name == a.text) && (seen.lookup a.text).isNone then
        seen := (a.text,v)::seen
        checks := s!"e{j}"::checks
      else if (seen.lookup a.text).getD a.text != v then
        mismatch := some s!"e{j}"
        break
    let some bad := mismatch | none
    let body := checks.foldl (fun b h => casesOn h [("refl",b)]) (casesOn bad [])
    return (app c.name (c.fields.map Param.name),body)
  let defn := "law " ++ app nm args ++ ": Never { " ++ casesOn "fact" arms ++ " }\n"
  return (app nm (vals ++ [proof] ++ vals.map (fun _ => "refl")),[defn])

private partial def absurd (p : Problem) (t : Expr) (proof : String) (j : Nat) : Option Leaf := do
  if let .sigma _ _ a b := t then
    let x := s!"left{j}"
    let y := s!"right{j}"
    let (bad,more) ← if (← (evidence p a).toOption).isNone then absurd p a x (j+1)
      else absurd p (subst [.global x] b) y (j+1)
    return (s!"let ({x}, {y}) = {proof}; {bad}",more)
  if let .fam k ix := t then
    if !isEq k then
      if let some leaf := exclude p k ix proof then return leaf
  return ("let absurdity: " ++ p.w.print [] t ++ " = " ++ proof ++ "; match absurdity { }",[])

private def refuteRule (p : Problem) (s : String) (hyps known : Facts) (entry : Rule × Nat) : Option Leaf := do
  let (r,j) := entry
  let env ← r.queries.mapM fun q => do return (q.expr,← observed p known (← known.lookup (q.atName s)))
  let mut args := r.fixed
  for ((h,t),k) in r.premises.zipIdx do
    let t ← (instantiate p env t).toOption
    let some e ← (evidence p t).toOption | none
    args := (h,move r s hyps known p s!"prem{j}_{k}" e true)::args
  let t ← (instantiate p env r.goal).toOption
  guard (← (evidence p t).toOption).isNone
  let xs := r.law.params.map fun q => if some q.name == r.variable_ then s else (args.lookup q.name).getD "refl"
  absurd p t (move r s hyps known p s!"claim{j}" (app r.law.name xs) false) 0

private def deleted (p : Problem) (extra hyps : Facts) (bans : List (Vector × String)) (x : String) (known : Facts) : Option Leaf := do
  let v ← p.window.mapM fun w => known.lookup (term x w)
  let lemma_ ← bans.lookup v
  let args := extra.map Prod.fst ++ p.window.map (term x)
  return (app lemma_ (x :: args.map (hyp hyps)),[])

private def bansFor (p : Problem) (dead : List Vector) (assumed : Facts) (batch : Nat) :
    Tree (List (String × String) × List (Vector × String)) := do
  let xs := p.window.map (term "z")
  let next := (p.actions.filter Column.transition).map fun a => applyAt a.key "z"
  let rules := p.rules.zipIdx.filter (·.1.variable_.isSome)
  let queries := (rules.flatMap fun (r,_) => r.queries.map fun q => (q.atName "z",p.sensor q.path)) ++
    next.flatMap (ask p) ++
    (p.actions.filter (!·.transition)).map fun c => (applyAt c.key "z",c)
  let mut bans := []
  let mut lemmas := []
  for (v,j) in dead.zipIdx do
    let nm := s!"gone{batch}_{j}"
    let needed := assumed ++ xs.zip v
    let args := needed.zipIdx.map fun ((x,b),k) => s!"h{k}: {x} == {p.text b}"
    let leaf := fun (known : Facts) =>
      (rules.findSome? (refuteRule p "z" needed known)) <|>
        (next ++ known.flatMap fun (key,e) => if key.startsWith ":eq" then [] else slots e).findSome? fun x => deleted p assumed needed bans x known
    let todo := queries.filter fun (x,_) => (needed.lookup x).isNone
    let body ← splitTree p leaf todo needed
    let text := "law " ++ app nm (("z: " ++ p.i.state)::args) ++ ": Never { " ++ body ++ " }\n"
    lemmas := (nm,text)::lemmas
    bans := (v,nm)::bans
  return (lemmas,bans)

def deny (p : Problem) (groups : List Table) : Tree String := do
  let mut lemmas := []
  let mut tables := []
  for (t,j) in groups.zipIdx do
    let assumed := t.roots.flatMap fun (x,v) => (p.window.map (term x)).zip ((target v).getD [])
    let (part,bans) ← bansFor p t.dead assumed j
    lemmas := part ++ lemmas
    tables := (assumed,bans)::tables
  let starts := p.starts.filter Column.transition |>.map Column.key
  let leaf := fun known =>
    (p.rules.zipIdx.findSome? (refuteRule p (starts.headD "") [] known)) <|>
      tables.findSome? fun (assumed,bans) => do
        guard (assumed.all fun pair => known.contains pair)
        starts.findSome? fun x => deleted p assumed [] bans x known
  let initial := starts.flatMap (ask p) ++ (p.starts.filter (!·.transition)).map fun c => (c.key,c)
  let body ← splitTree p leaf initial []
  let mut proof := "law no: Never { " ++ body ++ " } }"
  for (nm,text) in lemmas do
    if proof.contains (nm ++ "(") then proof := text ++ proof
  for (r,j) in p.rules.zipIdx do
    let parts := (s!"claim{j}",r.goal)::(r.premises.zipIdx.map fun ((_,t),k) => (s!"prem{j}_{k}",t))
    for (nm,t) in parts do
      if proof.contains (nm ++ "(") then proof := transport p r t nm ++ proof
  proof := String.join (← get).2.eraseDups ++ proof
  return "Spec Refutation { data Never { } }\nProof Contradiction : Refutation { use " ++ p.i.spec.name ++ ";\n" ++ proof

end Surface.Window
