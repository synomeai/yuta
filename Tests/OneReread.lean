import Yuta.Surface.Reread

/-! Break the translation on purpose. Every changed function, law and type
must be noticed by reading the source again, even where the kernel would
accept the changed term. -/
namespace Tests.OneReread
open UK2 UK2.Expr Surface

/-- All terms that differ from `t` in one place that can matter: another
constructor, variable or function, or two exchanged branches or fields.
Motives and annotations are left alone, since they never reach a result. -/
partial def changes (w : World) (n : Nat) (t : Expr) : List Expr :=
  let list := fun (xs : List Expr) (k : List Expr → Expr) =>
    xs.zipIdx.flatMap fun (x,i) => (changes w n x).map fun y => k (xs.set i y)
  let swaps := fun (xs : List Expr) (k : List Expr → Expr) =>
    (List.range (xs.length-1)).filterMap fun i =>
      let (a,b) := (xs[i]?.getD default,xs[i+1]?.getD default)
      if a == b then none else some (k ((xs.set i b).set (i+1) a))
  match t with
  | .var i => (if i+1 < n then [.var (i+1)] else []) ++ (if i > 0 then [.var (i-1)] else [])
  | .global k => (w.defs.filter fun (j,_) => j != k).take 2 |>.map fun (j,_) => .global j
  | .lam k b a t => (changes w (n+1) t).map (.lam k b a)
  | .pi k b a t => (changes w n a).map (.pi k b · t) ++ (changes w (n+1) t).map (.pi k b a)
  | .sigma b c a t => (changes w n a).map (.sigma b c · t) ++ (changes w (n+1) t).map (.sigma b c a)
  | .app f x => (changes w n f).map (.app · x) ++ (changes w n x).map (.app f)
  | .pack a x y => (changes w n x).map (.pack a · y) ++ (changes w n y).map (.pack a x)
  | .split x m b => (changes w n x).map (.split · m b) ++ (changes w (n+2) b).map (.split x m)
  | .fam k xs => list xs (.fam k) ++ swaps xs (.fam k)
  | .intro k j xs =>
    let rows := ((w.env.families.lookup k).map (·.2.rows)).getD []
    let other := rows.zipIdx.filterMap fun (r,i) =>
      if i != j && r.fields.length == xs.length then some (.intro k i xs) else none
    other ++ list xs (.intro k j) ++ swaps xs (.intro k j)
  | .elim k r m bs x => list bs (.elim k r m · x) ++ swaps bs (.elim k r m · x) ++ (changes w n x).map (.elim k r m bs)
  | _ => []

def load (paths : List String) : IO (List Module × World) := do
  let mut all : List Module := []
  for p in paths do all := all ++ (← IO.ofExcept (parse p (← IO.FS.readFile s!"Examples/{p}.yuta")))
  let {world := w, ..} ← IO.ofExcept (build all)
  -- The numbers written out, which is what the reader compares.
  all ← IO.ofExcept (w.written all)
  IO.ofExcept (Reread.compare all w)
  return (all,w)

structure Tally where
  noticed : Nat := 0
  /-- Changes that leave every result as it was. -/
  equal : Nat := 0
  missed : List String := []

/-- Try at most `most` changes, spread over the whole term. -/
def spread (most : Nat) (xs : List α) : List α :=
  let step := xs.length / most + 1
  xs.zipIdx.filterMap fun (x,i) => if i % step == 0 then some x else none

def trial (name : String) (all : List Module) (w : World) (r : Tally) : Tally :=
  if (Reread.compare all w).isOk then {r with missed := name :: r.missed} else {r with noticed := r.noticed+1}

/-- Calls that reach every case of a function that has an impossible one. A
change in the impossible case cannot be noticed, and never matters. -/
def reached : List (String × List (List String)) :=
  [("LocalOps.pred",[["S(0)","0","refl"],["S(S(0))","S(0)","refl"],
    ["S(S(S(0)))","S(S(0))","refl"]]),
   ("PairsOps.read",[["Empty","0"],["Bind(Two(Unit, Unit), Empty)","0"],["Bind(Unit, Bind(Shut(Empty), Empty))","S(0)"]]),
   ("LargeOps.head[Large.Nat]",[["Cons(0, Nil)","refl"],["Cons(S(0), Cons(0, Nil))","refl"]]),
   ("Large.join[Large.Rose[Large.Nat]]",[["Nil","Cons(Node(0, Nil), Nil)"],
    ["Cons(Node(0, Nil), Cons(Node(S(0), Nil), Nil))","Cons(Node(0, Cons(Node(0, Nil), Nil)), Nil)"]]),
   ("LargeOps.open",[["End","Ticket(0)"],["And(Leaf(Ticket(0)), End)","Ticket(S(0))"],
    ["And(Fork(And(Leaf(Ticket(S(0))), End)), And(Leaf(Ticket(0)), End))","Ticket(0)"]]),
   ("IndexedOps.zip[Indexed.Nat, Indexed.Bit]",[["0","None","None"],
    ["S(0)","More(0, S(0), None)","More(0, On, None)"],
    ["S(S(0))","More(S(0), 0, More(0, S(0), None))","More(S(0), On, More(0, Off, None))"]])]

/-- Whether two terms give the same answers wherever `key` can be called. -/
def sameCalls (w : World) (key : String) (t u : Expr) : Bool :=
  (reached.lookup key).any fun calls => calls.all fun xs =>
    let call : M Bool := do
      let some (e : FnEntry) := w.fns.lookup key | return false
      let .done f := e.state | return false
      let (args,_) ← xs.foldlM (fun (args,ty) src => do
        let .pi _ _ a b ← normal ty | throw (.said "arity")
        let x ← full (← check {mods := e.scope} (← parseTerm src) a)
        return (args ++ [x],subst [x] b)) (([] : List Expr),f.ty)
      return (← normal (apps t args)) == (← normal (apps u args))
    match call.run w with
    | .ok (b,_) => b
    | .error _ => false

def suite (paths : List String) (most : Nat) : IO Tally := do
  let (all,w) ← load paths
  let mut r : Tally := {}
  for (k,t) in w.defs do
    for t' in spread most (changes w 0 t) do
      -- An unreachable branch, or a function that ignores its input.
      if (computeAt 512 t').toOption == (computeAt 512 t).toOption then r := {r with equal := r.equal+1}; continue
      if sameCalls w k t t' then r := {r with equal := r.equal+1}; continue
      r := trial s!"{k}: {repr t'}" all {w with defs := w.defs.map fun (j,u) => (j,if j == k then t' else u)} r
  for (k,e) in w.fns do
    let e : FnEntry := e
    let .done f := e.state | continue
    if !f.law || f.key != k then continue
    for t in spread most (changes w 0 f.ty) do
      if (computeAt 512 t).toOption == (computeAt 512 f.ty).toOption then r := {r with equal := r.equal+1}; continue
      let globals := w.env.globals.map fun g => if g.name == k then {g with binding := {g.binding with ty := t}} else g
      r := trial s!"{k}: {repr t}" all {w with
        env := {w.env with globals}
        bySource := ⟨_,rfl⟩
        fns := w.fns.map fun (j,(e : FnEntry)) => (j,if j == k then {e with state := .done {f with ty := t}} else e)} r
    r := trial s!"{k} unchecked" all {w with env := {w.env with globals := w.env.globals.filter (·.name != k)}} r
  for (k,info,f) in w.env.families do
    let put := fun (g : Family) => {w with env := {w.env with families := w.env.families.map fun (j,b,h) =>
      if j == k then (k,info,g) else (j,b,h)}}
    if w.insts.any (·.family == k) then
      for i in List.range f.rows.length do
        let some row := f.rows[i]? | continue
        r := trial s!"{k} without {i}" all (put {f with rows := f.rows.eraseIdx i}) r
        unless row.fields.isEmpty do
          r := trial s!"{k}, {i} short" all (put {f with rows := f.rows.set i {row with fields := row.fields.dropLast}}) r
    else if isEq k && w.fns.any (fun (_,(e : FnEntry)) => match e.state with
        | .done f => f.law && namesFamily k f.ty
        | _ => false) then
      -- An equality that would hold between any two values.
      let some row := f.rows.head? | continue
      let last := row.result.length-1
      r := trial s!"{k} trivial" all (put {f with rows := [{row with result := row.result.set last (.var 1)}]}) r
  return r

/-- 展開器を通さず、同じ大域名を数える項と数えない項から直接参照する。 -/
private def lawMode : IO Unit := do
  let spec := "Spec S { data B { T; } law eq: T == T; }"
  for (src,k) in [(spec,"S.eq"), (spec ++ " Proof P : S { law eq { refl } }","P.eq")] do
    let ms ← IO.ofExcept (parse "law" src)
    let b ← IO.ofExcept (build ms)
    IO.ofExcept (Reread.everything ms b)
    let env := b.world.env
    let some e := env.globals.find? (·.name == k) | throw (IO.userError k)
    let push := fun mode => env.kernel.push (.const "test" ⟨mode,e.binding.ty⟩ (some (.global k)))
    unless (push .index).isSome && (push reuse).isNone && !env.kernel.accepts (.global k) e.binding.ty do
      throw (IO.userError s!"kernel usage of {k}")

def main : IO Unit := do
  lawMode
  let work ← [(["Lex"],1000),(["Words"],12),(["Laws"],6),(["Count"],12),(["Local"],60),(["Nest"],12),(["Large"],12),(["Deep"],12),(["Indexed"],12),(["Box/Spec","Box/Twice","Box/Client"],12),(["Compiler"],12),(["Desk"],12),(["Frame/Spec","Frame/Direct"],12),
    (["Loans/Spec","Loans/Slips","Loans/Promises"],2),(["Queue/Spec","Queue/Chain","Queue/Client"],12),
    (["Machine/Spec","Machine/Counter"],12),(["Policy/Spec","Policy/Recent"],12),(["Guarded"],12),(["Shelf"],6),(["Pairs"],12),
    (["Sort/Spec","Sort/Direct"],6)].mapM fun (p,n) =>
      return (p,← IO.asTask (suite p n))
  let mut bad := false
  for (p,t) in work do
    let r ← IO.ofExcept t.get
    IO.println s!"{p.getLast!}: {r.noticed} changes noticed, {r.equal} without effect, {r.missed.length} missed"
    for m in r.missed.take 3 do IO.println s!"  missed {m.take 700}"
    bad := bad || !r.missed.isEmpty
  if bad then throw (IO.userError "a changed translation was not noticed")

end Tests.OneReread

def main := Tests.OneReread.main
