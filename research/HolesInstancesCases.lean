import Yuta.Surface.Approval
open Surface UK2

def readPart (s : String) : Except String Kernel := do
  return (← build (← parse "case" s)).world.env.kernel

def machines := "Spec A { data State; fn begin: State; }
Spec B { data State; fn begin: State; } "
def branches := "Spec Histories { use A; fn run: A.State { A.begin } }
Spec Other { use A; fn read(s: A.State): A.State { s } }
Spec Client { use A; use Histories; use Other; fn both: A.State { read(run) } }"
def lists := "Spec Lists { data List[X] { Nil; Cons(X, List[X]); } }
Spec Use { use A; use B; use Lists; data T { C(List[A.State]); }
fn a: List[A.State] { Cons(A.begin, Nil) }
fn b: List[B.State] { Cons(B.begin, Nil) }
fn ok: T { C(a) } "
def ctors := "Spec A { data H { Then; } }
Spec B { data H { Then; } }
Spec Client { use A; use B; "
def twice := "Spec M { data Bit { O; I; } fn step(x: Bit): Bit; }
Spec N { use M; fn step(x: Bit): Bit; }
Impl Count : M { fn step(x) { match x { O => I; I => O; } } }
Impl Twice : N { use M; fn step(x) { M.step(M.step(x)) } }"
def cycle := "Spec A { fn a: ABit; data ABit { X; } }
Spec B { fn b: BBit; data BBit { Y; } }
Impl X1 : A { use B; fn a { match b { Y => X; } } }
Impl Y1 : B { use A; fn b { match a { X => Y; } } }"
def exampleCases : List (String × Bool × String) := [
  ("own",true,machines ++ "Spec C { use A; use B; fn f: B.State { B.begin } }"),
  ("cross",false,machines ++ "Spec C { use A; use B; fn f: B.State { A.begin } }"),
  ("shared",true,machines ++ "Spec C { use A; fn f: A.State { A.begin } }"),
  ("diamond",true,machines ++ branches),
  ("lists",true,machines ++ lists ++ "}"),
  ("wrong list",false,machines ++ lists ++ "fn bad: T { C(b) } }"),
  ("twice",true,twice),
  ("cycle",false,cycle),
  ("self",false,"Spec M { data Bit { O; I; } fn step(x: Bit): Bit; }
    Impl X : M { use M; fn step(x) { M.step(x) } }"),
  ("expected",true,ctors ++ "fn f: A.H { Then } }"),
  ("qualified",true,ctors ++ "fn f: B.H { B.Then } }"),
  ("ambiguous",false,ctors ++ "fn f: A.H { let x = Then; A.Then } }"),
  ("reverse ambiguous",false,(ctors.replace "use A; use B;" "use B; use A;") ++
    "fn f: A.H { let x = Then; A.Then } }"),
  ("resource",true,"Spec S { type State; } Spec L { use S; type T { C(once s: State); } }"),
  ("copied",true,"Spec S { data State; } Spec L { use S; type T { C(once s: State); } }"),
  ("law",true,"Spec S { data B { Z; W; } law eq(x: B): x == x; }
      Spec L { use S; law again(x: B): x == x; }
Proof ByL : L { use S; law again(x: B): x == x { eq(x) } }"),
  ("proof",true,"Spec S { data B { Z; W; } law eq(x: B): x == x; }
      Impl X : S { } Proof P : S(X) { law eq(x) { match x { Z => refl; W => refl; } } }"),
  ("empty",true,"Spec Bad { data Void { } law absurdity: Void; }
    Spec Use { use Bad; law boom: Void; }
Proof ByUse : Use { use Bad; law boom: Void { absurdity } }")]
def requireTrue (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

def get {α} (a : Option α) (msg : String) : IO α :=
  match a with
  | some v => pure v
  | none => throw (IO.userError msg)

def part (key : String) : IO Kernel := do
  let (_,_,s) ← get (exampleCases.find? (·.1 == key)) key
  IO.ofExcept (readPart s)

def replay (k : Kernel) : IO Unit := do
  let m ← get (k.module.items.reverse.foldlM
    (fun m i => OneContext.Module.push k.log.tabled.table.2.ready m i) .empty) "replay"
  for i in [:m.items.length] do
    requireTrue (m.scope.sub i == k.module.scope.sub i) "replayed value"

def val (k : Kernel) (key : String) := k.module.scope.at_ (k.look key 0)

-- 入力部品は未リンク。番号から穴を引き、本文と表層の名前に同じ写像を使う。
def attach (d p : Kernel) (tag : String) (args : List (String × String)) : Option Kernel := do
  let rename := fun k => (args.lookup k).getD (tag ++ k)
  let slots := (List.range p.module.items.length).reverse.map fun j =>
    p.level.toList.findSome? fun (k,i) => if i == j then args.lookup k else none
  let out ← d.link p slots rename (UK3.SigMap.act {glob := fun k => .global (rename k)})
  return p.needs.toList.foldl (fun acc (k,_) => acc.learn p k (tag ++ k) rename) out

def base : IO Kernel := do
  let mut d ← IO.ofExcept (readPart "Spec Base { data Count { Z; W; } data Flip { Off; On; } type Coin { Pay; } }")
  for (ty,mode) in [("Count",YutaUsage.Mode.copied),("Flip",.copied),("Coin",.index)] do
    let name := "Base." ++ ty
    d ← get (d.push (.const ty ⟨mode,.univ 0⟩ (some (.fam name [])))) ty
    d ← get (d.push (.const (ty ++ "0") ⟨reuse,.fam name []⟩ (some (.intro name 0 [])))) name
  return d

def assignments (a b : String) := [("A.State",a),("A.begin",a ++ "0"),("B.State",b),("B.begin",b ++ "0")]

def families (d : Kernel) : IO Unit := do
  let own ← part "own"
  requireTrue (own.accepts (.global "A.begin") (.global "A.State") &&
    !own.accepts (.global "A.begin") (.global "B.State")) "abstract State"
  for name in ["Count","Flip"] do
    let k ← get (attach d own "client/" (assignments "Count" name)) name
    replay k
    requireTrue (k.accepts (.global "Count0") (.global name) == (name == "Count")) "concrete State"
  let step ← part "twice"
  let bit ← get (step.needs.get? "M.Bit") "Bit"
  for i in [:2] do
    let x := Expr.intro bit.name i []
    requireTrue ((← IO.ofExcept (compute (.app (val step "Twice.step") x))) == x) "Twice"
  let diamond ← part "diamond"
  let x ← get (attach d diamond "X/" (assignments "Count" "Count")) "diamond X"
  let y ← get (attach x diamond "Y/" (assignments "Count" "Count")) "diamond Y"
  replay y
  let crossing := Expr.app (.global "Y/Other.read") (.global "X/Histories.run")
  requireTrue (y.accepts crossing (.global "Count")) "shared diamond"
  let apart ← get (attach x diamond "Y/" (assignments "Flip" "Flip")) "different diamond"
  requireTrue (!apart.accepts crossing (.global "Flip")) "different diamond"
  for key in ["X/Client.both","Y/Client.both"] do
    requireTrue ((← IO.ofExcept (compute (val y key))) == val d "Count0") key
  let p ← part "lists"
  let one ← get (attach d p "X/" (assignments "Count" "Count")) "lists X"
  let two ← get (attach one p "Y/" (assignments "Count" "Flip")) "lists Y"
  replay two
  for tag in ["X/","Y/"] do
    let a ← get (two.needs.get? (tag ++ "Lists.List[A.State]")) "A"
    let b ← get (two.needs.get? (tag ++ "Lists.List[B.State]")) "B"
    requireTrue (a.name == b.name && (a.args == b.args) == (tag == "X/") &&
      two.fams.need a.name == [0]) "List arguments"
  requireTrue (attach d p "bad/" [("A.State","Count"),("A.begin","Flip0"),
    ("B.State","Flip"),("B.begin","Flip0")] |>.isNone) "bad filler"
  let r ← part "resource"
  let c ← part "copied"
  let unfilled ← get (attach d r "U/" []) "unfilled"
  let alias ← get (unfilled.needs.get? "U/L.T") "unfilled alias"
  requireTrue (unfilled.module.scope.ctx.length == 1 &&
    !unfilled.level.contains "U/S.State" && !unfilled.open_.contains "U/S.State" &&
    alias.args == [.global "U/S.State"]) "unregistered hole"
  IO.println "unfilled hole: exists in context, missing in name tables"
  let a ← get (attach d r "A/" [("S.State","Count")]) "data"
  let b ← get (attach a r "B/" [("S.State","Coin")]) "type"
  replay b
  let u ← get (b.needs.get? "A/L.T") "resource A"
  let v ← get (b.needs.get? "B/L.T") "resource B"
  let w ← get (c.needs.get? "L.T") "copied"
  requireTrue (u.name == v.name && u.args != v.args && b.fams.need u.name == [] &&
    u.name == w.name && c.fams.need w.name == [0]) "need"
  requireTrue ((attach d c "C/" [("S.State","Coin")]).isNone &&
    (OneContext.union r.log c.log).isNone) "copied hole / conflicting need"
  IO.println "diamond, List, type/data, mismatches OK"
  -- 名前を衝突させる対照。一方の名前が残るが、追加された項目は別の値。
  let clash ← get (attach one p "X/" (assignments "Flip" "Flip")) "collision"
  replay clash
  let i ← get (p.level.get? "Use.a") "Use.a"
  let actual := clash.module.scope.sub (p.module.items.length-1-i)
  let oldList ← get (clash.needs.get? "X/Lists.List[A.State]") "old List"
  requireTrue (oldList.args == [val d "Count"]) "alias shadow"
  requireTrue (val clash "X/Use.a" == val one "X/Use.a" && val clash "X/Use.a" != actual) "shadow"
  IO.println "collision: first lookup retained, second value differs"
  -- 新しい名前でも、fills と rename の対応がずれると別の実体を指す。
  let wrong := fun key => if key == "S.State" then "Count" else "Z/" ++ key
  let z ← get (d.link r [some "Coin"] wrong id) "inconsistent substitution"
  let z := z.learn r "L.T" "Z/L.T" wrong
  let named ← get (z.needs.get? "Z/L.T") "Z/L.T"
  requireTrue (z.module.scope.sub 0 == val d "Coin" && named.args == [val d "Count"]) "wrong alias"
  replay z
  IO.println "inconsistent rename: hole=Coin alias=Count"

def evidence (d : Kernel) : IO Unit := do
  let p ← part "law"
  let m ← part "proof"
  let r ← IO.ofExcept (readPart "Spec S { data B { Z; W; } law eq(x: B): x == x; }
    Impl Y : S { } Proof R : S(Y) { law eq(x) { refl } }")
  let both ← get (attach m r "Y/" []) "proofs"
  let l ← get (attach both p "A/" [("S.eq","P.eq")]) "cases"
  let k ← get (attach l p "B/" [("S.eq","Y/R.eq")]) "refl"
  replay k
  requireTrue (val k "A/L.again" != val k "B/L.again") "different proofs"
  -- 表層のこの law は reuse。型を保って index の穴、index の本体を直接作る。
  let some i := p.module.items[1]? | throw (IO.userError "law")
  let start : Kernel := {fams := p.fams,log := p.log,module := .empty}
  let h ← get (start.extend "h" ⟨.index,i.ty,none⟩ id) "index"
  let q ← get (h.extend "q" ⟨.index,lift 1 i.ty,some (.var 0)⟩ id) "index body"
  requireTrue ((h.extend "live" ⟨reuse,lift 1 i.ty,some (.var 0)⟩ id).isNone) "live law"
  requireTrue (p.module.scope.names[1]? == some reuse) "surface law mode"
  let a ← get (both.link q [none,some "P.eq"] id id) "index A"
  let b ← get (a.link q [none,some "Y/R.eq"] id id) "index B"
  replay b
  requireTrue (b.module.scope.sub 2 == val both "P.eq" &&
    b.module.scope.sub 0 == val both "Y/R.eq" && b.module.scope.names.take 4 == List.replicate 4 .index) "index mix"
  let bad ← part "empty"
  requireTrue ((bad.emptyLaw? "Use.boom").isSome) "empty certificate"
  let openA ← get (attach d bad "A/" []) "open"
  let other ← get (attach openA p "B/" []) "open B"
  replay other
  requireTrue ((other.emptyLaw? "A/Use.boom").isSome && !(other.module.items.all (·.body.isSome))) "empty open"
  requireTrue ((attach d bad "A/" [("Bad.absurdity","Count0")]).isNone) "false closure"
  -- 同じ部品を Void と Count に特殊化する。前者の証拠だけが残る。
  let d ← get (d.push (.data "Void" true false ⟨[],[]⟩ none)) "Void"
  let d ← get (d.push (.const "V" ⟨.copied,.univ 0⟩ (some (.fam "Void" [])))) "V"
  let t ← get ((default : Kernel).push (.const "T" ⟨.copied,.univ 0⟩ none)) "T"
  let t ← get (t.push (.const "ax" ⟨.index,.global "T"⟩ none)) "ax"
  let t ← get (t.push (.const "useAx" ⟨.index,.global "T"⟩ (some (.global "ax")))) "useAx"
  let first ← get (attach d t "A/" [("T","V")]) "A open"
  let last ← get (attach first t "B/" [("T","Count"),("ax","Count0")]) "B whole"
  replay last
  requireTrue (last.module.scope.ctx.length == 1 && val last "A/useAx" == .var 0 &&
    val last "B/useAx" == val d "Count0") "remaining assumption"
  IO.println "index proofs and open contradiction OK"

-- linkAll の実装を使わず、元の相対参照を保ち、穴だけを実際の番号に置き換える。
def trial (d p : Kernel) (tag : String) (args : List (String × String)) : IO (Option Kernel) := do
  let linked := attach d p tag args
  let u ← get (OneContext.union d.log p.log) "trial table"
  let mut xs := d.module.items
  for (i,n) in p.module.items.reverse.zipIdx do
    let some (key,_) := p.level.toList.find? (·.2 == n) | throw (IO.userError "part level")
    let j := (args.lookup key).bind (d.level.get? ·)
    let body := i.body.orElse fun _ => j.map fun v => Expr.var (xs.length-1-v)
    xs := {i with body} :: xs
  let again := xs.reverse.foldlM (fun m i => OneContext.Module.push u.log.tabled.table.2.ready m i) .empty
  requireTrue (linked.isSome == again.isSome) s!"decision {tag} {args}"
  if let some k := linked then
    let m ← get again "rebuild"
    requireTrue (k.module.items.length == xs.length && k.module.scope.names == m.scope.names) "length/mode"
    for (i,j) in k.module.items.zip xs do
      requireTrue (i.mode == j.mode && i.ty == j.ty && i.body == j.body) "entry"
    for i in [:xs.length] do
      requireTrue (k.module.scope.sub i == m.scope.sub i) "substitution"
    for (key,n) in p.level.toList do
      if p.bodies.contains key then
        requireTrue (k.level.get? (tag ++ key) == some (d.module.items.length+n)) "level"
    for (_,a) in p.needs.toList do
      requireTrue (k.fams.need a.name == p.fams.need a.name && k.fams.sig.find a.name == p.fams.sig.find a.name) "table"
  return linked

def randomized (d : Kernel) : IO Unit := do
  let mut rng := mkStdGen 27122026
  let mut good := 0
  let mut bad := 0
  let ps ← ["diamond","lists","resource","own","empty"].mapM part
  -- 既知の need 衝突は families で別に検査し、ここでは表の合併後の判断を比べる。
  let cp ← IO.ofExcept (readPart "Spec S { data State; } Spec Copy { use S; type T { C(once s: State); } }")
  let ps := cp :: ps
  for round in [:80] do
    let mut k := d
    let mut order := ps
    for step in [:ps.length] do
      let (i,r) := randNat rng 0 (order.length-1)
      let (j,r) := randNat r 0 31
      rng := r
      let p ← get order[i]? "choose"
      order := order.eraseIdx i
      let a := if j % 2 == 0 then "Count" else "Flip"
      let b := if j / 2 % 2 == 0 then "Count" else "Flip"
      let args := if p.level.contains "S.State" then [("S.State",if j % 2 == 0 then a else "Coin")]
        else if p.level.contains "Bad.absurdity" then (if j % 2 == 0 then [] else [("Bad.absurdity","Count0")])
        else match j / 8 with
        | 0 => ("A.begin",b ++ "0") :: assignments a b
        | 1 => ("B.State","Coin") :: assignments a b
        | 2 => [("A.State",a),("B.State",b)]
        | _ => assignments a b
      match ← trial k p s!"{round}/{step}/" args with
      | none => bad := bad + 1
      | some out => k := out; good := good + 1
  requireTrue (good > 0 && bad > 0) "coverage"
  IO.println s!"seed 27122026: {good} accepted, {bad} rejected, no disagreement"

def main : IO Unit := do
  for (label,want,s) in exampleCases do
    match readPart s with
    | .error e =>
      requireTrue (!want && e.contains (match label with
        | "cycle" => "circle" | "self" => "calls itself"
        | "ambiguous" | "reverse ambiguous" => "not clear" | _ => "type mismatch")) e
      IO.println s!"{label} rejected: {e}"
    | .ok k =>
      requireTrue want label
      replay k
      IO.println s!"{label} accepted"
  let d ← base
  families d
  evidence d
  randomized d
