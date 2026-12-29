import Yuta.Surface.Approval
/-! 核の `Kernel.link` で、`Histories` を2つの機械に2回つなぐ。処理系は変えない。 -/
open Surface UK2 UK3
def spec := "Spec Machine { data Op; data State; data Model; fn begin: State; fn step(s: State, o: Op): State; fn view(s: State): Model; fn start: Model;
  fn next(m: Model, o: Op): Model; law begins: view(begin) == start; law steps(s: State, o: Op): view(step(s, o)) == next(view(s), o); }"
def library := "Spec Histories { use Machine; data History { Start; Then(History, Op); }
  fn run(h: History): State { match h { Start => begin; Then(r, o) => step(run(r), o); } }
  fn model(h: History): Model { match h { Start => start; Then(r, o) => next(model(r), o); } }
  law follows(h: History): view(run(h)) == model(h); }
Proof ByHistories : Histories { use Machine; law follows(h: History): view(run(h)) == model(h) { match h { Start => begins; Then(r, o) => rewrite steps(run(r), o); rewrite follows(r); refl; } } }"
def impl (name zero one flip : String) := s!"Impl {name} : Machine \{ data Op \{ Tick{name}; } data State \{ {zero}; {one}; } data Model \{ M{zero}; M{one}; }
  fn begin \{ {zero} } fn step(s, o) \{ match s \{ {zero} => {one}; {one} => {flip}; } } fn view(s) \{ match s \{ {zero} => M{zero}; {one} => M{one}; } }
  fn start \{ M{zero} } fn next(m, o) \{ match m \{ M{zero} => M{one}; M{one} => M{flip}; } } }
Proof P{name} : Machine({name}) \{ law begins \{ refl } law steps(s, o) \{ match s \{ {zero} => refl; {one} => refl; } } }"
def once (d p : Kernel) (from_ : List String) (tag : String) : Option Kernel :=
  let names := p.level.toList.mergeSort fun a b => a.2 ≥ b.2
  let of := fun k => from_.findSome? fun m => let n := m ++ "." ++ short k; if d.level.contains n then some n else none
  let fills := names.map fun (k,_) => if p.bodies.contains k then none else of k
  let rename := fun k => if p.bodies.contains k then tag ++ k else (of k).getD k
  d.link p fills rename (SigMap.act {glob := fun k => .global (rename k)})
def main : IO Unit := do
  let w := fun s => IO.ofExcept (do return (← build (← parse "two" s)).world.env.kernel : Except String Kernel)
  let p ← w (spec ++ library)
  let a ← w (spec ++ impl "Count" "Zero" "One" "One")
  let b ← w (spec ++ impl "Flip" "Off" "On" "Off")
  IO.println s!"part: {p.level.toList.map Prod.fst}\nholes: {p.open_.toList.map Prod.fst}\nCount: {a.level.toList.map Prod.fst}"
  let some d := a.link b (b.module.items.map fun _ => none) id id | throw (.userError "beside")
  let d := b.needs.toList.foldl (fun d (k,_) => d.learn b k k id) d
  IO.println s!"families: {d.needs.toList.map Prod.fst}"
  -- 型の穴に入る型にも、核での名前を付ける(今の linkType と同じ)。
  let types : Option Kernel := do
    let mut out := d
    for m in ["Count","Flip"] do
      for x in ["Op","State","Model"] do
        out := (← out.push (.const (m ++ "." ++ x) ⟨.copied,.univ 0⟩ (some (.fam (m ++ "." ++ x) []))))
    return out
  let some d := types | throw (.userError "types")
  let some one := once d p ["Count","PCount"] "Count/" | throw (.userError "first")
  let some two := once one p ["Flip","PFlip"] "Flip/" | throw (.userError "second")
  IO.println s!"after: {two.level.toList.map Prod.fst}\nitems {d.module.items.length} -> {one.module.items.length} -> {two.module.items.length}, whole: {two.module.items.all (·.body.isSome)}"
  for k in ["Count/Histories.run","Flip/Histories.run","Count/Histories.follows","Flip/Histories.follows"] do
    let some l := two.level.get? k | throw (.userError k)
    let n := two.module.items.length-1-l
    let some i := two.module.items[n]? | throw (.userError k)
    let ty ← IO.ofExcept (compute ((OneContext.scope (two.module.items.drop (n+1))).at_ i.ty))
    let rec fams : Expr → List String := fun | .fam g xs | .intro g _ xs => g :: (xs.map fams).flatten | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => fams a ++ fams t | .elim g _ m bs x => g :: fams m ++ (bs.map fams).flatten ++ fams x | _ => []
    IO.println s!"{k} : {(fams ty).eraseDups}"
  -- 値も見る。Then(Then(Start, op), op) を両方で計算する。
  for (m,op) in [("Count","Count.Op"),("Flip","Flip.Op")] do
    let some l := two.level.get? (m ++ "/Histories.run") | throw (.userError m)
    let run := two.module.scope.at_ (.var (two.module.items.length-1-l))
    let some fam := (p.needs.get? "Histories.History").map (·.name) | throw (.userError "family")
    let some o := two.needs.get? op | throw (.userError op)
    let ty := Expr.fam o.name []
    let h := (List.range 2).foldl (fun h _ => Expr.intro fam 1 [ty,h,.intro o.name 0 []]) (.intro fam 0 [ty])
    IO.println s!"{m}: {reprStr (compute (.app run h)).toOption}"
