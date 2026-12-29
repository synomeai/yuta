import Yuta.Surface.Choose
import Yuta.Surface.Parse

/-! 宣言を分けたときの初回の検査を測る試作。通常のコマンドからは呼ばない。 -/
open Surface
namespace UnitProbe

abbrev Rows := List (String × FnEntry)

structure Input where
  keys : List String
  source : List Module
  types : List (String × DataDecl × List String)
  rows : Rows

def skeleton (ms : List Module) :=
  ms.map fun m => {m with items := m.items.filter (fun (i : Item) => !(i matches Item.fn ..))}

def project (base : List Module) (w : World) (index : Std.HashMap String FnEntry)
    (key : String) (entry : FnEntry) (keys : List String) (showBodies : Bool) : Input := Id.run do
  let mut rows := [(key,entry)]
  let mut seen : Std.HashSet String := {key}
  let mut todo := [entry]
  for _ in [:w.fns.length] do
    let e::rest := todo | break
    todo := rest
    for x in Names.sourceRefs e do
      for m in e.scope do
        let k := m ++ "." ++ bare m x
        if seen.contains k then continue
        let some f := index[k]? | continue
        seen := seen.insert k
        let d := if showBodies || keys.contains k then f.decl else {f.decl with body := none}
        let next : FnEntry := {decl := d, scope := f.scope}
        rows := (k,next)::rows
        todo := next::todo
  let source := base.map fun m =>
    {m with items := m.items ++ rows.filterMap fun (k,e) =>
      if k == m.name ++ "." ++ e.decl.name then some (.fn e.decl) else none}
  return ⟨keys,source,w.types,rows⟩

def checkUnit (i : Input) : Err World := do
  let w : World := {types := i.types, fns := i.rows, assume := true}
  let (u,trials) ← (checkAll {w with base := some w} i.keys.contains).last
  unless trials.isEmpty && u.holes.all (Requirements.delegated fun _ => true) do
    throw s!"{i.keys}: 未解決の穴または総称宣言"
  Reread.compareWith u.hints (← u.written i.source) u none {whole := false}
  return u

abbrev Parts := List (List String × World)

/-- 参照先を辿り、そこから元の名前に戻れるものを同じ単位にする。 -/
def groups (w : World) (index : Std.HashMap String FnEntry) : String → List String :=
  let counts := Names.counts (w.fns.map Prod.fst)
  let n := w.fns.length
  fun k =>
    let next := Names.references w.fillers (k.splitOn ".").head!
      (fun x => index[x]?) index.contains Names.sourceRefs
    let roots := next k
    if roots.all (· == k) then [k] else
      let rs := Names.explore next n {dList := roots} counts
      k :: Names.selectMates k rs (Names.returning rs k)

def units (ms : List Module) : Err (World × List (String × World) × Parts × Nat) := do
  let w ← load ms [] true
  let index := Names.index w.fns
  let base := skeleton ms
  let keep := fun (e : FnEntry) => e.decl.body.isNone || !e.decl.tparams.isEmpty
  let (core,trials) ← (checkAll w (fun k => (index[k]?).all keep)).last
  let group := groups w index
  let mut covered : Std.HashSet String := {}
  let mut result := []
  let mut retries := 0
  for (k,e) in inOrder [] w.fns do
    if keep e || covered.contains k then continue
    let keys := group k
    for member in keys do covered := covered.insert member
    let out ← match checkUnit (project base w index k e keys false) with
      | .ok u => pure (u,false)
      | .error _ => do
        let u ← (checkUnit (project base w index k e keys true)).mapError (fun err => s!"{k}: {err}")
        pure (u,true)
    if out.2 then retries := retries + 1
    result := (keys,out.1)::result
  return ({core with bySource := ⟨_,rfl⟩, fns := core.fns.filter (keep ·.2)},trials,result.reverse,retries)

/-- 新しい宣言だけを先頭に積み、最後に一度だけ並べ直す。 -/
def joinUnits (core : World) (rows : Parts) : Err World := do
  let mut w := core
  for (keys,u) in rows do
    let l ← (linkAll u (w.learn u)).mapError (fun err => s!"{keys}: {err}")
    let mut fns := l.out.fns
    for key in keys do
      let some e := u.fns.lookup key | throw key
      fns := (key,l.names.entry l.out e)::fns
    w := {l.out with bySource := ⟨_,rfl⟩, fns, shapes := .pure (u.shapes.get.map (l.names.shape l.out) ++ l.out.shapes.get)}
  return {w with bySource := ⟨_,rfl⟩, fns := w.fns.reverse}

def finishParts (all common : List Module) (trials : List (String × World)) (w : World) : Err Built := do
  let rest : Basis := some (common,w,trials)
  let fill ← (checkJobs rest false (fillingJobs all)).last
  match ← (assemble all (partsOf all rest fill)).last with
  | .ok b => return b
  | .error _ => throw "refused"

def make (ms : List Module) : Err Built := do
  let all := oneName ms
  let common := all.filter (·.of.isNone)
  let (core,trials,rows,_) ← units common
  let w ← joinUnits core rows
  finishParts all common trials w

/-- 時刻を取るために分けた計算が、試作のビルダーを実行した結果に等しいことを渡す。 -/
def timed (ms : List Module) : ExceptT String IO {b // make ms = .ok b} := do
  let start ← IO.monoNanosNow
  let all := oneName ms
  let common := all.filter (·.of.isNone)
  match h : units common with
  | .error err => throw err
  | .ok (core,trials,rows,retries) =>
    let t ← IO.monoNanosNow
    IO.println s!"units {rows.length} retry {retries} check {t-start}"
    match g : joinUnits core rows with
    | .error err => throw err
    | .ok w =>
      let u ← IO.monoNanosNow
      IO.println s!"link {u-t}"
      match f : finishParts all common trials w with
      | .error err => throw err
      | .ok b =>
        let v ← IO.monoNanosNow
        IO.println s!"assemble {v-u}"
        return ⟨b,by
          unfold make
          dsimp only
          dsimp only [common,all] at h f
          rw [h]
          dsimp only [bind,Except.bind]
          rw [g]
          exact f⟩

def run (args : List String) : ExceptT String IO Unit := do
  let some mode := args.head? | throw "full | units"
  let files ← args.tail.mapM fun (f : String) => do pure (f,← IO.FS.readFile f)
  let src ← MonadExcept.ofExcept (files.flatMapM fun (f,s) => parse f s)
  let choice ← MonadExcept.ofExcept (Choose.choose src)
  let (ms,others) := choice.forCheck
  unless others.isEmpty && !choice.pending do throw "別候補あり"
  if mode == "full" then
    let _ ← MonadExcept.ofExcept (certify build ms)
  else
    let ⟨b,h⟩ ← timed ms
    let t ← IO.monoNanosNow
    let _ ← MonadExcept.ofExcept (finishBuild make ms b h)
    IO.println s!"read {(← IO.monoNanosNow)-t}"
  IO.println "checked"

end UnitProbe
def main (args : List String) : IO UInt32 := do
  match ← (UnitProbe.run args).run with
  | .ok _ => return 0
  | .error e => IO.eprintln e; return 1
