import Yuta.Surface.Incremental.Cache

namespace Surface.Incremental

/-- 短縮形や `rewrite` を記録できる位置を、書かれた順に並べる。
位置だけが違う宣言では、同じ番号の場所が対応する。 -/
partial def places : Syn → List Pos
  | .known _ | .hole .. => []
  | .name p _ ts => p :: ts.flatMap places
  | .call p f xs => p :: places f ++ xs.flatMap places
  | .same _ a b => places a ++ places b
  | .rewrite p _ a b => p :: places a ++ places b
  | .arrow _ _ ps t | .lam _ ps t => ps.flatMap param ++ places t
  | .tuple _ a b => param a ++ places b
  | .cases _ x _ arms => places x ++ arms.flatMap fun (q,b) => pat q ++ places b
  | .bind _ _ q t x b => pat q ++ (t.map places).getD [] ++ places x ++ places b
where
  param (a : Param) : List Pos := (a.ty.map places).getD []
  pat : Pat → List Pos
    | .ctor p _ xs => p :: xs.flatMap pat
    | .tuple _ a b => pat a ++ pat b
    | .wild _ | .var .. => []

def declPlaces (d : FnDecl) : List Pos :=
  d.params.flatMap places.param ++ (d.out.map places).getD [] ++ (d.body.map places).getD []

/-- 数を表す構成子は、どれも数が書かれた位置を持つ。 -/
partial def placedAt (p : Pos) : Syn → Syn
  | .name _ c ts => .name p c (ts.map (placedAt p))
  | .call _ f xs => .call p (placedAt p f) (xs.map (placedAt p))
  | t => t

def moved (p : Pos) : Short → Short
  | .number t => .number (placedAt p t)
  | s => s

/-- 展開前の項と、短縮形の読み方だけを取り出す。古い環境やその検査結果は渡さない。
読み方は `declPlaces` の番号で持ち、今の位置に付け直す。誤った読み方は再読が拒む。 -/
structure Hint where
  decl : FnDecl
  info : FnInfo
  body : UK2.Expr
  shorts : List (Nat × Short)
  saved : Option OneContext.ClosedItem

abbrev Hints := Std.HashMap String Hint

def hints (w : World) : Hints := Id.run do
  let globals : Std.HashMap String UK2.Source := Std.HashMap.ofList (w.env.globals.map fun g => (g.name,g.source))
  let mut after := w.env.kernel
  let mut certs : Std.HashMap String OneContext.ClosedItem := {}
  for (i,_,before) in w.env.log do
    if let .const name .. := i then
      if let some c := after.module.closedItem? then certs := certs.insert name c
    after := before
  let mut out : Hints := {}
  for (k,e) in w.fns do
    let .done f := e.state | continue
    let some (UK2.Source.definition t) := globals[k]? | continue
    let ps := declPlaces e.decl
    -- `rewrite` の警告は、利用先の本体が変わると変わり得る。毎回展開する。
    if ps.any w.rewrites.contains then continue
    let shorts := ps.zipIdx.filterMap fun (p,i) => w.shorts[p]?.map (i,·)
    out := out.insert k ⟨e.decl,f,t,shorts,certs[k]?⟩
  return out

/-- 名前の増減、型の宣言、可視性の変更には慎重にする。末尾への追加は許す。 -/
def supports (before after : List Module) : Bool :=
  before.length == after.length && (before.zip after).all fun (a,b) =>
    a.role == b.role && (a.role == .library || a.role == .spec) && a.name == b.name &&
    a.of.isNone && b.of.isNone && a.via.isNone && b.via.isNone &&
    a.items.length ≤ b.items.length && (a.items.zip b.items).all (fun (x,y) =>
      match x,y with
      | .fn f,.fn g => f.name == g.name
      | _,_ => x.same y) && (b.items.drop a.items.length).all (· matches .fn ..)

abbrev Functions := List (String × FnEntry)

/-- 試行に使うのは読み込み直後の宣言だけ。環境、核、検査の履歴は持たない。 -/
structure Declarations where
  types : List (String × DataDecl × List String)
  fns : Functions

/-- 別の型の構成子に見えるなら候補を作らない。同名の場合も判定は通常経路に任せる。 -/
def unlikely (base : Declarations) (d : FnDecl) : Bool := Id.run do
  let some (.name _ ty []) := d.out | return false
  let some (.name _ x []) := d.body | return false
  if d.params.any (fun | .mk _ _ name _ => name == x) then return false
  return base.types.any fun (_,t,_) =>
    t.name != lastName ty && t.ctors.any (·.any (·.name == lastName x))

/-- 末尾への追加と二件目以降の変更も調べる。展開を試すのは先頭の一件まで。
ここで得た結果や診断は採用しない。 -/
def plausible (base : Declarations) (before after : List Module) : Bool := Id.run do
  let mut first := none
  for (a,b) in before.zip after do
    let mut prev := a.items
    for y in b.items do
      let old := prev.head?
      prev := prev.tail
      let .fn d := y | continue
      if old.any (·.same y) || d.body.isNone || !d.tparams.isEmpty || d.law then continue
      if unlikely base d then return false
      if first.isNone && old.isSome then first := some (b.name ++ "." ++ d.name,d)
  let some (key,d) := first | return true
  let some e := base.fns.lookup key | return true
  let trial : World := {
    types := base.types, assume := true,
    fns := (key,{decl := d,scope := e.scope}) :: base.fns.filter (·.1 != key)}
  return ((demand d.pos key []).run trial).isOk

def changedNames (old : Hints) (xs : Functions) : Std.HashSet String :=
  xs.foldl (fun acc (k,e) =>
    if old[k]?.any (fun r => (Item.fn {r.decl with body := none}).same
        (.fn {e.decl with body := none})) then acc
    else (acc.insert k).insert e.decl.name) {}

def eligible (old : Hints) (dirty : Std.HashSet String) (k : String) (e : FnEntry) : Option Hint := do
  let h ← old[k]?
  guard (!e.decl.law && e.decl.tparams.isEmpty && e.decl.out.isSome &&
    (Item.fn e.decl).same (.fn h.decl) && !(e.source.2.get.val.any dirty.contains))
  return h

/-- 旧表を一度引き、採用候補だけを書き出す。参照名の照合は別に数える。 -/
structure Plan where
  rows : List (String × Hint) := []
  probes : Nat := 0
  fresh : Nat := 0

def selectRows (old : Hints) (dirty : Std.HashSet String) : Functions → Plan
  | [] => {}
  | (k,e)::xs =>
    let p := selectRows old dirty xs
    match eligible old dirty k e with
    | some h => {p with rows := (k,h)::p.rows, probes := p.probes+1}
    | none => {p with fresh := p.fresh+1, probes := p.probes+1}

theorem select_bound (old : Hints) (dirty : Std.HashSet String) (xs : Functions) :
    let p := selectRows old dirty xs
    p.probes = xs.length ∧ p.rows.length + p.fresh = xs.length ∧
    p.fresh = (xs.filter fun (k,e) => (eligible old dirty k e).isNone).length ∧
    p.probes + p.rows.length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [selectRows]
  | cons x xs ih =>
    rcases x with ⟨k,e⟩
    cases h : eligible old dirty k e <;>
      simp [selectRows,h] at * <;> omega

/-- 候補の各行に核の判断を付けられるのは一つまで。残りは通常の追加を行う。 -/
def Plan.transferred (p : Plan) := (p.rows.filter (·.2.saved.isSome)).length

theorem kernel_bound (old : Hints) (dirty : Std.HashSet String) (xs : Functions) :
    let p := selectRows old dirty xs
    p.transferred ≤ p.rows.length ∧
    xs.length - p.transferred = p.fresh + (p.rows.length - p.transferred) ∧
    p.probes + p.rows.length + p.transferred ≤ 3 * xs.length := by
  let p := selectRows old dirty xs
  have le : p.transferred ≤ p.rows.length := List.length_filter_le _ _
  have ⟨a,b,_,c⟩ := select_bound old dirty xs
  dsimp only [p] at *
  omega

#print axioms kernel_bound

/-- 短絡評価で最初の変更名まで調べる。 -/
def refProbes (dirty : Std.HashSet String) : List String → Nat
  | [] => 0
  | x::xs => if dirty.contains x then 1 else refProbes dirty xs + 1

theorem ref_bound (dirty : Std.HashSet String) (xs : List String) :
    refProbes dirty xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [refProbes,List.length_cons]; split <;> omega

theorem skip_dirty {old dirty k e h} (ok : eligible old dirty k e = some h) :
    ∀ x ∈ e.source.2.get.val, dirty.contains x = false := by
  unfold eligible at ok
  cases a : old[k]? with
  | none => simp [a] at ok
  | some r =>
    intro x hx
    cases hit : dirty.contains x with
    | false => rfl
    | true =>
      have any : e.source.2.get.val.any dirty.contains = true := List.any_eq_true.mpr ⟨x,hx,by simpa using hit⟩
      simp [a,any,guard] at ok
      cases ok

#print axioms select_bound
#print axioms ref_bound
#print axioms skip_dirty

/-- 依存名は候補を減らす手掛かり。採用する項も今の環境で検査し直す。 -/
def visit (selected : Hints) (k : String) (e : FnEntry) : M Bool := do
  if let some h := selected[k]? then
    if let some ⟨_,_,_,.pending,_⟩ := (← get).fns.lookup k then
      unless h.shorts.isEmpty do
        let ps := (declPlaces e.decl).toArray
        modify fun w => {w with shorts := h.shorts.foldl (fun m (i,x) =>
          match ps[i]? with | some p => m.insert p (moved p x) | none => m) w.shorts}
      discard <| Surface.finish k e.decl h.info.names h.info.ty h.body false h.saved
      return true
  discard <| demand e.decl.pos k []
  return false

def replayParts (old : Hints) (ms : List Module) : Err (List Module × List Part × Plan) := do
  let all := oneName ms
  let ms := all.filter (·.of.isNone)
  unless ms.any (·.role == .library) && ms.all (fun m => m.role == .library || m.role == .spec) do throw "対象外"
  let w ← load ms [] true false
  let p := selectRows old (changedNames old w.fns) w.fns
  let (w,trials,n) ← (checkUsing w (fun _ => true) (visit (Std.HashMap.ofList p.rows))).last
  unless n == p.rows.length do throw "別の宣言の検査中に展開済み"
  let rest : Basis := some (ms,w,trials)
  let jobs ← (checkJobs rest false (fillingJobs all)).last
  return (all,partsOf all rest jobs,p)

def replay (old : Hints) : Builder := fun ms => do
  let (all,ps,_) ← replayParts old ms
  combine all (.ok ps)

theorem replay_made {old ms all ps n b} (h : replayParts old ms = .ok (all,ps,n))
    (e : combine all (.ok ps) = .ok b) : replay old ms = .ok b := by
  unfold replay
  rw [h]
  exact e

#print axioms replay_made
end Surface.Incremental
