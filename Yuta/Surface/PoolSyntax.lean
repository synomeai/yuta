import Yuta.Surface.Pool
import Yuta.Surface.DeepCheck

/- Data and static judgments shared by the selector and its soundness proof.
   No execution relation or memory safety proof is imported here. -/
namespace Surface.Wasm.Memory
open Pool
abbrev limit : Nat := 4294967296
abbrev page : Nat := 65536
abbrev modulus : Nat := 18446744073709551616
abbrev Word := Fin modulus
def word (v : Nat) : Word := ⟨v % modulus, Nat.mod_lt _ (by decide)⟩

-- Byte addresses of aligned i64 slots. The last four fields are ghost state.
structure Heap where
  start : Nat
  base : Nat
  top : Nat
  entry : Nat
  pages : Nat
  sizes : List Nat
  mem : Nat → Word
  head : Nat → Nat
  width : Nat → Nat
  free : Nat → List Nat
  outside : Nat → Bool
  epoch : Nat → Nat

inductive Fault where
  | empty | bounds | doubleFree | freedRead | freedWrite | borrowed | overflow
  | badSize | badHead | stale
  deriving BEq, Repr

-- Wasm.lean:721-736. The two grow attempts may fail independently.
structure Grow where
  extra : Bool := true
  exact : Bool := true

namespace Path
-- Pool.arm: only the matching switch may activate a pending ticket.
def slots (info : IR.Info) (tag j : Nat) :=
  info.fields.filterMap fun (v,t,a,i) =>
    if t == tag && a == j then some (v,i+1) else none

inductive Stop where
  | trap (heap : Heap)
  | violation (fault : Fault)
  | fuel
  | unsupported

abbrev RunM := Except Stop

abbrev Value := Nat × Nat

structure Request where
  id : Nat
  args : List Value
  indirect : Bool

abbrev Invoke := Heap → Request → RunM (Heap × List Value)

structure Context where
  info : IR.Info
  plan : PoolPlan
  invoke : Invoke
  grow : Grow := {}

inductive Task where
  | ins (i : Ins)
  | join (ds : List Nat) (xs : List Operand)
  | last (e : Last)

def tasks (b : List Ins × Last) := b.1.map Task.ins ++ [.last b.2]

-- Budget.size counts instructions, joins and terminators, including
-- nested arms. Leave one extra step for the empty fragment.
def budget (f : Body) := Pool.Budget.size f + 1

-- The local predicate for a switch includes the check on its join.
-- No arm contains its caller's continuation.
mutual
def blockOK (p : Ins → Bool) : List Ins → Bool
  | [] => true
  | .switch w cs ds :: l => (p (.switch w cs ds) && armsOK p cs) && blockOK p l
  | i :: l => p i && blockOK p l
def armsOK (p : Ins → Bool) : List (List Ins × List Operand) → Bool
  | [] => true
  | (code,_) :: cs => blockOK p code && armsOK p cs
end

def populatedIns : Ins → Bool
  | .switch _ cs _ => !cs.isEmpty
  | _ => true

def nonemptyBranches : Nat → List Task → Bool
  | 0,_ => false
  | n+1,.ins (.switch _ cs _)::rest =>
    (!cs.isEmpty && armsOK populatedIns cs) && nonemptyBranches n rest
  | n+1,.ins _::rest | n+1,.join ..::rest => nonemptyBranches n rest
  | n+1,[.last (.switch _ cs)] =>
    !cs.isEmpty && cs.all fun block => nonemptyBranches n (tasks block)
  | _,_ => true

def CheckedTable (fs : Array Body) (infos : Array IR.Info) :=
  ∀ (j : Nat) (f : Body) (info : IR.Info), fs[j]? = some f → infos[j]? = some info → info.unpack = true →
    checkUnpack f info.sig = true

namespace LinearIR
structure Layout where
  defs : Shapes
  shared : String → Nat → Nat → Option String

inductive Kind where
  | num
  | tree (key : String)
  deriving DecidableEq

def FreshName (rs : List (Nat × Root)) (d : Nat) := ∀ r k, (r,k) ∈ rs → r ≠ d

structure Targets where
  direct : List (Nat × List Kind × List Kind) := []
  unpack : List (Word × Nat) := []

def addField (rs : List (Nat × Root)) (d : Nat) : Option String → List (Nat × Root)
  | none => rs
  | some key => (d,.cell key)::rs

namespace Rows
inductive Phase where
  | memo (r i src : Nat)
  | target (r : Nat) (allowed : List (Word × Nat)) (n : Nat)
  | pending (r v : Nat) (rows : List Row)
  | active (r v j : Nat) (row : Row)

namespace Multi
def Avoid (ms : List Phase) (d : Nat) :=
  ∀ m ∈ ms, match m with
    | .pending r v _ | .active r v .. => r ≠ d ∧ v ≠ d
    | .memo r _ src => r ≠ d ∧ src ≠ d
    | .target r .. => r ≠ d

abbrev Env := List (Nat × String)

def Clear (Γ : Env) (d : Nat) := ∀ r key, (r,key) ∈ Γ → r ≠ d

def Visible (info : IR.Info) (a : Facts) (ms : List Phase) :=
  ∀ d r off k, a.fields.lookup d = some (r,off,k) →
    ∃ v j row i, Phase.active r v j row ∈ ms ∧ off = 8*(i+1) ∧
      (d,i+1) ∈ slots info v j ∧ i < row.length

def erased : Option String → Kind
  | none => .num
  | some key => .tree key

def attach : List Nat → Row → List (Nat × Root) → Option (List (Nat × Root))
  | [], [], rs => some rs
  | d::ds, k::ks, rs =>
    if d ∈ rs.map Prod.fst then none else attach ds ks (addField rs d k)
  | _, _, _ => none

def Plain (ms : List Phase) : Operand → Prop
  | .const _ => True
  | .var v => Avoid ms v

-- Simultaneous renaming transfers the evidence for a closure header.
def renameTargets : List Phase → List Nat → List Operand → List Phase
  | .target r table n :: ms, [d], [.var q] =>
    .target (if r = q then d else r) table n :: ms
  | ms, _, _ => ms

inductive Notes (Γ : Env) (r : Nat) (args : List Operand) : List Phase → Prop where
  | nil : Notes Γ r args []
  | cons {src key i rest} (mem : (src,key) ∈ Γ) (get : args[i]? = some (.var src))
      (tail : Notes Γ r args rest) : Notes Γ r args (.memo r i src::rest)

inductive Learn (Γ : Env) (ms : List Phase) (r i d : Nat) : Option String → Env → Prop where
  | skip {k} : Learn Γ ms r i d k Γ
  | shared {src key} (mem : (src,key) ∈ Γ) (hit : Phase.memo r i src ∈ ms) :
      Learn Γ ms r i d none ((d,key)::Γ)

inductive Program (abi : Targets) (ts : Types) : Env → Facts → List Phase → List Task → Prop where
  | make {Γ a b m j d args key tail notes}
      (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup)
      (clear : Clear Γ d) (tag : j < modulus) (size : args.length+1 < limit)
      (ok : scan ts a (.set d (.make (.const j :: args) key)) = .ok b)
      (track : Notes Γ d args notes)
      (next : Program abi ts Γ b notes tail) :
      Program abi ts Γ a m (.ins (.set d (.make (.const j :: args) key))::tail)
  | tag {Γ a b r v key rows tail ms} (visible : Visible ts.info a ms)
      (nd : (a.roots.map Prod.fst).Nodup) (root : a.roots.lookup r = some (.cell key))
      (shape : ts.defs.lookup key = some rows)
      (clear : Clear Γ v) (avoid : Avoid ms v) (fresh : FreshName a.roots v) (ne : r ≠ v)
      (ok : scan ts a (.set v (.tag (.var r))) = .ok b)
      (next : Program abi ts Γ b (.pending r v rows :: ms) tail) :
      Program abi ts Γ a ms (.ins (.set v (.tag (.var r)))::tail)
  | choose {Γ a ms r v rows cs ds tail} (visible : Visible ts.info a (.pending r v rows :: ms))
      (avoid : Avoid ms v) (size : cs.length = rows.length)
      (arms : ∀ j row code ys b, rows[j]? = some row → cs[j]? = some (code,ys) →
        Pool.arm ts a (.var v) cs.length j = .ok b →
        Program abi ts Γ b (.active r v j row :: ms) (code.map Task.ins ++ .join ds ys :: tail)) :
      Program abi ts Γ a (.pending r v rows :: ms) (.ins (.switch (.var v) cs ds)::tail)
  | branch {Γ a ms r v rows cs} (visible : Visible ts.info a (.pending r v rows :: ms))
      (avoid : Avoid ms v) (size : cs.length = rows.length)
      (arms : ∀ j row block b, rows[j]? = some row → cs[j]? = some block →
        Pool.arm ts a (.var v) cs.length j = .ok b →
        Program abi ts Γ b (.active r v j row :: ms) (tasks block)) :
      Program abi ts Γ a (.pending r v rows :: ms) [.last (.switch (.var v) cs)]
  | load {Γ a ms b r v j row i k d tail Δ} (visible : Visible ts.info a (.active r v j row :: ms))
      (avoid : Avoid ms d) (clear : Clear Γ d)
      (field : a.fields.lookup d = some (r,8*(i+1),k)) (kind : row[i]? = some k)
      (decl : (d,i+1) ∈ slots ts.info v j) (fresh : FreshName a.roots d) (ne : r ≠ d)
      (ok : scan ts a (.set d (.load (.var r) (8*(i+1)))) = .ok b)
      (learn : Learn Γ ms r i d k Δ)
      (next : Program abi ts Δ b (.active r v j (row.set i none) :: ms) tail) :
      Program abi ts Γ a (.active r v j row :: ms) (.ins (.set d (.load (.var r) (8*(i+1))))::tail)
  | join {Γ a b ds args tail m} (visible : Visible ts.info a m)
      (avoid : ∀ d ∈ ds, Avoid m d) (clear : ∀ d ∈ ds, Clear Γ d) (fresh : ∀ d ∈ ds, d ∉ a.roots.map Prod.fst) (apart : ∀ d ∈ ds, Operand.var d ∉ args)
      (nd : (a.roots.map Prod.fst).Nodup) (ok : rename ts a ds args = .ok b)
      (next : Program abi ts Γ b (renameTargets m ds args) tail) : Program abi ts Γ a m (.join ds args::tail)
  | split {Γ a ms w cs ds tail} (visible : Visible ts.info a ms) (plain : Plain ms w)
      (arms : ∀ j code ys b, cs[j]? = some (code,ys) → Pool.arm ts a w cs.length j = .ok b →
        Program abi ts Γ b ms (code.map Task.ins ++ .join ds ys :: tail)) :
      Program abi ts Γ a ms (.ins (.switch w cs ds)::tail)
  | cases {Γ a ms w cs} (visible : Visible ts.info a ms) (plain : Plain ms w)
      (arms : ∀ j block b, cs[j]? = some block → Pool.arm ts a w cs.length j = .ok b →
        Program abi ts Γ b ms (tasks block)) :
      Program abi ts Γ a ms [.last (.switch w cs)]
  | done {Γ a m ys} (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup) :
      Program abi ts Γ a m [.last (.give ys)]
  | again {Γ a m ys} (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup) :
      Program abi ts Γ a m [.last (.again ys)]
  | tail {Γ a m id ys} (visible : Visible ts.info a m) (nd : (a.roots.map Prod.fst).Nodup) :
      Program abi ts Γ a m [.last (.call id ys)]

  | reorder {Γ a m ms l} (visible : Visible ts.info a m) (p : m.Perm ms)
      (next : Program abi ts Γ a ms l) : Program abi ts Γ a m l
  | scalar {Γ a m r v k tail} (visible : Visible ts.info a m)
      (shared : (r,k) ∈ Γ) (clear : Clear Γ v) (avoid : Avoid m v)
      (fresh : FreshName a.roots v) (scalar : a.scalar (.var r) = true)
      (next : Program abi ts Γ {a with log := .lookAt v :: a.log} m tail) :
      Program abi ts Γ a m (.ins (.set v (.tag (.var r)))::tail)
  | bin {Γ a m d op x y tail} (visible : Visible ts.info a m)
      (clear : Clear Γ d) (avoid : Avoid m d) (fresh : FreshName a.roots d)
      (ok : scan ts a (.set d (.bin op x y)) = .ok a)
      (next : Program abi ts Γ a m tail) :
      Program abi ts Γ a m (.ins (.set d (.bin op x y))::tail)
  | copy {Γ a b m d r k tail} (visible : Visible ts.info a m)
      (shared : (r,k) ∈ Γ) (clear : Clear Γ d) (avoid : Avoid m d)
      (fresh : FreshName a.roots d) (ok : rename ts a [d] [.var r] = .ok b)
      (roots : b.roots = a.roots)
      (next : Program abi ts ((d,k)::Γ) b m tail) :
      Program abi ts Γ a m (.join [d] [.var r]::tail)

  | closure {Γ a b ms j d args tail}
      (visible : Visible ts.info a ms) (nd : (a.roots.map Prod.fst).Nodup)
      (clear : Clear Γ d) (tag : j < modulus) (size : args.length+1 < limit)
      (ok : scan ts a (.set d (.make (.const j :: args) none)) = .ok b)
      (decl : (word j,args.length) ∈ abi.unpack)
      (next : Program abi ts Γ b [.target d abi.unpack args.length] tail) :
      Program abi ts Γ a ms (.ins (.set d (.make (.const j :: args) none))::tail)
  | ptr {Γ a b r ms ds d op} {row : Row} {tail}
      (visible : Visible ts.info a (.target r abi.unpack row.length::ms))
      (nd : (a.roots.map Prod.fst).Nodup) (root : a.roots.lookup r = some (.closure row))
      (clear : ∀ q ∈ d::ds, Clear Γ q)
      (dest : attach (d::ds) row (a.roots.filter (·.1 != r)) = some b.roots)
      (ok : scan ts a (.callPtr (d::ds) (.var r) [op]) = .ok b)
      (next : Program abi ts Γ b [] tail) :
      Program abi ts Γ a (.target r abi.unpack row.length::ms) (.ins (.callPtr (d::ds) (.var r) [op])::tail)
  | direct {Γ a b t ms ds id args} {input output : Row} {tail}
      (visible : Visible ts.info a ms)
      (nd : (a.roots.map Prod.fst).Nodup)
      (sig : ts.fns[id]?.join = some ⟨input,output⟩)
      (target : (id,input.map erased,output.map erased) ∈ abi.direct)
      (moved : move ts.defs a input args = .ok t)
      (clear : ∀ q ∈ ds, Clear Γ q)
      (dest : attach ds output t.roots = some b.roots)
      (ok : scan ts a (.call ds id args) = .ok b)
      (next : Program abi ts Γ b [] tail) :
      Program abi ts Γ a ms (.ins (.call ds id args)::tail)

-- Ordinary entries are absent from the signature array. Every declared
-- index has one body and uses the same numbering for its tail edges.
structure Workers where
  defs : Shapes
  fns : Array (Option Signature)
  captures : Array (Option Row)
  body : Nat → Body
  ctx : Nat → Context
  abi : Targets
  sharedField : String → Nat → Nat → Option String := fun _ _ _ => none

namespace Workers
variable (w : Workers)
def dataLayout : Layout := ⟨w.defs,w.sharedField⟩

def types (i : Nat) : Types := ⟨w.defs,w.fns,w.captures,(w.ctx i).info⟩
def params (i : Nat) := List.range (w.body i).params

-- Used by isolated projections, whose code has no call instructions.
def unused : Invoke := fun _ _ => .error .unsupported

end Workers
namespace Workers
-- Only shared inputs used for reads are threaded. Positions can change.
def passes (w : Workers) (env : Nat → Env) (i j : Nat) (args : List Operand) :=
  (env j).all fun (d,key) => d < (w.body j).params && match args[d]? with
    | some (.var r) => (env i).contains (r,key)
    | _ => false

def apart (env : Nat → Env) (i : Nat) (ds : List Nat) :=
  (env i).all fun x => !ds.contains x.1

def flowIns (w : Workers) (env : Nat → Env) (i : Nat) : Ins → Bool
  | .set d _ => apart env i [d]
  | .call ds j xs => passes w env i j xs && apart env i ds
  | .callPtr ds .. | .switch _ _ ds => apart env i ds

def checkFlow (w : Workers) (env : Nat → Env) (i : Nat) : Nat → List Task → Bool
  | 0,_ => false
  | n+1,.ins (.set d _)::l => apart env i [d] && checkFlow w env i n l
  | n+1,.join ds _::l | n+1,.ins (.callPtr ds ..)::l =>
    apart env i ds && checkFlow w env i n l
  | n+1,.ins (.call ds j xs)::l =>
    passes w env i j xs && apart env i ds && checkFlow w env i n l
  | n+1,.ins (.switch _ cs ds)::l =>
    (apart env i ds && armsOK (flowIns w env i) cs) && checkFlow w env i n l
  | _+1,[.last (.give _)] => true
  | _+1,[.last (.again xs)] => passes w env i i xs
  | _+1,[.last (.call j xs)] => passes w env i j xs
  | n+1,[.last (.switch _ cs)] => cs.all fun block => checkFlow w env i n (tasks block)
  | _,_ => false

def Forward (w : Workers) (env : Nat → Env) :=
  ∀ i sig, w.fns[i]?.join = some sig →
    ∃ n, checkFlow w env i n (tasks ((w.body i).code,(w.body i).last)) = true

end Workers
-- Indirect entries use the original function numbers, not worker numbers.
structure UnpackTable where
  bodies : Array Body
  infos : Array IR.Info

namespace UnpackTable
variable (p : UnpackTable)
structure Valid (abi : Targets) : Prop where
  check : CheckedTable p.bodies p.infos
  index : ∀ j n, (j,n) ∈ abi.unpack → ∃ f info,
    j.val < limit ∧ p.bodies[j.val]? = some f ∧ p.infos[j.val]? = some info ∧
    info.unpack = true ∧ Deep.Check.locals f = true ∧ n = info.sig.captures.length

end UnpackTable
namespace Borrow
-- Unabridged layouts. In particular a non-linear field is not erased.
structure Schema where
  shapes : IR.Shapes
  signatures : Array IR.Sig

inductive Header (D : Schema) : IR.Kind → Nat → List IR.Kind → Prop where
  | data {key own j rows row} (shape : D.shapes.lookup key = some rows)
      (hit : rows[j]? = some row) (ne : row ≠ []) : Header D (.data key own) j row
  | closure {key j f} (small : j < limit) (hit : D.signatures[j]? = some f)
      (role : f.role = .closure) (kind : f.args.head? = some (.clo key)) :
      Header D (.clo key) j f.captures

inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Paired R [] []
  | cons {a b as bs} (head : R a b) (rest : Paired R as bs) : Paired R (a::as) (b::bs)

inductive Fact where
  | slot (r : Nat) (k : IR.Kind)
  | tag (d r : Nat) (rows : List (List IR.Kind))
  | opened (r : Nat) (row : List IR.Kind)

def Fact.avoids (v : Nat) : Fact → Prop
  | .slot q _ | .opened q _ => q ≠ v
  | .tag d q _ => d ≠ v ∧ q ≠ v

def Fresh (Γ : List Fact) (v : Nat) := ∀ f ∈ Γ, Fact.avoids v f

inductive Has (D : Schema) (Γ : List Fact) : IR.Kind → Operand → Prop where
  | slot {k v} (m : Fact.slot v k ∈ Γ) : Has D Γ k (.var v)
  | num {n} : Has D Γ .num (.const n)
  | byte {n} : Has D Γ .byte (.const n)
  | widen {v} (m : Fact.slot v .byte ∈ Γ) : Has D Γ .num (.var v)
  | imm {n key rows own} (sh : D.shapes.lookup key = some rows)
      (hit : rows[n]? = some []) : Has D Γ (.data key own) (.const n)

inductive Bind : List Fact → List Nat → List IR.Kind → List Fact → Prop where
  | nil {Γ} : Bind Γ [] [] Γ
  | cons {Γ Δ d ds k ks} (fresh : Fresh Γ d) (rest : Bind (.slot d k::Γ) ds ks Δ) :
      Bind Γ (d::ds) (k::ks) Δ

inductive Set (D : Schema) (Γ : List Fact) (d : Nat) : Exp → List Fact → Prop where
  | bin {op x y k} (number : k = IR.Kind.num ∨ k = .byte) :
      Set D Γ d (.bin op x y) (.slot d k::Γ)
  | make {n xs key k row} (head : Header D k n row) (small : n < modulus)
      (size : xs.length+1 < limit) (args : Paired (Has D Γ) row xs) :
      Set D Γ d (.make (.const n::xs) key) (.slot d k::Γ)
  | tag {r key own rows} (arg : Has D Γ (.data key own) (.var r)) (ne : r ≠ d)
      (look : D.shapes.lookup key = some rows) :
      Set D Γ d (.tag (.var r)) (.tag d r rows::.slot d .num::Γ)
  | load {r row i k} (m : Fact.opened r row ∈ Γ) (field : row[i]? = some k) :
      Set D Γ d (.load (.var r) (8*(i+1))) (.slot d k::Γ)

inductive Route (D : Schema) (Γ : List Fact) : Option Nat → Nat → List Operand → List IR.Kind → Prop where
  | direct {j args f} (hit : D.signatures[j]? = some f) (plain : f.role ≠ .closure)
      (typed : Paired (Has D Γ) f.args args) : Route D Γ none j args f.result
  | ptr {r key args input output} (root : Has D Γ (.clo key) (.var r))
      (agree : ∀ (j : Nat) (f : IR.Sig), D.signatures[j]? = some f → f.role = .closure →
        f.args.head? = some (.clo key) → f.args = .clo key::input ∧ f.result = output)
      (typed : Paired (Has D Γ) input args) : Route D Γ (some r) 0 args output

inductive Refine (Γ : List Fact) : Operand → Nat → Nat → List Fact → Prop where
  | skip {w n j} : Refine Γ w n j Γ
  | openRow {v r rows j row} (m : Fact.tag v r rows ∈ Γ) (hit : rows[j]? = some row)
      (ne : row ≠ []) : Refine Γ (.var v) rows.length j (.opened r row::Γ)

inductive Code (D : Schema) (sig : IR.Sig) : List Fact → List Task → Prop where
  | set {Γ d e Δ l} (fresh : Fresh Γ d) (rule : Set D Γ d e Δ) (next : Code D sig Δ l) :
      Code D sig Γ (.ins (.set d e)::l)
  | join {Γ base ds args ks Δ l} (typed : Paired (Has D Γ) ks args)
      (keep : base ⊆ Γ) (bind : Bind base ds ks Δ) (next : Code D sig Δ l) : Code D sig Γ (.join ds args::l)
  | direct {Γ j args ks ds Δ l} (route : Route D Γ none j args ks)
      (bind : Bind Γ ds ks Δ) (next : Code D sig Δ l) :
      Code D sig Γ (.ins (.call ds j args)::l)
  | ptr {Γ r args ks ds Δ l} (route : Route D Γ (some r) 0 args ks)
      (bind : Bind Γ ds ks Δ) (next : Code D sig Δ l) :
      Code D sig Γ (.ins (.callPtr ds (.var r) args)::l)
  | choose {Γ w} {cs : List (List Ins × List Operand)} {ds l} (pick : Nat → List Fact)
      (refineRow : ∀ j, j < cs.length → Refine Γ w cs.length j (pick j)) (arms : ∀ (j : Nat) (code : List Ins) (ys : List Operand), cs[j]? = some (code,ys) →
      Code D sig (pick j) (code.map Task.ins ++ .join ds ys::l)) :
      Code D sig Γ (.ins (.switch w cs ds)::l)
  | branch {Γ w} {cs : List (List Ins × Last)} (pick : Nat → List Fact)
      (refineRow : ∀ j, j < cs.length → Refine Γ w cs.length j (pick j)) (arms : ∀ (j : Nat) (b : List Ins × Last), cs[j]? = some b →
      Code D sig (pick j) (tasks b)) :
      Code D sig Γ [.last (.switch w cs)]
  | give {Γ xs} (typed : Paired (Has D Γ) sig.result xs) : Code D sig Γ [.last (.give xs)]
  | again {Γ xs} (plain : sig.role ≠ .closure) (typed : Paired (Has D Γ) sig.args xs) :
      Code D sig Γ [.last (.again xs)]
  | tail {Γ j xs} (route : Route D Γ none j xs sig.result) : Code D sig Γ [.last (.call j xs)]
  | indirect {Γ r xs} (route : Route D Γ (some r) 0 xs sig.result) :
      Code D sig Γ [.last (.callPtr (.var r) xs)]

def initialFacts (sig : IR.Sig) (Γ : List Fact) : List Fact :=
  match sig.role with
  | .closure => .opened 0 sig.captures::Γ
  | _ => Γ

def Checked (D : Schema) (sig : IR.Sig) (f : Body) :=
  ∃ Γ, Bind [] (List.range f.params) sig.args Γ ∧
    Code D sig (initialFacts sig Γ) (tasks (f.code,f.last))

-- A closed collection of recursive types may have arbitrary sharing
-- of numeric words, but no erased pointer fields.
def covered (keys : List String) : IR.Kind → Bool
  | .num | .byte => true
  | .data key true => keys.contains key
  | _ => false

def complete (D : Schema) (keys : List String) :=
  keys.all fun key => (D.shapes.lookup key).any fun rs =>
    rs.all fun row => row.all (covered keys)

def Slots (w : Workers) (i : Nat) (ks : List IR.Kind) (env : Env) :=
  ∀ r key, (r,key) ∈ env → r < (w.body i).params ∧ ks[r]? = some (.data key false)

end Borrow
namespace Mixed
open Borrow
structure Image where
  w : Workers
  p : UnpackTable
  D : Schema
  env : Nat → Env
  keys : List String

inductive Builds (i : Nat) : List Task → Prop where
  | skip {d e k} (rest : Builds i k) : Builds i (.ins (.set d e)::k)
  | branch {op cs} (arms : ∀ (j : Nat) b, cs[j]? = some b → Builds i (tasks b)) :
      Builds i [.last (.switch op cs)]
  | nil : Builds i [.last (.give [.const 0])]
  | cons {d args v name} : Builds i [.ins (.call [d] i args),
      .ins (.set v (.make [.const 1,.const 0,.var d] name)),.last (.give [.var v])]

-- Follow an unchanged shared parameter through back edges.
def echo (r : Nat) : Nat → List Task → Bool
  | n+1,.ins (.set d _)::l => r != d && echo r n l
  | n+1,[.last (.switch _ cs)] => cs.all fun b => echo r n (tasks b)
  | _+1,[.last (.again xs)] => match xs[r]? with
    | some (.var d) => d == r
    | _ => false
  | _+1,[.last (.give xs)] => match xs[(1 : Nat)]? with
    | some (.var d) => d == r
    | _ => false
  | _,_ => false

inductive Returns (m : Image) (i : Nat) (input : List IR.Kind) : List IR.Kind → Prop where
  | closed {output} (known : output.all (covered m.keys) = true) : Returns m i input output
  | forward {key k r n} (known : covered m.keys k = true)
      (slot : input[r]? = some (.data key false)) (lt : r < (m.w.body i).params)
      (code : echo r n (tasks ((m.w.body i).code,(m.w.body i).last)) = true) :
      Returns m i input [k,.data key false]
  | rebuild {key page rows}
      (shape : m.D.shapes.lookup key = some [[],[.data page false,.data key true]])
      (pages : m.D.shapes.lookup page = some rows) (blank : rows[0]? = some [])
      (code : Builds i (tasks ((m.w.body i).code,(m.w.body i).last))) :
      Returns m i input [.data key true]

def pass (defs : Pool.Shapes) (count : Option Nat) : Pool.Row → List Operand → Bool
  | [], [] => true
  | none::ks, _::xs => pass defs count ks xs
  | some k::ks, .const n::xs => Pool.immediate defs k n && pass defs count ks xs
  | some _::ks, .var v::xs => count.any (v < ·) && pass defs count ks xs
  | _, _ => false

def Image.publicAt (m : Image) (i : Nat) := m.D.signatures[i]?.any (·.role == .entry)

def gate (m : Image) (i : Nat) (front : Bool) (j : Nat) (xs : List Operand) : Bool :=
  match m.w.fns[j]?.join with
  | none => !m.publicAt j
  | some sg => pass m.w.defs none sg.args xs ||
    (front && (m.env j).isEmpty && pass m.w.defs (some (m.w.body i).params) sg.args xs)

structure Scope where
  has : Nat → Bool
  indirect : Bool

def Scope.all : Scope := ⟨fun _ => true,true⟩

def gateIns (scope : Scope) (m : Image) (i : Nat) : Ins → Bool
  | .call _ j xs => scope.has j && gate m i false j xs
  | .callPtr .. => scope.indirect
  | _ => true

def check (scope : Scope) (m : Image) (i : Nat) : Nat → Bool → List Task → Bool
  | 0, _, _ => false
  | n+1, _, .ins (.call _ j xs)::l => (scope.has j && gate m i false j xs) && check scope m i n false l
  | n+1, _, .ins (.switch _ cs _)::l =>
    armsOK (gateIns scope m i) cs && check scope m i n false l
  | n+1, _, [.last (.switch _ cs)] => cs.all fun b => check scope m i n false (tasks b)
  | _+1, front, [.last (.call j xs)] => scope.has j && gate m i front j xs
  | _+1, _, [.last (.again _)] => scope.has i && !m.publicAt i
  | _+1, _, [.last (.callPtr ..)] => scope.indirect
  | n+1, _, .ins (.callPtr ..)::l => scope.indirect && check scope m i n false l
  | _+1, _, [.last _] => true
  | n+1, _, _::l => check scope m i n false l
  | _+1, _, [] => false

end Mixed
end Multi
end Rows
end LinearIR
end Path
end Surface.Wasm.Memory
