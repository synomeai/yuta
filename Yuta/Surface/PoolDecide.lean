import Yuta.Surface.PoolBorrow

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows LinearIR.Rows.Multi
namespace Coverage

def checkWorker (w : Workers) (i : Nat) (sig : Signature) (env : Nat → Multi.Env := fun _ => []) :
    Except String (Evidence (∃ cert a,
      localPlan (w.types i) i (w.body i) sig = .ok cert ∧ (w.ctx i).plan = cert.plan ∧
      nonemptyBranches (budget (w.body i)) (tasks ((w.body i).code,(w.body i).last)) = true ∧
      Facts.bindRow {} (w.params i) sig.args = .ok a ∧
      attach (w.params i) sig.args [] = some a.roots ∧
      Multi.Program w.abi (w.types i) (env i) a [] (tasks ((w.body i).code,(w.body i).last)))) := do
  let f := w.body i
  match acc : localPlan (w.types i) i (w.body i) sig with
  | .error e => throw s!"localPlan {repr e}"
  | .ok cert =>
    let plan ← need ((w.ctx i).plan.sites = cert.plan.sites) "sites"
    let pop ← need (nonemptyBranches (budget f) (tasks (f.code,f.last)) = true) "branches"
    let a ← checked (Facts.bindRow {} (w.params i) sig.args)
    let dest ← need (attach (w.params i) sig.args [] = some a.val.roots) "entry roots"
    let code ← synth w.abi (w.types i) (env i) (budget f) a.val [] (tasks (f.code,f.last))
    return ⟨cert,a.val,acc,congrArg PoolPlan.mk plan.down,pop.down,
      a.property,dest.down,code.down⟩

def checkedUnpack (p : UnpackTable) (abi : Targets) : Except String (Evidence (p.Valid abi)) := do
  let check ← allAt p.infos.toList (fun i info => ∀ f, p.bodies[i]? = some f →
    info.unpack = true → checkUnpack f info.sig = true) fun i info _ => do
    match hit : p.bodies[i]? with
    | none => return ⟨by intro f e; rw [hit] at e; contradiction⟩
    | some f =>
      let ok ← need (info.unpack = true → checkUnpack f info.sig = true) "invalid unpack"
      return ⟨by intro b e; rw [hit] at e; cases e; exact ok.down⟩
  let targets ← allAt abi.unpack (fun _ jn => ∃ f info,
    jn.1.val < limit ∧ p.bodies[jn.1.val]? = some f ∧ p.infos[jn.1.val]? = some info ∧
    info.unpack = true ∧ Deep.Check.locals f = true ∧ jn.2 = info.sig.captures.length)
    fun _ jn _ => do
      let j := jn.1.val
      match a : p.bodies[j]?, b : p.infos[j]? with
      | some f, some info =>
        let ok ← need (j < limit ∧ info.unpack = true ∧ Deep.Check.locals f = true ∧
          jn.2 = info.sig.captures.length) "capture layout"
        return ⟨f,info,ok.down.1,a,b,ok.down.2⟩
      | _,_ => throw "missing unpack target"
  return ⟨⟨fun i f info a b => check.down i info (by simpa using b) f a,by
    intro j n m
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
    exact targets.down i _ h⟩⟩

end Coverage

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Mixed Coverage
namespace MixedCoverage

def defs (D : Schema) : Pool.Shapes :=
  D.shapes.map fun (k,rs) => (k,rs.map fun r => r.map IR.Kind.root)

def field (D : Schema) (name : String) (j i : Nat) : Option String := do
  let rows ← D.shapes.lookup name
  let row ← rows[j]?
  let .data key false ← row[i]? | none
  some key

def simpleExpr : Exp → Bool
  | .make .. => false
  | _ => true

def sources (D : Schema) (Γ : List Fact) (L : List Fact) (a : Marks) (xs : List Operand) :
    Except String (Evidence (Surface.Paired (Source D Γ L) a xs)) :=
  match a,xs with
  | [],[] => pure ⟨.nil⟩
  | (k,b)::ks,x::xs => do
    let hd ← (show Except String (Evidence (Source D Γ L (k,b) x)) from do
      match BorrowCoverage.has D Γ k x with
      | .ok h => return ⟨.base h.down⟩
      | .error _ =>
        match (dependent := true) x with
        | .const _ => throw "invalid shared immediate"
        | .var d =>
          let off ← need (b = false ∨ k.root = none) "expected stable input"
          let m ← need (Fact.slot d k ∈ L) s!"missing provenance for {d} as {repr k}"
          return ⟨.localRef m.down off.down⟩)
    let tl ← sources D Γ L ks xs
    return ⟨.cons hd.down tl.down⟩
  | _,_ => throw "reference arity"

def putValues (Γ : List Fact) (L : List Fact) (ds : List Nat) (a : Marks) :
    Except String {p : List Fact × List Fact // Deposit Γ L ds a p.1 p.2} :=
  match ds,a with
  | [],[] => pure ⟨(Γ,L),.nil⟩
  | d::ds,(k,true)::ks => do
    let ne ← BorrowCoverage.clear Γ d
    let away ← BorrowCoverage.clear L d
    let b ← putValues (.slot d k::Γ) L ds ks
    return ⟨b.val,.stable ne.down away.down b.property⟩
  | d::ds,(k,false)::ks => do
    let ne ← BorrowCoverage.clear Γ d
    let away ← BorrowCoverage.clear L d
    let b ← putValues Γ (.slot d k::L) ds ks
    return ⟨b.val,.tree ne.down away.down b.property⟩
  | _,_ => throw "reference destinations"

def getSig (m : Image) (j : Nat) :
    Except String {f // m.D.signatures[j]? = some f} :=
  match m.D.signatures[j]? with
  | some f => .ok ⟨f,rfl⟩
  | none => .error "missing worker signature"

def traceBlock (m : Image) (i : Nat) (input : Marks) (output : List IR.Kind)
    (kind : Nat → Option IR.Kind) (Γ : List Fact) (L : List Fact) (fuel : Nat)
    (l : List Task) (tail : Unit → List Task)
    (terminal : Option (Evidence (tail () = [])))
    (finish : ∀ ctx live ds xs, Except String
      (Evidence (TraceCode m i input output ctx live (.join ds xs :: tail ())))) :
    Except String (Evidence (TraceCode m i input output Γ L (l ++ tail ()))) :=
  match fuel,l with
  | 0,_ => throw "reference depth"
  | n+1,.ins (.set d (.make (.const j::xs) name))::l => do
    let ne ← BorrowCoverage.clear Γ d
    let away ← BorrowCoverage.clear L d
    -- Pool binds a freshly allocated data box as a root as well. Only
    -- its shared fields, never the root, can flow into a shared slot.
    let some (.data key _) := kind d | throw "non-data construction"
    let some rows := m.D.shapes.lookup key | throw "unknown reference layout"
    let some row := rows[j]? | throw "reference tag"
    let ok ← need (m.D.shapes.lookup key = some rows ∧ rows[j]? = some row ∧ row ≠ [] ∧
      j < modulus ∧ xs.length+1 < limit) "reference layout"
    let args ← sources m.D Γ L (loose row) xs
    let rest ← traceBlock m i input output kind Γ (.slot d (.data key true)::liveSlots L) n l tail terminal finish
    return ⟨.make ne.down away.down (.data ok.down.1 ok.down.2.1 ok.down.2.2.1)
      ok.down.2.2.2.1 ok.down.2.2.2.2 args.down rest.down⟩
  | n+1,.ins (.set d e)::l => do
    let ne ← BorrowCoverage.clear Γ d
    match BorrowCoverage.expr m.D kind Γ d e with
    | .ok step =>
      let away ← BorrowCoverage.clear L d
      let plain ← need (simpleExpr e = true) "reference make"
      let rest ← traceBlock m i input output kind step.val L n l tail terminal finish
      return ⟨.simple ne.down away.down step.property
        (by intro xs key eq; have h := plain.down; rw [eq] at h; contradiction) rest.down⟩
    | .error why =>
      match (dependent := true) e with
      | .tag (.var r) =>
        let some (.data key _) := kind r | throw why
        let some rows := m.D.shapes.lookup key | throw why
        let ok ← need (r ≠ d ∧ Fact.slot r (.data key true) ∈ L ∧ m.D.shapes.lookup key = some rows) why
        let rest ← traceBlock m i input output kind Γ [.tag d r rows] n l tail terminal finish
        return ⟨.drop ne.down ok.down.1 ok.down.2.1 ok.down.2.2 rest.down⟩
      | .load (.var r) off =>
        let some row := L.findSome? (fun f => match f with
          | .opened q row => if r == q then some row else none
          | _ => none) | throw why
        let idx := off / 8 - 1
        let some k := row[idx]? | throw why
        let away ← BorrowCoverage.clear L d
        let ok ← need (Fact.opened r row ∈ L ∧ row[idx]? = some k ∧ k.root = none ∧ off = 8*(idx+1)) why
        let rest ← traceBlock m i input output kind (.slot d k::Γ) L n l tail terminal finish
        return ⟨by rw [ok.down.2.2.2]; exact .read ne.down away.down ok.down.1 ok.down.2.1 ok.down.2.2.1 rest.down⟩
      | _ => throw why
  | _+1,[.join ds xs] => finish Γ L ds xs
  | n+1,.ins (.call ds j xs)::l => do
    let ⟨f,hit⟩ ← getSig m j
    let args ← sources m.D Γ L (modes m j f.args) xs
    let bind ← putValues Γ [] ds (loose f.result)
    let rest ← traceBlock m i input output kind bind.val.1 bind.val.2 n l tail terminal finish
    return ⟨.call hit args.down bind.property rest.down⟩
  | n+1,.ins (.switch w cs ds)::l => do
    let openAt := BorrowCoverage.refineAt Γ w cs.length
    let pick := fun j => (openAt j).val
    let refineLive := BorrowCoverage.refineAt L w cs.length
    let live := fun j => (refineLive j).val
    let some ks := ds.mapM kind | throw "join kinds"
    let bind ← putValues Γ [] ds (loose ks)
    let next ← traceBlock m i input output kind bind.val.1 bind.val.2 n l tail terminal finish
    let arms ← allAt cs (fun j b => TraceCode m i input output (pick j) (live j)
      ((b.1.map Task.ins ++ [.join ds b.2]) ++ (l ++ tail ())))
      fun j b _ => traceBlock m i input output kind (pick j) (live j) n (b.1.map Task.ins ++ [.join ds b.2])
        (fun _ => l ++ tail ()) none fun ctx live dests xs => do
          let same ← need (dests = ds) "join destinations"
          let inputs ← sources m.D ctx live (loose ks) xs
          let keep ← need (∀ f ∈ Γ, f ∈ ctx) "lost outer reference at join"
          return ⟨by rw [same.down]; exact .join inputs.down (fun _ h => keep.down _ h) bind.property next.down⟩
    return ⟨.choose pick live (fun j _ => (refineLive j).property) (fun j _ => (openAt j).property)
      (fun j c ys e => by simpa using arms.down j (c,ys) e)⟩
  | n+1,[.last (.switch w cs)] => do
    let some endOk := terminal | throw "unexpected end"
    let openAt := BorrowCoverage.refineAt Γ w cs.length
    let pick := fun j => (openAt j).val
    let refineLive := BorrowCoverage.refineAt L w cs.length
    let live := fun j => (refineLive j).val
    let arms ← allAt cs (fun j b => TraceCode m i input output (pick j) (live j) (tasks b))
      fun j b _ => do
        let e ← traceBlock m i input output kind (pick j) (live j) n (tasks b) (fun _ => []) (some ⟨rfl⟩)
          (fun _ _ _ _ => throw "unexpected join")
        return ⟨by simpa using e.down⟩
    return ⟨by rw [endOk.down,List.append_nil]; exact .branch pick live (fun j _ => (refineLive j).property) (fun j _ => (openAt j).property) arms.down⟩
  | _+1,[.last (.give xs)] => do
    let some endOk := terminal | throw "unexpected end"
    let typed ← sources m.D Γ L (loose output) xs
    return ⟨by rw [endOk.down,List.append_nil]; exact .give typed.down⟩
  | _+1,[.last (.again xs)] => do
    let some endOk := terminal | throw "unexpected end"
    let typed ← sources m.D Γ L input xs
    return ⟨by rw [endOk.down,List.append_nil]; exact .again typed.down⟩
  | _+1,[.last (.call j xs)] => do
    let some endOk := terminal | throw "unexpected end"
    let ⟨f,hit⟩ ← getSig m j
    let res ← need (f.result = output) "reference tail signature"
    let typed ← sources m.D Γ L (modes m j f.args) xs
    return ⟨by rw [endOk.down,List.append_nil]; exact .tail hit res.down typed.down⟩
  | _,_ => throw "unsupported reference flow"

def references (m : Mixed.Image) (i : Nat) (input output : List IR.Kind) :
    Except String (Evidence (References m i input output)) := do
  if ok : output.all (covered m.keys) = true then return ⟨fun e => False.elim (e ok)⟩
  let b := m.w.body i
  let kind := fun d => (m.w.ctx i).info.locals.lookup d
  let a := modes m i input
  let bind ← putValues [] [] (m.w.params i) a
  let code ← traceBlock m i a output kind bind.val.1 bind.val.2 (budget b)
    (tasks (b.code,b.last)) (fun _ => []) (some ⟨rfl⟩) (fun _ _ _ _ => throw "unexpected join")
  return ⟨fun _ => ⟨_,_,bind.property,by simpa using code.down⟩⟩

def row (m : Mixed.Image) (i : Nat) (f : IR.Sig) : Option Pool.Signature → Prop
  | none => Borrow.Checked m.D f (m.w.body i) ∧
    ∃ n, Mixed.check .all m i n (m.publicAt i) (tasks ((m.w.body i).code,(m.w.body i).last)) = true
  | some sg => f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧ sg.result = f.result.map IR.Kind.root ∧
    Slots m.w i f.args (m.env i) ∧ References m i f.args f.result

def inspect (m : Mixed.Image) (i : Nat) (f : IR.Sig) :
    Except String (Evidence (row m i f m.w.fns[i]?.join)) := do
  match eq : m.w.fns[i]?.join with
  | none =>
    let b := m.w.body i
    let info := {(m.w.ctx i).info with sig := f}
    let ok ← BorrowCoverage.body m.D info b
    let gate ← need (Mixed.check .all m i (budget b) (m.publicAt i) (tasks (b.code,b.last)) = true) s!"gate {i}"
    return ⟨by rw [eq]; exact ⟨ok.down,(budget b),gate.down⟩⟩
  | some sg =>
    let sig ← need (f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧
      sg.result = f.result.map IR.Kind.root) s!"signature {i}"
    let slots ← need (∀ p ∈ m.env i, p.1 < (m.w.body i).params ∧
      f.args[p.1]? = some (.data p.2 false)) s!"shared {i}"
    let known ← references m i f.args f.result
    return ⟨by
      rw [eq]
      exact ⟨sig.down.1,sig.down.2.1,sig.down.2.2,fun r key h => slots.down (r,key) h,known.down⟩⟩

deriving instance BEq for IR.Sig
mutual
def sameCode : List Ins → List Ins → Bool
  | [], [] => true
  | .set d e::l, .set q f::k => d == q && e == f && sameCode l k
  | .call ds j xs::l, .call es i ys::k => ds == es && j == i && xs == ys && sameCode l k
  | .callPtr ds v xs::l, .callPtr es w ys::k => ds == es && v == w && xs == ys && sameCode l k
  | .switch v cs ds::l, .switch w bs es::k =>
    v == w && ds == es && sameArms cs bs && sameCode l k
  | _,_ => false
def sameArms : List (List Ins × List Operand) → List (List Ins × List Operand) → Bool
  | [], [] => true
  | (l,xs)::cs, (k,ys)::bs => xs == ys && sameCode l k && sameArms cs bs
  | _,_ => false
end

mutual
def sameLast : Last → Last → Bool
  | .give xs, .give ys | .again xs, .again ys => xs == ys
  | .call i xs, .call j ys => i == j && xs == ys
  | .callPtr v xs, .callPtr w ys => v == w && xs == ys
  | .switch v cs, .switch w bs => v == w && sameEnds cs bs
  | _,_ => false
def sameEnds : List (List Ins × Last) → List (List Ins × Last) → Bool
  | [], [] => true
  | (l,e)::cs, (k,f)::bs => sameCode l k && sameLast e f && sameEnds cs bs
  | _,_ => false
end
instance : BEq Ins := ⟨fun i j => sameCode [i] [j]⟩
instance : BEq Last := ⟨sameLast⟩
deriving instance BEq for Body

-- Replay numbering from an empty queue with only materialized workers
-- enabled. The active copies must be exactly the replayed suffix.
def replay (fs : Array Body) (exports : List (String × Nat)) (infos : Array IR.Info)
    (D : Schema) (r : Pool.Report) : Bool := Id.run do
  unless D.signatures.size == r.bodies.size && fs.size == infos.size && r.originals.size == r.bodies.size &&
      r.plans.size == r.bodies.size && fs.size ≤ r.bodies.size do return false
  let copies := r.originals.extract fs.size r.originals.size
  let mut fns := Array.replicate infos.size none
  for j in copies do
    fns := fns.setIfInBounds j (infos[j]?.bind Pool.ownership)
  let ts : Pool.Types := {defs := defs D, fns}
  let mut state : Pool.Copies := {}
  let publicIds := exports.foldl (fun a e => a.setIfInBounds e.2 true) (Array.replicate fs.size false)
  for (b,i) in r.bodies.toList.zipIdx do
    let own := decide (fs.size ≤ i)
    let some j := (if own then state.queue[i-fs.size]? else some i) | return false
    let some src := fs[j]? | return false
    let some info := infos[j]? | return false
    unless D.signatures[i]? == some info.sig && r.originals[i]? == some j && r.plans[i]?.join.isSome == own &&
        (!own || (ts.fns[j]?.join.isSome && state.ids[j]?.join == some i)) do return false
    let front := info.sig.role == .entry && publicIds[i]?.getD false && src.code.isEmpty
    let (body,next) := (Pool.version ⟨ts,if own then .own else .borrow,
      if front then some src.params else none⟩ src).run state
    unless body == b do return false
    state := next
  return state.queue == copies && state.guarded == r.guarded
end MixedCoverage
