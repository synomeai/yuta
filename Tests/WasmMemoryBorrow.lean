import Yuta.Surface.WasmMemory.Forward
import Tests.WasmMemoryCoverage
import Yuta.Surface.WasmMemory.BorrowTable

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Coverage
namespace BorrowCoverage
deriving instance DecidableEq for IR.Kind
deriving instance DecidableEq for IR.Role
deriving instance DecidableEq for Fact

deriving instance DecidableEq for Operand
instance (d : Nat) (f : Fact) : Decidable (f.avoids d) := by
  cases f <;> simp only [Fact.avoids] <;> infer_instance

def clear (Γ : List Fact) (d : Nat) : Except String (Evidence (Borrow.Fresh Γ d)) := do
  let ok ← need (∀ f ∈ Γ, f.avoids d) s!"duplicate {d}"
  return ok

def has (D : Schema) (Γ : List Fact) (k : IR.Kind) (x : Operand) :
    Except String (Evidence (Has D Γ k x)) := do
  match (dependent := true) x with
  | .var v =>
    if m : Fact.slot v k ∈ Γ then return ⟨.slot m⟩
    if h : k = .num ∧ Fact.slot v .byte ∈ Γ then return ⟨by rw [h.1]; exact .widen h.2⟩
    throw s!"local {v} expected {repr k}"
  | .const n =>
    match (dependent := true) k with
    | .num => return ⟨.num⟩
    | .byte => return ⟨.byte⟩
    | .data key own =>
      let some rows := D.shapes.lookup key | throw "missing shape"
      let ok ← need (D.shapes.lookup key = some rows ∧ rows[n]? = some []) "immediate"
      return ⟨.imm ok.down.1 ok.down.2⟩
    | _ => throw "constant kind"

def args (D : Schema) (Γ : List Fact) (ks : List IR.Kind) (xs : List Operand) :
    Except String (Evidence (Paired (Has D Γ) ks xs)) :=
  match ks,xs with
  | [],[] => pure ⟨.nil⟩
  | k::ks,x::xs => do
    let a ← has D Γ k x
    let b ← args D Γ ks xs
    return ⟨.cons a.down b.down⟩
  | _,_ => throw "arity"

def dest (Γ : List Fact) (ds : List Nat) (ks : List IR.Kind) :
    Except String {Δ // Borrow.Bind Γ ds ks Δ} :=
  match ds,ks with
  | [],[] => pure ⟨Γ,.nil⟩
  | d::ds,k::ks => do
    let a ← clear Γ d
    let b ← dest (.slot d k::Γ) ds ks
    return ⟨_,.cons a.down b.property⟩
  | _,_ => throw "destination arity"

def expr (D : Schema) (info : IR.Info) (Γ : List Fact) (d : Nat) (e : Exp) :
    Except String {Δ // Borrow.Set D Γ d e Δ} := do
  let some k := info.locals.lookup d | throw "no local kind"
  match (dependent := true) e with
  | .bin .. =>
    let num ← need (k = .num ∨ k = .byte) "arithmetic"
    return ⟨_,.bin num.down⟩
  | .tag (.var r) =>
    let some (.data key own) := info.locals.lookup r | throw "tag source"
    let src ← has D Γ (.data key own) (.var r)
    match hit : D.shapes.lookup key with
    | some rows =>
      let ne ← need (r ≠ d) "tag aliases source"
      return ⟨_,.tag src.down ne.down hit⟩
    | none => throw "missing shape"
  | .make (.const j::xs) key =>
    let size ← need (j < modulus ∧ xs.length+1 < limit) "large make"
    let decl ← (show Except String {row // Header D k j row} from do
      match (dependent := true) k with
      | .data name own =>
        match sh : D.shapes.lookup name with
        | some rows =>
          match hit : rows[j]? with
          | some row =>
            let ne ← need (row ≠ []) "boxed immediate"
            return ⟨_,.data sh hit ne.down⟩
          | none => throw "tag"
        | none => throw "shape"
      | .clo name =>
        match hit : D.signatures[j]? with
        | some f =>
          let ok ← need (j < limit ∧ f.role = .closure ∧ f.args.head? = some (.clo name)) "closure"
          return ⟨_,.closure ok.down.1 hit ok.down.2.1 ok.down.2.2⟩
        | none => throw "closure index"
      | _ => throw "make kind")
    let fields ← args D Γ decl.val xs
    return ⟨_,.make decl.property size.down.1 size.down.2 fields.down⟩
  | .load (.var r) off =>
    let some row := Γ.findSome? (fun f => match f with
      | .opened q row => if r == q then some row else none
      | _ => none) | throw s!"unopened {r}"
    let i := off / 8 - 1
    let ok ← need (Fact.opened r row ∈ Γ ∧ row[i]? = some k ∧ off = 8*(i+1)) "field"
    return ⟨.slot d k::Γ,by rw [ok.down.2.2]; exact .load ok.down.1 ok.down.2.1⟩
  | _ => throw "expression"

def refineAt (Γ : List Fact) (w : Operand) (n j : Nat) : {Δ // Refine Γ w n j Δ} := Id.run do
  let .var v := w | return ⟨Γ,.skip⟩
  let some (r,rows) := Γ.findSome? (β := Nat × List (List IR.Kind)) (fun f => match f with
    | .tag q r rows => if q == v then some (r,rows) else none
    | _ => none) | return ⟨Γ,.skip⟩
  let some row := rows[j]? | return ⟨Γ,.skip⟩
  if h : w = .var v ∧ n = rows.length ∧ Fact.tag v r rows ∈ Γ ∧ rows[j]? = some row ∧ row ≠ [] then
    return ⟨.opened r row::Γ,by rw [h.1,h.2.1]; exact .openRow h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  return ⟨Γ,.skip⟩

def direct (D : Schema) (Γ : List Fact) (j : Nat) (xs : List Operand) :
    Except String {ks // Route D Γ none j xs ks} := do
  match hit : D.signatures[j]? with
  | some f =>
    let ok ← need (f.role ≠ .closure) "direct closure"
    let inputs ← args D Γ f.args xs
    return ⟨_,.direct hit ok.down inputs.down⟩
  | none => throw "function index"

def indirect (D : Schema) (info : IR.Info) (Γ : List Fact) (r : Nat) (xs : List Operand) :
    Except String {ks // Route D Γ (some r) 0 xs ks} := do
  let some (.clo key) := info.locals.lookup r | throw "indirect operand"
  let root ← has D Γ (.clo key) (.var r)
  let some sig := info.calls.lookup (.var r) | throw "call signature"
  let input := sig.args.tail
  let output := sig.result
  let ok ← allAt D.signatures.toList (fun _ f => f.role = .closure →
    f.args.head? = some (.clo key) → f.args = .clo key::input ∧ f.result = output)
    fun _ f _ => need _ "inconsistent closure signature"
  let given ← args D Γ input xs
  return ⟨output,.ptr root.down (fun j f e => ok.down j f (by simpa using e)) given.down⟩

def code (D : Schema) (info : IR.Info) (Γ : List Fact) (fuel : Nat) (l : List Task) :
    Except String (Evidence (Borrow.Code D info.sig Γ l)) :=
  match fuel,l with
  | 0,_ => throw "depth"
  | n+1,.ins (.set d e)::l => do
    let ne ← clear Γ d
    let step ← expr D info Γ d e
    let rest ← code D info step.val n l
    return ⟨.set ne.down step.property rest.down⟩
  | n+1,.join ds xs::l => do
    let some ks := ds.mapM (fun v => info.locals.lookup v) | throw "join kinds"
    let inputs ← args D Γ ks xs
    let bind ← dest Γ ds ks
    let rest ← code D info bind.val n l
    return ⟨.join inputs.down bind.property rest.down⟩
  | n+1,.ins (.call ds j xs)::l => do
    let site ← direct D Γ j xs
    let bind ← dest Γ ds site.val
    let rest ← code D info bind.val n l
    return ⟨.direct site.property bind.property rest.down⟩
  | n+1,.ins (.callPtr ds (.var r) xs)::l => do
    let site ← indirect D info Γ r xs
    let bind ← dest Γ ds site.val
    let rest ← code D info bind.val n l
    return ⟨.ptr site.property bind.property rest.down⟩
  | n+1,.ins (.switch w cs ds)::l => do
    let pick := fun j => (refineAt Γ w cs.length j).val
    let arms ← allAt cs (fun j b => Borrow.Code D info.sig (pick j)
      (b.1.map Task.ins ++ .join ds b.2::l))
      fun j b _ => code D info (pick j) n (b.1.map Task.ins ++ .join ds b.2::l)
    return ⟨.choose pick (fun j _ => (refineAt Γ w cs.length j).property)
      (fun j c ys e => arms.down j (c,ys) e)⟩
  | n+1,[.last (.switch w cs)] => do
    let pick := fun j => (refineAt Γ w cs.length j).val
    let arms ← allAt cs (fun j b => Borrow.Code D info.sig (pick j) (tasks b))
      fun j b _ => code D info (pick j) n (tasks b)
    return ⟨.branch pick (fun j _ => (refineAt Γ w cs.length j).property) arms.down⟩
  | _+1,[.last (.give xs)] => do
    let typed ← args D Γ info.sig.result xs
    return ⟨.give typed.down⟩
  | _+1,[.last (.again xs)] => do
    let plain ← need (info.sig.role ≠ .closure) "closure back edge"
    let typed ← args D Γ info.sig.args xs
    return ⟨.again plain.down typed.down⟩
  | _+1,[.last (.call j xs)] => do
    let site ← direct D Γ j xs
    let result ← need (site.val = info.sig.result) "tail result"
    return ⟨.tail (result.down ▸ site.property)⟩
  | _+1,[.last (.callPtr (.var r) xs)] => do
    let site ← indirect D info Γ r xs
    let result ← need (site.val = info.sig.result) "tail result"
    return ⟨.indirect (result.down ▸ site.property)⟩
  | _,_ => throw "control"

def body (D : Schema) (info : IR.Info) (f : Body) :
    Except String (Evidence (Borrow.Checked D info.sig f)) := do
  let start ← dest [] (List.range f.params) info.sig.args
  let checked ← code D info
    (initialFacts info.sig start.val)
    128 (tasks (f.code,f.last))
  return ⟨_,start.property,checked.down⟩

def allOrdinary (shapes : IR.Shapes) (fs : Array Body) (infos : Array IR.Info) :
    Except String (Evidence (Borrow.Table.CheckedAll
      ⟨fun i => fs[i]?.getD default,fun i => infos[i]?.getD {},{}⟩
      ⟨shapes,infos.map (·.sig)⟩)) := do
  let ok ← allAt infos.toList (fun j info => Borrow.Checked ⟨shapes,infos.map (·.sig)⟩
    info.sig (fs[j]?.getD default))
    fun j info _ => body ⟨shapes,infos.map (·.sig)⟩ info (fs[j]?.getD default)
  return ⟨by
    intro j sig hit
    change (infos.map (·.sig))[j]? = some sig at hit
    rw [Array.getElem?_map] at hit
    obtain ⟨info,e,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ok.down j info (by simpa using e)⟩


def forwarding (w : Workers) (env : Nat → LinearIR.Rows.Multi.Env) :
    Except String (Evidence (w.Forward env)) := do
  let ok ← allAt w.fns.toList (fun i sg => sg.isSome = true →
    Workers.checkFlow w env i 128 (tasks ((w.body i).code,(w.body i).last)) = true)
    fun i _ _ => need _ s!"shared argument changed at {i}"
  return ⟨by
    intro i sig hit
    cases e : w.fns[i]? with
    | none => rw [e] at hit; contradiction
    | some opt =>
      rw [e] at hit
      exact ⟨128,ok.down i opt (by simpa using e) (by simpa [Option.join] using congrArg Option.isSome hit)⟩⟩

end BorrowCoverage
