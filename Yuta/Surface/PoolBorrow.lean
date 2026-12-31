import Yuta.Surface.PoolWorker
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
    Except String (Evidence (Surface.Paired (Has D Γ) ks xs)) :=
  match ks,xs with
  | [],[] => pure ⟨.nil⟩
  | k::ks,x::xs => do
    let a ← has D Γ k x
    let b ← args D Γ ks xs
    return ⟨.cons a.down b.down⟩
  | _,_ => throw "arity"

-- Dense local numbers are common, but neither order nor density is
-- required. A bound proves freshness without searching the context.
structure Bound (Γ : List Fact) where
  next : Nat
  valid : ∀ d, next ≤ d → Borrow.Fresh Γ d

def pushBound {Γ} (b : Bound Γ) (f : Fact) : Bound (f::Γ) :=
  let top := match f with
    | .slot d _ | .opened d _ => d+1
    | .tag d r _ => max d r + 1
  ⟨max b.next top,by
    intro d ge x mem
    rcases List.mem_cons.mp mem with rfl|m
    · cases x <;> simp [Fact.avoids] <;> simp_all [top] <;> omega
    · exact b.valid d (by omega) x m⟩

def bound : (Γ : List Fact) → Bound Γ
  | [] => ⟨0,by simp [Borrow.Fresh]⟩
  | x::xs => pushBound (bound xs) x

def freeAt {Γ} (b : Bound Γ) (d : Nat) : Except String (Evidence (Borrow.Fresh Γ d)) :=
  if h : b.next ≤ d then .ok ⟨b.valid d h⟩ else clear Γ d

structure Dest (Γ : List Fact) (ds : List Nat) (ks : List IR.Kind) where
  val : List Fact
  high : Bound val
  property : Borrow.Bind Γ ds ks val
  keep : Γ ⊆ val

def bindAt {Γ : List Fact} (high : Bound Γ) (ds : List Nat) (ks : List IR.Kind) :
    Except String (Dest Γ ds ks) :=
  match ds,ks with
  | [],[] => pure ⟨Γ,high,.nil,List.Subset.refl _⟩
  | d::ds,k::ks => do
    let a ← freeAt high d
    let b ← bindAt (pushBound high (.slot d k)) ds ks
    return ⟨_,b.high,.cons a.down b.property,fun _ m => b.keep (List.mem_cons_of_mem _ m)⟩
  | _,_ => throw "destination arity"

theorem setKeep {D Γ d e Δ} (step : Borrow.Set D Γ d e Δ) : Γ ⊆ Δ := by
  cases step <;> simp [List.subset_def] <;> grind

theorem refineKeep {Γ w n j Δ} (r : Refine Γ w n j Δ) : Γ ⊆ Δ := by
  cases r <;> simp

def afterSet {D Γ d e Δ} (step : Borrow.Set D Γ d e Δ) (b : Bound Γ) : Bound Δ :=
  ⟨max b.next (d+1),by
    intro x ge f mem
    have old := b.valid x (by omega)
    have ne : d ≠ x := by omega
    cases step with
    | tag arg =>
      rcases List.mem_cons.mp mem with rfl|m
      · cases arg with
        | slot h => exact ⟨ne,old _ h⟩
      · rcases List.mem_cons.mp m with rfl|m
        · exact ne
        · exact old _ m
    | _ =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ne
      · exact old _ m⟩

def afterRefine {Γ w n j Δ} (r : Refine Γ w n j Δ) (b : Bound Γ) : Bound Δ :=
  ⟨b.next,by
    intro d ge f mem
    have old := b.valid d ge
    cases r with
    | skip => exact old _ mem
    | openRow h =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact (old _ h).2
      · exact old _ m⟩

def expr (D : Schema) (kind : Nat → Option IR.Kind) (Γ : List Fact) (d : Nat) (e : Exp) :
    Except String {Δ // Borrow.Set D Γ d e Δ} := do
  let some k := kind d | throw "no local kind"
  match (dependent := true) e with
  | .bin .. =>
    let num ← need (k = .num ∨ k = .byte) "arithmetic"
    return ⟨_,.bin num.down⟩
  | .tag (.var r) =>
    let some (.data key own) := kind r | throw "tag source"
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

-- Each arm discharges only the join. Its continuation is already checked
-- in the common context, before introducing the arm's private facts.
-- Only proofs force the suffix. Never materialize it at a nested join.
def segment (D : Schema) (info : IR.Info) (kind : Nat → Option IR.Kind)
    (base : List Fact) {Γ : List Fact} (high : Bound Γ) (sub : base ⊆ Γ) (tags : Bool) (fuel : Nat)
    (l : List Task) (tail : Unit → List Task)
    (terminal : Option (Evidence (tail () = [])))
    (finish : ∀ ctx ds xs, base ⊆ ctx → Except String
      (Evidence (Borrow.Code D info.sig ctx (.join ds xs :: tail ())))) :
    Except String (Evidence (Borrow.Code D info.sig Γ (l ++ tail ()))) :=
  match fuel,l with
  | 0,_ => throw "depth"
  | n+1,.ins (.set d e)::l => do
    let ne ← freeAt high d
    let step ← expr D kind Γ d e
    let rest ← segment D info kind base (afterSet step.property high)
      (List.Subset.trans sub (setKeep step.property)) (tags || e matches .tag _) n l tail terminal finish
    return ⟨.set ne.down step.property rest.down⟩
  | _+1,[.join ds xs] => finish Γ ds xs sub
  | n+1,.ins (.call ds j xs)::l => do
    let site ← direct D Γ j xs
    let bind ← bindAt high ds site.val
    let rest ← segment D info kind base bind.high (List.Subset.trans sub bind.keep) tags n l tail terminal finish
    return ⟨.direct site.property bind.property rest.down⟩
  | n+1,.ins (.callPtr ds (.var r) xs)::l => do
    let site ← indirect D info Γ r xs
    let bind ← bindAt high ds site.val
    let rest ← segment D info kind base bind.high (List.Subset.trans sub bind.keep) tags n l tail terminal finish
    return ⟨.ptr site.property bind.property rest.down⟩
  | n+1,.ins (.switch w cs ds)::l => do
    let openAt := fun j => if tags then refineAt Γ w cs.length j else ⟨Γ,.skip⟩
    let pick := fun j => (openAt j).val
    let some ks := ds.mapM kind | throw "join kinds"
    let bind ← bindAt high ds ks
    let next ← segment D info kind base bind.high (List.Subset.trans sub bind.keep) tags n l tail terminal finish
    let arms ← allAt cs (fun j b => Borrow.Code D info.sig (pick j)
      ((b.1.map Task.ins ++ [.join ds b.2]) ++ (l ++ tail ())))
      fun j b _ => segment D info kind Γ (afterRefine (openAt j).property high)
        (refineKeep (openAt j).property) tags n (b.1.map Task.ins ++ [.join ds b.2]) (fun _ => l ++ tail ()) none
        fun ctx dests xs keep => do
          let same ← need (dests = ds) "join destinations"
          let inputs ← args D ctx ks xs
          return ⟨by
            rw [same.down]
            exact .join inputs.down keep
              bind.property next.down⟩
    return ⟨.choose pick (fun j _ => (openAt j).property)
      (fun j c ys e => by simpa using arms.down j (c,ys) e)⟩
  | n+1,[.last (.switch w cs)] => do
    let some endOk := terminal | throw "unexpected end"
    let openAt := fun j => if tags then refineAt Γ w cs.length j else ⟨Γ,.skip⟩
    let pick := fun j => (openAt j).val
    let arms ← allAt cs (fun j b => Borrow.Code D info.sig (pick j) (tasks b))
      fun j b _ => do
        let e ← segment D info kind Γ (afterRefine (openAt j).property high)
          (refineKeep (openAt j).property) tags n (tasks b) (fun _ => []) (some ⟨rfl⟩) (fun _ _ _ _ => throw "unexpected join")
        return ⟨by simpa using e.down⟩
    return ⟨by rw [endOk.down,List.append_nil]; exact .branch pick (fun j _ => (openAt j).property) arms.down⟩
  | _+1,[.last (.give xs)] => do
    let some endOk := terminal | throw "unexpected end"
    let typed ← args D Γ info.sig.result xs
    return ⟨by rw [endOk.down,List.append_nil]; exact .give typed.down⟩
  | _+1,[.last (.again xs)] => do
    let some endOk := terminal | throw "unexpected end"
    let plain ← need (info.sig.role ≠ .closure) "closure back edge"
    let typed ← args D Γ info.sig.args xs
    return ⟨by rw [endOk.down,List.append_nil]; exact .again plain.down typed.down⟩
  | _+1,[.last (.call j xs)] => do
    let some endOk := terminal | throw "unexpected end"
    let site ← direct D Γ j xs
    let result ← need (site.val = info.sig.result) "tail result"
    return ⟨by rw [endOk.down,List.append_nil]; exact .tail (result.down ▸ site.property)⟩
  | _+1,[.last (.callPtr (.var r) xs)] => do
    let some endOk := terminal | throw "unexpected end"
    let site ← indirect D info Γ r xs
    let result ← need (site.val = info.sig.result) "tail result"
    return ⟨by rw [endOk.down,List.append_nil]; exact .indirect (result.down ▸ site.property)⟩
  | _,_ => throw "control"

def code (D : Schema) (info : IR.Info) (Γ : List Fact) (fuel : Nat) (l : List Task) :
    Except String (Evidence (Borrow.Code D info.sig Γ l)) := do
  let tab := info.locals.foldr (fun (d,k) a => a.setIfInBounds d (some k))
    (Array.replicate (info.locals.length+1) none)
  let lookup := fun d => if d < tab.size then tab[d]?.join else info.locals.lookup d
  let e ← segment D info lookup Γ (bound Γ) (List.Subset.refl _)
    (Γ.any fun f => f matches .tag ..) fuel l (fun _ => []) (some ⟨rfl⟩) (fun _ _ _ _ => throw "unexpected join")
  return ⟨by simpa using e.down⟩

def body (D : Schema) (info : IR.Info) (f : Body) :
    Except String (Evidence (Borrow.Checked D info.sig f)) := do
  let start ← bindAt (bound []) (List.range f.params) info.sig.args
  let checked ← code D info
    (initialFacts info.sig start.val)
    (budget f) (tasks (f.code,f.last))
  return ⟨_,start.property,checked.down⟩

def forwarding (w : Workers) (env : Nat → LinearIR.Rows.Multi.Env) :
    Except String (Evidence (w.Forward env)) := do
  let ok ← allAt w.fns.toList (fun i sg => sg.isSome = true →
    Workers.checkFlow w env i (budget (w.body i)) (tasks ((w.body i).code,(w.body i).last)) = true)
    fun i _ _ => need _ s!"shared argument changed at {i}"
  return ⟨by
    intro i sig hit
    cases e : w.fns[i]? with
    | none => rw [e] at hit; contradiction
    | some opt =>
      rw [e] at hit
      exact ⟨budget (w.body i),ok.down i opt (by simpa using e) (by simpa [Option.join] using congrArg Option.isSome hit)⟩⟩

end BorrowCoverage
