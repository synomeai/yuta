import Yuta.Surface.WasmMemory.BorrowTable

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}


def PathEnd (c : Context) (s : State) (k : List Task) :=
  (∃ t l why, Steps c s k t l ∧ Stops c t l why) ∨
  ∃ t last exit, Steps c s k t [.last last] ∧ Finish t last exit

theorem PathEnd.prepend {k l} (one : Step c s k t l) (rest : PathEnd c t l) :
    PathEnd c s k := by
  rcases rest with ⟨_,_,_,steps,stop⟩ | ⟨_,_,_,steps,fin⟩
  · exact .inl ⟨_,_,_,.cons one steps,stop⟩
  · exact .inr ⟨_,_,_,.cons one steps,fin⟩

theorem Code.total {sig l} (code : Code D sig Γ l) : PathEnd c s l := by
  induction code generalizing s with
  | @set Γ d e Δ l _ _ _ ih =>
    cases eq : setExp c s d e with
    | error => exact .inl ⟨_,_,_,.nil,.set eq⟩
    | ok => exact .prepend (.set eq) ih
  | join _ _ _ _ ih => exact .prepend .join ih
  | @direct Γ j args ks ds Δ l _ _ _ ih =>
    cases eq : call c s ds ⟨j,args.map (eval s),false⟩ none with
    | error => exact .inl ⟨_,_,_,.nil,.direct eq⟩
    | ok => exact .prepend (.direct eq) ih
  | @ptr Γ r args ks ds Δ l _ _ _ ih =>
    cases get : request s r args with
    | error => exact .inl ⟨_,_,_,.nil,.header get⟩
    | ok q =>
      cases eq : call c s ds q (some r) with
      | error => exact .inl ⟨_,_,_,.nil,.indirect get eq⟩
      | ok => exact .prepend (.indirect get eq) ih
  | @choose Γ w cs ds l pick _ _ ih =>
    cases cs with
    | nil => exact .inl ⟨_,_,_,.nil,.empty⟩
    | cons x xs =>
      have lt : Wasm.branch (x::xs).length (eval s w).1 < (x::xs).length := by
        simp only [Wasm.branch,List.length_cons]; omega
      have hit := List.getElem?_eq_getElem lt
      generalize (x::xs)[Wasm.branch (x::xs).length (eval s w).1] = b at hit
      obtain ⟨code,ys⟩ := b
      exact .prepend (.choose hit) (ih _ _ _ hit)
  | @branch Γ w cs pick _ _ ih =>
    cases cs with
    | nil => exact .inl ⟨_,_,_,.nil,.emptyLast⟩
    | cons x xs =>
      have lt : Wasm.branch (x::xs).length (eval s w).1 < (x::xs).length := by
        simp only [Wasm.branch,List.length_cons]; omega
      have hit := List.getElem?_eq_getElem lt
      exact .prepend (.endCase hit) (ih _ _ hit)
  | give => exact .inr ⟨_,_,_,.nil,.give⟩
  | again => exact .inr ⟨_,_,_,.nil,.again⟩
  | tail => exact .inr ⟨_,_,_,.nil,.tail⟩
  | @indirect Γ r xs =>
    cases eq : request s r xs with
    | error => exact .inl ⟨_,_,_,.nil,.tail eq⟩
    | ok => exact .inr ⟨_,_,_,.nil,.indirect eq⟩

def Runs (fs : Table) (prev : Invoke) (h : Heap) (q : Request) (out : Workers.Outcome) :=
  let f := fs.body q.id
  let s := start f h q.args
  let c := fs.ctx q.id prev
  (∃ why, Fails c f s why ∧ out = .error why) ∨
    ∃ t exit, Run c f s t exit ∧ out = finish prev q.id t exit

noncomputable def Table.execute (fs : Table) : Nat → Invoke
  | 0 => fun _ _ => .error .fuel
  | n+1 => by
    classical
    exact fun h q =>
      if ex : ∃ out, Runs fs (fs.execute n) h q out then ex.choose else .error .unsupported

theorem layers {fs : Table} (checked : fs.CheckedAll D) (n : Nat) :
    Layer D fs (fs.execute n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    apply Layer.more ih
    intro h q sig hit
    obtain ⟨_,_,code⟩ := checked _ _ hit
    have ex : ∃ out, Runs fs (fs.execute n) h q out := by
      rcases code.total (c := fs.ctx q.id (fs.execute n))
        (s := start (fs.body q.id) h q.args) with
        ⟨_,_,why,steps,stop⟩ | ⟨t,e,exit,steps,fin⟩
      · exact ⟨_,.inl ⟨why,⟨_,_,steps,stop⟩,rfl⟩⟩
      · exact ⟨_,.inr ⟨t,exit,⟨e,steps,fin⟩,rfl⟩⟩
    change Runs fs (fs.execute n) h q (fs.execute (n+1) h q)
    simp only [Table.execute,dite_eq_left ex]
    exact ex.choose_spec

theorem ordinary_safe {fs : Table} (checked : fs.CheckedAll D) (n : Nat) :
    Contract D (fs.execute n) := closed checked (layers checked n)

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
