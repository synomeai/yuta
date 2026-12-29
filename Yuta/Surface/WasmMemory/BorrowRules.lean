import Yuta.Surface.WasmMemory.BorrowSet

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow

inductive Route (D : Schema) (Γ : List Fact) : Option Nat → Nat → List Operand → List IR.Kind → Prop where
  | direct {j args f} (hit : D.signatures[j]? = some f) (plain : f.role ≠ .closure)
      (typed : Paired (Has D Γ) f.args args) : Route D Γ none j args f.result
  | ptr {r key args input output} (root : Has D Γ (.clo key) (.var r))
      (agree : ∀ (j : Nat) (f : IR.Sig), D.signatures[j]? = some f → f.role = .closure →
        f.args.head? = some (.clo key) → f.args = .clo key::input ∧ f.result = output)
      (typed : Paired (Has D Γ) input args) : Route D Γ (some r) 0 args output

-- A closure body receives the captures of the exact selected function.
def Input (D : Schema) (h : Heap) (ns : Bank) (req : Request) (output : List IR.Kind) :=
  ∃ f, D.signatures[req.id]? = some f ∧ f.result = output ∧
    Values D h.start ns f.args req.args ∧
    (f.role = .closure → ∃ v vs, req.args = v::vs ∧ Payload D h.start ns v f.captures)

def Contract (D : Schema) (invoke : Invoke) :=
  ∀ h ns req output, World h ns → Small D h.start → Input D h ns req output →
    match invoke h req with
    | .error why => Workers.Allowed why
    | .ok (t,ys) => ∃ bs, Growth h ns t bs ∧ Values D t.start bs output ys

inductive Refine (Γ : List Fact) : Operand → Nat → Nat → List Fact → Prop where
  | skip {w n j} : Refine Γ w n j Γ
  | openRow {v r rows j row} (m : Fact.tag v r rows ∈ Γ) (hit : rows[j]? = some row)
      (ne : row ≠ []) : Refine Γ (.var v) rows.length j (.opened r row::Γ)

inductive Code (D : Schema) (sig : IR.Sig) : List Fact → List Task → Prop where
  | set {Γ d e Δ l} (fresh : Fresh Γ d) (rule : Set D Γ d e Δ) (next : Code D sig Δ l) :
      Code D sig Γ (.ins (.set d e)::l)
  | join {Γ ds args ks Δ l} (typed : Paired (Has D Γ) ks args)
      (bind : Bind Γ ds ks Δ) (next : Code D sig Δ l) : Code D sig Γ (.join ds args::l)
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

variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}


theorem Route.directInput (rule : Route D Γ none i args ks) (a : Valid D s ns Γ) :
    Input D s.heap ns ⟨i,args.map (eval s),false⟩ ks := by
  cases rule with
  | direct hit plain typed =>
    exact ⟨_,hit,rfl,operands typed a,fun e => False.elim (plain e)⟩

theorem Route.request (rule : Route D Γ (some r) 0 args ks) (a : Valid D s ns Γ) :
    ∃ q, Path.request s r args = .ok q ∧ Input D s.heap ns q ks := by
  cases rule with
  | ptr root agree typed =>
    have g := root.typed a
    obtain ⟨j,f,x,ws,eq,m,data,rd,small,hit,role,kind,edges⟩ :=
      closure g a.world.good a.world.back
    obtain ⟨input,output⟩ := agree _ _ hit role kind
    change load s.heap (s.val r) 0 (s.gen r) = _ at rd
    unfold Path.request
    simp only [rd,small]
    refine ⟨_,rfl,f,hit,output,?_,fun _ => ⟨_,_,rfl,x,m,j,ws,eq,data,edges⟩⟩
    rw [input]; exact .cons g (operands typed a)

theorem call_safe {q root} (calls : Contract D c.invoke) (empty : c.plan.sites = [])
    (a : Valid D s ns Γ) (input : Input D s.heap ns q ks) (bind : Bind Γ ds ks Δ) :
    Post D s ns Δ (call c s ds q root) := by
  have result := calls _ _ _ _ a.world a.small input
  unfold call
  cases e : c.invoke s.heap q <;> rw [e] at result
  · exact result
  · next pair =>
      obtain ⟨u,ys⟩ := pair
      obtain ⟨bs,growth,values⟩ := result
      let z := {barrier s with heap := u}
      have init : Valid D z bs Γ := a.change growth rfl rfl
      have same : ∃ n, release c (assign z ds ys) ds root = .ok u n := by
        cases root <;> cases ds <;> simp [release,widths,empty,callPtr,reclaim,assign_eq,z]
      obtain ⟨n,ok⟩ := same
      change Post _ _ _ _ (Path.next (release c (assign z ds ys) ds root) _)
      rw [ok]
      have eq : (assign z ds ys).heap = u := (assign_eq _ _ _).1
      have next := bind.assign init values
      have g : Growth s.heap ns (assign z ds ys).heap bs := by rw [eq]; exact growth
      have same : ({assign z ds ys with heap := u} : State) = assign z ds ys := by rw [← eq]
      change Post _ _ _ _ (.ok {assign z ds ys with heap := u})
      rw [same]
      exact ⟨_,g,next⟩

theorem Refine.enter {w n} (rule : Refine Γ w n (branch n (eval s w).1) Δ)
    (a : Valid D s ns Γ) (info : IR.Info) :
    Valid D (arm info s w (branch n (eval s w).1)) ns Δ := by
  generalize e : branch n (eval s w).1 = j at rule ⊢
  cases rule with
  | skip =>
    cases w <;> exact a.change (.refl a.world) rfl rfl
  | @openRow v r rows j row m hit ne =>
    have b : Valid D (arm info s (.var v) j) ns Γ := a.change (.refl a.world) rfl rfl
    refine ⟨b.world,b.small,b.bounds,?_⟩
    intro f mf
    rcases List.mem_cons.mp mf with rfl|mf
    · exact a.regs _ m _ _ e hit ne
    · exact b.regs f mf

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
