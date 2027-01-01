import Yuta.Surface_WasmMemory_BorrowRules

theorem Surface.Wasm.branch_cases {α : Type} (cs : List α) (j : Nat) :
    cs = [] ∨ ∃ b, cs[branch cs.length j]? = some b := by
  cases cs with
  | nil => exact .inl rfl
  | cons x xs => exact .inr ⟨_,List.getElem?_eq_getElem (by simp only [branch,List.length_cons]; omega)⟩

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}


variable {sig : IR.Sig} {l rest : List Task} {why : Stop}

def Inside (D : Schema) (sig : IR.Sig) (s : State) (l : List Task) (ns : Bank) :=
  ∃ Γ, Valid D s ns Γ ∧ Code D sig Γ l

theorem resume {result} (post : Post D s ns Δ result) (eq : result = .ok t)
    (code : Code D sig Δ rest) :
    ∃ bs, Growth s.heap ns t.heap bs ∧ Inside D sig t rest bs := by
  subst result
  obtain ⟨bs,g,a⟩ := post
  exact ⟨bs,g,Δ,a,code⟩

theorem Inside.step (calls : Contract D c.invoke) (empty : c.plan.sites = [])
    (inv : Inside D sig s l ns) (one : Step c s l t rest) :
    ∃ bs, Growth s.heap ns t.heap bs ∧ Inside D sig t rest bs := by
  obtain ⟨Γ,a,code⟩ := inv
  cases one with
  | set ok =>
    cases code with
    | set fresh rule next => exact resume (rule.safe fresh a empty) ok next
  | direct ok =>
    cases code with
    | direct route bind next => exact resume (call_safe calls empty a (route.directInput a) bind) ok next
  | indirect get ok =>
    cases code with
    | ptr route bind next =>
      obtain ⟨_,eq,input⟩ := route.request a
      rw [get] at eq; cases eq
      exact resume (call_safe calls empty a input bind) ok next
  | join =>
    cases code with
    | join typed keep bind next =>
      exact ⟨ns,by rw [(assign_eq _ _ _).1]; exact .refl a.world,_,bind.assign (a.restrict keep) (operands typed a),next⟩
  | choose hit =>
    cases code with
    | choose pick narrow arms =>
      have openRow := narrow _ (List.getElem?_eq_some_iff.mp hit).choose
      exact ⟨ns,by rename_i w _ _ _ _ _; cases w <;> exact .refl a.world,_,
        openRow.enter a _,arms _ _ _ hit⟩
  | endCase hit =>
    cases code with
    | branch pick narrow arms =>
      have openRow := narrow _ (List.getElem?_eq_some_iff.mp hit).choose
      exact ⟨ns,by rename_i w _ _; cases w <;> exact .refl a.world,_,
        openRow.enter a _,arms _ _ hit⟩

theorem Inside.stop (calls : Contract D c.invoke) (empty : c.plan.sites = [])
    (inv : Inside D sig s l ns) (stop : Stops c s l why) : Workers.Allowed why := by
  obtain ⟨Γ,a,code⟩ := inv
  cases stop with
  | empty | emptyLast => exact trap_allowed _
  | set fail =>
    cases code with
    | set fresh rule =>
      have post := rule.safe fresh a empty
      rw [fail] at post; exact post
  | direct fail =>
    cases code with
    | direct route bind =>
      have post := call_safe (root := none) calls empty a (route.directInput a) bind
      rw [fail] at post; exact post
  | header fail =>
    cases code with
    | ptr route =>
      obtain ⟨_,eq,_⟩ := route.request a
      rw [fail] at eq; contradiction
  | tail fail =>
    cases code with
    | indirect route =>
      obtain ⟨_,eq,_⟩ := route.request a
      rw [fail] at eq; contradiction
  | @indirect ds r args l req _ get fail =>
    cases code with
    | ptr route bind =>
      obtain ⟨_,eq,input⟩ := route.request a
      rw [get] at eq; cases eq
      have post := call_safe (root := some r) calls empty a input bind
      rw [fail] at post; exact post

def Output (D : Schema) (sig : IR.Sig) (h : Heap) (ns : Bank) : Exit → Prop
  | .give ys => Values D h.start ns sig.result ys
  | .again ys => sig.role ≠ .closure ∧ Values D h.start ns sig.args ys
  | .tail req => Input D h ns req sig.result

theorem Inside.finish {last out} (inv : Inside D sig s [.last last] ns)
    (fin : Finish s last out) : Output D sig s.heap ns out := by
  obtain ⟨Γ,a,code⟩ := inv
  cases fin with
  | give => cases code with | give typed => exact operands typed a
  | again => cases code with | again plain typed => exact ⟨plain,operands typed a⟩
  | tail => cases code with | tail route => exact route.directInput a
  | indirect get =>
    cases code with
    | indirect route =>
      obtain ⟨_,eq,input⟩ := route.request a
      rw [get] at eq; cases eq; exact input

theorem Inside.steps (calls : Contract D c.invoke) (empty : c.plan.sites = [])
    (inv : Inside D sig s l ns) (steps : Steps c s l t rest) :
    ∃ bs, Growth s.heap ns t.heap bs ∧ Inside D sig t rest bs := by
  induction steps generalizing ns with
  | nil => exact ⟨_,.refl inv.choose_spec.1.world,inv⟩
  | cons one _ ih =>
    obtain ⟨_,g,next⟩ := inv.step calls empty one
    obtain ⟨_,f,done⟩ := ih next
    exact ⟨_,g.trans f,done⟩

theorem borrow_safe {f : Body} (calls : Contract D c.invoke) (empty : c.plan.sites = [])
    (start : Valid D s ns Γ) (code : Code D sig Γ (tasks (f.code,f.last))) :
    (∀ why, Fails c f s why → Workers.Allowed why) ∧
    ∀ t out, Run c f s t out → ∃ bs, Growth s.heap ns t.heap bs ∧ Output D sig t.heap bs out := by
  have inv : Inside D sig s (tasks (f.code,f.last)) ns := ⟨_,start,code⟩
  constructor
  · rintro why ⟨t,l,steps,stop⟩
    obtain ⟨_,_,next⟩ := inv.steps calls empty steps
    exact next.stop calls empty stop
  rintro t out ⟨e,steps,fin⟩
  obtain ⟨_,g,next⟩ := inv.steps calls empty steps
  exact ⟨_,g,next.finish fin⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
