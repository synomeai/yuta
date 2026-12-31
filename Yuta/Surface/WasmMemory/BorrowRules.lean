import Yuta.Surface.WasmMemory.BorrowSet

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow

-- A closure body receives the captures of the exact selected function.
def Input (D : Schema) (h : Heap) (ns : Bank) (req : Request) (output : List IR.Kind) :=
  ∃ f, D.signatures[req.id]? = some f ∧ f.result = output ∧
    Values D h.start ns f.args req.args ∧
    (f.role = .closure → ∃ v vs, req.args = v::vs ∧ Payload D h.start ns v f.captures)

-- A call may stop for an allowed reason. A successful call extends the
-- caller's bank and returns values typed in the extended bank.
def Answer (D : Schema) (h : Heap) (ns : Bank) (ks : List IR.Kind) :
    Workers.Outcome → Prop
  | .error why => Workers.Allowed why
  | .ok (t,ys) => ∃ bs, Growth h ns t bs ∧ Values D t.start bs ks ys

def Contract (D : Schema) (invoke : Invoke) :=
  ∀ h ns req output, World h ns → Small D h.start → Input D h ns req output →
    Answer D h ns output (invoke h req)

variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}

theorem Answer.prepend {out} (g : Growth h ns u bs) (ans : Answer D u bs ks out) :
    Answer D h ns ks out := by
  cases out with
  | error => exact ans
  | ok pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,a,b⟩ := ans
    exact ⟨_,g.trans a,b⟩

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
