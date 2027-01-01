import Yuta.Surface_WasmMemory_Workers
import Yuta.Surface_WasmMemory_Captures

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi

namespace UnpackTable
variable (p : UnpackTable)

def init (h : Heap) (q : Request) : State := assign {heap := h} [0,1] q.args
def context (info : IR.Info) : Context := ⟨info,⟨[]⟩,Workers.unused,{}⟩

-- The operational witness contains an actual run at the selected slot.
def Executes (h : Heap) (q : Request) (out : Heap × List Value) :=
  q.indirect = true ∧ ∃ f info t, p.bodies[q.id]? = some f ∧ p.infos[q.id]? = some info ∧
    info.unpack = true ∧ Run (context info) f (init h q) t (.give out.2) ∧ t.heap = out.1

def Failed (h : Heap) (q : Request) (why : Stop) :=
  q.indirect = true ∧ ∃ f info, p.bodies[q.id]? = some f ∧ p.infos[q.id]? = some info ∧
    info.unpack = true ∧ Fails (context info) f (init h q) why

noncomputable def invoke : Invoke := by
  classical
  exact fun h q =>
    if bad : ∃ why, p.Failed h q why then .error bad.choose
    else if ok : ∃ out, p.Executes h q out then .ok ok.choose else .error .unsupported

theorem success {h q out} (e : p.invoke h q = .ok out) : p.Executes h q out := by
  unfold invoke at e
  split at e <;> try contradiction
  split at e
  · next ok => cases e; exact ok.choose_spec
  · contradiction

theorem direct (h : Heap) (i : Nat) (vs : List Value) :
    p.invoke h ⟨i,vs,false⟩ = .error .unsupported := by
  unfold invoke
  split
  · next bad => obtain ⟨_,h,_⟩ := bad; contradiction
  split
  · next ok => obtain ⟨_,h,_⟩ := ok; contradiction
  · rfl

theorem dispatch : Dispatch p.bodies p.infos p.invoke := by
  intro h q u out _ ok
  obtain ⟨_,f,info,t,a,b,flag,run,eq⟩ := p.success ok
  exact ⟨f,info,_,_,t,a,b,flag,(assign_eq _ _ _).1,eq,run⟩

theorem unique {c : Context} {s t u : State} {f : Body} {i ys vs ws}
    (pr : Projections i f.code ys) (last : f.last = .give ys)
    (a : Run c f s t (.give vs))
    (b : Run c f s u (.give ws)) : t = u ∧ vs = ws := by
  obtain ⟨e,a,fa⟩ := a
  obtain ⟨d,b,fb⟩ := b
  rw [last] at a b
  obtain ⟨rfl,rfl⟩ := (pr.prefix a b).2 _ rfl
  cases fa; cases fb; exact ⟨rfl,rfl⟩

variable {p} {abi : Targets} {j : Word} {n : Nat}

theorem Valid.project (valid : p.Valid abi) (hit : (j,n) ∈ abi.unpack)
    (h : Heap) (x : Cell) (ws : List Word) (arg : Value)
    (g : Good h) (live : Resides h x) (data : x.data = j::ws) (len : ws.length = n) :
    let q : Request := ⟨j.val % limit,[x.ref,arg],true⟩
    p.invoke h q = .ok (h,unpackValues h ws) ∧
    ∀ f info v, p.bodies[q.id]? = some f → p.infos[q.id]? = some info →
      ¬ Fails (context info) f (init h q) (.violation v) := by
  intro q
  obtain ⟨f,info,lt,a,b,flag,scope,size⟩ := valid.index j n hit
  have eq : q.id = j.val := Nat.mod_eq_of_lt lt
  rw [← eq] at a b
  have check := valid.check _ _ _ a b flag
  have ref : Ref (view (init h q)) 0 x := ⟨rfl,rfl⟩
  have width : x.width = info.sig.captures.length+1 := by simp [Cell.width,data,len,size]
  obtain ⟨t,run,heap⟩ := unpack_run (c := context info) check scope g live ref width
  rw [data] at run
  have ex : ∃ out, p.Executes h q out :=
    ⟨(h,unpackValues h ws),rfl,f,info,t,a,b,flag,run,heap⟩
  obtain ⟨_,_,ys,last,pr⟩ := projections check
  have none : ¬ ∃ why, p.Failed h q why := by
    rintro ⟨why,_,_,_,af,bi,_,fail⟩
    rw [a] at af; rw [b] at bi; cases af; cases bi
    obtain ⟨z,k,steps,stop⟩ := fail
    obtain ⟨e,path,_⟩ := run
    rw [last] at steps path
    exact (pr.prefix path steps).1 _ stop
  constructor
  · have total : p.invoke h q = .ok ex.choose := by simp only [invoke,dite_eq_right none,dite_eq_left ex]
    generalize ex.choose = out at total
    obtain ⟨u,vs⟩ := out
    obtain ⟨_,_,_,_,af,bi,_,other,outHeap⟩ := p.success total
    rw [a] at af; rw [b] at bi; cases af; cases bi
    obtain ⟨rfl,equal⟩ := unique pr last other run
    exact total.trans (congrArg Except.ok (Prod.ext (outHeap.symm.trans heap) equal))
  · intro f' info' v af bi
    rw [a] at af; rw [b] at bi; cases af; cases bi
    exact fun fail => none ⟨_,rfl,f,info,a,b,flag,fail⟩

def interface (abi : Targets) : Interface :=
  ⟨⟨fun _ _ => [],fun _ _ => [],fun _ _ _ => False⟩,
    [],fun _ ns q => q.indirect = false ∨ ∃ x ∈ ns, ∃ j ws arg, x.data = j::ws ∧
      (j,ws.length) ∈ abi.unpack ∧ q = ⟨j.val % limit,[x.ref,arg],true⟩,
    fun _ _ _ _ _ _ => False⟩

theorem Valid.calls (valid : p.Valid abi) (defs : Pool.Shapes) :
    Calls (layout defs) abi (interface abi) p.invoke := by
  have same := table_unpack valid.check p.dispatch
  have eq : ∀ {h q t ys}, p.invoke h q = .ok (t,ys) → t = h :=
    fun e => same _ _ _ _ (p.success e).1 e
  constructor
  · constructor
    · constructor
      · intro h q t ys g e; cases eq e; exact ⟨g,.refl _⟩
      · intros; simp [interface]
      · intro h q t ys r k _ e live _; cases eq e; exact ⟨live,rfl,fun _ _ => rfl⟩
    · exact same
    · intro h q t ys e; rw [eq e]
    · intro h ns q v g back dom e
      rcases dom with no | ⟨x,m,j,ws,arg,data,hit,rfl⟩
      · cases q with
        | mk i vs ind =>
          change ind = false at no; subst ind
          rw [direct] at e; cases e
      · rw [(valid.project hit h x ws arg g (back.valid _ m) data rfl).1] at e
        contradiction
    · intro h ns q t ys _ _ _ no e; have := (p.success e).1; rw [no] at this; contradiction
  · intro i args result _
    refine ⟨fun _ _ _ _ _ _ => .inl rfl,?_⟩
    intro h ns vs spent t ys bs _ _ _ _ _ _ e
    rw [direct] at e; cases e
  · intro j n hit
    refine ⟨fun ns x ws arg m d l _ => .inr ⟨x,m,j,ws,arg,d,by rwa [l],rfl⟩,?_⟩
    intro h x ws arg t ys g live data len e
    rw [(valid.project hit h x ws arg g live data len).1] at e
    cases e; rfl

end UnpackTable
end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
