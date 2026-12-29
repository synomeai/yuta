import Yuta.Surface.WasmMemory.Routing
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns ss xs : Bank}
    {u z : View} {r v d : Nat} {k : Kind} {c : Context} {api : Interface} {tail : List Task}
variable {x : Cell} {j w : Word} {info : IR.Info} {fs : Option (List (Nat × Nat))}

structure Projection (api : Interface) (invoke : Invoke) (j : Word) : Prop where
  domain : ∀ ns x w arg, x ∈ ns → x.data = [j,w] →
    api.accepts ns ⟨j.val % limit,[x.ref,arg],true⟩
  reply : ∀ h x w arg t ys, Resides h x → x.data = [j,w] →
    invoke h ⟨j.val % limit,[x.ref,arg],true⟩ = .ok (t,ys) →
    ys = [(w.val,h.epoch w.val)]

theorem ptr_domain {op : Operand}
    (abi : Projection api c.invoke j) (loc : Local D u ns rs r (.clo j k))
    (nd : (ns.map Cell.ptr).Nodup) :
    ∀ x ∈ ns, Ref u r x → ∀ i data, x.data = i::data → api.accepts ns (ptrReq u r [op] i) := by
  obtain ⟨ss,xs,b,obj,_,_⟩ := loc
  generalize e : u.val r = q at obj
  cases obj with
  | @clo y _ w _ _ _ words =>
    intro x m ref i data h
    have eq := bank_unique nd m (b.present (by simp)) (ref.1.trans e)
    subst y
    rw [words] at h
    cases h
    have ok := abi.domain ns x w (arg u op) m words
    simpa only [ptrReq,List.map_cons,List.map_nil,arg,Cell.ref,ref.1,ref.2] using ok

theorem ptr_step {op : Operand} {ys : List Value}
    (abi : Projection api c.invoke j) (calls : Calls api c.invoke)
    (fresh : FreshName rs d) (ne : r ≠ d) (hit : widths c.plan d r = [2])
    (loc : Local D (view s) ns rs r (.clo j k)) (g : Good s.heap) (b : Backed s.heap ns)
    (step : Step c s (.ins (.callPtr [d] (.var r) [op])::tail) t l) :
    l = tail ∧ Local D (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.callPtr [d] (.var r) [op])::tail))
      rs d k := by
  obtain ⟨ss,xs,stock,obj,cur,_⟩ := loc
  generalize eq : (view s).val r = p at obj
  cases obj with
  | @clo x _ w _ children _ data own child =>
    have live := b.valid x (stock.present (by simp))
    have ref : Ref (view s) r x := ⟨eq.symm,cur.1 x children rfl⟩
    have rd := header_read g live ref data
    have ptr : s.val r = x.ptr := eq
    have gen : s.gen r = x.gen := ref.2.symm
    cases step with
    | indirect get ok =>
      simp only [request,rd] at get
      cases get
      unfold call at ok
      split at ok <;> try contradiction
      next h out e =>
        have same := calls.unpack _ _ _ _ rfl e
        subst h
        have values := abi.reply _ _ _ (eval s op) _ out live data (by
          simpa only [Cell.ref,eval,List.map_cons,List.map_nil,ptr,gen] using e)
        subst out
        have clean : r ∉ [d] := by simp [ne]
        simp only [release,assign_other clean,(assign_eq _ _ _).1,barrier,callPtr,hit,
          reclaim,ptr] at ok
        by_cases old : x.ptr < s.heap.entry
        · simp only [old,↓reduceIte,next] at ok
          cases ok
          simp only [update,eq,show ¬ (view s).entry ≤ x.ptr from Nat.not_le_of_lt old,↓reduceIte]
          have res := from_field stock.forget child b fresh
          obtain ⟨ss',xs',st,v,cur',lt⟩ := res
          exact ⟨trivial,ss',xs',st.keep rfl rfl (fun _ _ _ => ⟨rfl,rfl⟩),v,cur',lt⟩
        · have young : (view s).entry ≤ x.ptr := Nat.le_of_not_lt old
          simp only [old,↓reduceIte] at ok
          cases parkEq : park s.heap x.ptr 2 with
          | trap | violation => rw [parkEq] at ok; contradiction
          | ok h q =>
            rw [parkEq] at ok
            cases ok
            obtain ⟨_,_,rfl,rfl⟩ := park_inv parkEq
            simp only [update,eq,young,↓reduceIte]
            have res := from_field (stock.drop b.unique own young) child
              (b.filter (fun z => z.ptr != x.ptr)) fresh
            obtain ⟨ss',xs',st,v,cur',lt⟩ := res
            exact ⟨trivial,ss',xs',st.keep rfl rfl (fun _ _ _ => ⟨rfl,rfl⟩),v,cur',lt⟩

end Surface.Wasm.Memory.Path.LinearIR
