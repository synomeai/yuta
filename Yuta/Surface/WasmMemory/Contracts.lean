import Yuta.Surface.WasmMemory.Moving

namespace Surface.Wasm.Memory.Path.LinearIR

-- Returned ownership can use the transferred addresses (including reuse)
-- and fresh addresses. Every other live record stays in the caller's bank.
structure Exchange (h : Heap) (ns spent bs gained : Bank) : Prop where
  kept : ∀ x ∈ ns, (x ∉ spent ∨ x.ptr < h.entry) → x ∈ bs
  provenance : ∀ x ∈ gained, x ∈ spent ∨ h.top ≤ x.ptr ∨ h.epoch x.ptr < x.gen
  linear : Linear h.entry gained

structure Direct (D : Layout) (api : Interface) (invoke : Invoke)
    (id : Nat) (args result : List Kind) : Prop where
  domain : ∀ {h ns vs spent}, Good h → Backed h ns → api.required ⊆ h.sizes →
    BoundedConstants D.defs h.start → Tuple D h.start ns args vs spent → Linear h.entry spent →
    api.accepts h ns ⟨id,vs,false⟩
  reply : ∀ {h ns vs spent t ys bs}, Good h → Backed h ns →
    api.required ⊆ h.sizes → BoundedConstants D.defs h.start →
    Tuple D h.start ns args vs spent → Linear h.entry spent →
    invoke h ⟨id,vs,false⟩ = .ok (t,ys) →
    Backed t bs → api.post h ns ⟨id,vs,false⟩ t ys bs →
    t.start = h.start ∧ ∃ gained,
      Tuple D t.start bs result ys gained ∧ Exchange h ns spent bs gained

structure Captures (api : Interface) (invoke : Invoke) (j : Word) (n : Nat) : Prop where
  domain : ∀ ns x ws arg, x ∈ ns → x.data = j::ws → ws.length = n →
    ∀ h, api.accepts h ns ⟨j.val % limit,[x.ref,arg],true⟩
  reply : ∀ h x ws arg t ys, Good h → Resides h x → x.data = j::ws → ws.length = n →
    invoke h ⟨j.val % limit,[x.ref,arg],true⟩ = .ok (t,ys) →
    ys = ws.map fun w => (w.val,h.epoch w.val)

structure Calls (D : Layout) (abi : Targets) (api : Interface) (invoke : Invoke)
    : Prop extends CallEffects api invoke where
  direct : ∀ id args result, (id,args,result) ∈ abi.direct → Direct D api invoke id args result
  unpacked : ∀ j n, (j,n) ∈ abi.unpack → Captures api invoke j n

theorem Calls.empty {D : Layout} {api : Interface} {invoke : Invoke}
    (effects : CallEffects api invoke) : Calls D {} api invoke :=
  ⟨effects,by simp,by simp⟩

variable {D : Layout} {u : View} {ns : Bank} {r : Nat} {k : Kind} {rs : List (Nat × Pool.Root)}

theorem Tuple.present {start : Nat} {ks vs xs} (t : Tuple D start ns ks vs xs) : xs ⊆ ns := by
  induction t with
  | nil => simp
  | cons hd _ ih =>
    exact List.append_subset.mpr ⟨hd.present,ih⟩

theorem Exchange.frame {h t : Heap} {spent bs gained rest : Bank}
    (e : Exchange h ns spent bs gained) (good : Good h) (before : Backed h ns)
    (after : Backed t bs) (inc : gained ⊆ bs) (sub : rest ⊆ ns)
    (lin : Linear h.entry (spent ++ rest)) :
    rest ⊆ bs ∧ Linear h.entry (gained ++ rest) := by
  obtain ⟨_,right,sep⟩ := List.pairwise_append.mp lin
  have keep : rest ⊆ bs := by
    intro x m
    apply e.kept x (sub m)
    by_cases f : x ∈ spent
    · exact .inr ((sep x f x m).resolve_left (by simp))
    · exact .inl f
  refine ⟨keep,List.pairwise_append.mpr ⟨e.linear,right,?_⟩⟩
  intro x mx y my
  by_cases eq : x.ptr = y.ptr
  · have same := bank_unique after.unique (inc mx) (keep my) eq
    subst x
    have resident := before.valid y (sub my)
    rcases e.provenance y mx with old | fresh | newer
    · exact sep y old y my
    · obtain ⟨pos,width,_⟩ := resident.live
      have fit := (good.fit y.ptr (by omega)).2.1
      omega
    · rw [resident.gen] at newer; omega
  · exact .inl eq

end Surface.Wasm.Memory.Path.LinearIR
