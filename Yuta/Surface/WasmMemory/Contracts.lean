import Yuta.Surface.WasmMemory.Projecting

namespace Surface.Wasm.Memory.Path.LinearIR

-- An argument or result owns exactly xs. Its shared graph is backed separately.
def Datum (D : Layout) (start : Nat) (ns : Bank) (k : Kind) (v : Value) (xs : Bank) :=
  ∃ ss, ss ⊆ ns ∧ (∀ x ∈ ss, x.privateCell = false) ∧ xs ⊆ ns ∧
    ValueAt D start ss k v.1 xs ∧ CurrentAt ss xs v.1 v.2 ∧ v.1 < modulus

inductive Tuple (D : Layout) (start : Nat) (ns : Bank) :
    List Kind → List Value → Bank → Prop where
  | nil : Tuple D start ns [] [] []
  | cons {k v xs ks vs ys} (head : Datum D start ns k v xs)
      (tail : Tuple D start ns ks vs ys) :
      Tuple D start ns (k::ks) (v::vs) (xs ++ ys)

structure Targets where
  direct : List (Nat × List Kind × List Kind) := []
  unpack : List (Word × Nat) := []

-- Returned ownership can use the transferred addresses (including reuse)
-- and fresh addresses. Every other live record stays in the caller's bank.
structure Exchange (h : Heap) (ns spent bs gained : Bank) : Prop where
  kept : ∀ x ∈ ns, (x ∉ spent ∨ x.ptr < h.entry) → x ∈ bs
  provenance : ∀ x ∈ gained, x ∈ spent ∨ h.top ≤ x.ptr ∨ h.epoch x.ptr < x.gen
  linear : Linear h.entry gained

structure Direct (D : Layout) (api : Interface) (invoke : Invoke)
    (id : Nat) (args result : List Kind) : Prop where
  domain : ∀ {start ns vs spent}, Tuple D start ns args vs spent →
    api.accepts ns ⟨id,vs,false⟩
  reply : ∀ {h ns vs spent t ys}, Good h → Backed h ns →
    Tuple D h.start ns args vs spent → Linear h.entry spent →
    invoke h ⟨id,vs,false⟩ = .ok (t,ys) →
    t.start = h.start ∧ ∃ gained,
      Tuple D t.start (api.result ns ⟨id,vs,false⟩ ys) result ys gained ∧
      Exchange h ns spent (api.result ns ⟨id,vs,false⟩ ys) gained

structure Captures (api : Interface) (invoke : Invoke) (j : Word) (n : Nat) : Prop where
  domain : ∀ ns x ws arg, x ∈ ns → x.data = j::ws → ws.length = n →
    api.accepts ns ⟨j.val % limit,[x.ref,arg],true⟩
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

theorem Local.datum (loc : Local D u ns rs r k) :
    ∃ xs, Tuple D u.start ns [k] [(u.val r,u.gen r)] xs := by
  obtain ⟨ss,xs,b,v,cur,lt⟩ := loc
  exact ⟨xs ++ [],.cons ⟨ss,b.shared,b.publicCells,b.present,v,cur,lt⟩ .nil⟩

theorem Tuple.present {start : Nat} {ks vs xs} (t : Tuple D start ns ks vs xs) : xs ⊆ ns := by
  induction t with
  | nil => simp
  | cons hd _ ih =>
    obtain ⟨_,_,_,m,_⟩ := hd
    exact List.append_subset.mpr ⟨m,ih⟩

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
