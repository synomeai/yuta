import Yuta.Surface_WasmMemory_BorrowGraph

open Yuta (Paired)

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
variable {D : Schema} {h t u : Heap} {ns bs cs : Bank} {k : IR.Kind}
  {x : Cell} {v : Value} {j : Word} {ws : List Word} {s : State} {r i : Nat}
  {ks : List IR.Kind} {vs : List Value}

structure World (h : Heap) (ns : Bank) : Prop where
  good : Good h
  back : Backed h ns

structure Growth (h : Heap) (ns : Bank) (t : Heap) (bs : Bank) : Prop extends World t bs where
  frame : Frame h t
  start : t.start = h.start
  sizes : t.sizes = h.sizes
  sub : ns ⊆ bs

theorem Growth.refl (w : World h ns) : Growth h ns h ns :=
  ⟨w,.refl _,rfl,rfl,List.Subset.refl _⟩

theorem Growth.trans (a : Growth h ns t bs) (b : Growth t bs u cs) : Growth h ns u cs :=
  ⟨b.toWorld,a.frame.trans b.frame,b.start.trans a.start,b.sizes.trans a.sizes,a.sub.trans b.sub⟩

theorem Growth.immutable (a : Growth h ns t bs) (back : Backed h ns) (m : x ∈ ns) :
    Live t x.ptr x.width ∧ t.epoch x.ptr = h.epoch x.ptr ∧
    ∀ i < x.width, t.mem (addr x.ptr i) = h.mem (addr x.ptr i) := by
  have after := a.back.valid _ (a.sub m)
  have before := back.valid _ m
  refine ⟨after.live,after.gen.symm.trans before.gen,?_⟩
  intro i lt
  have get := List.getElem?_eq_getElem (show i < x.data.length from lt)
  exact (after.words _ _ get).trans (before.words _ _ get).symm

theorem Typed.grow (g : Typed D h.start ns k v) (a : Growth h ns t bs) :
    Typed D t.start bs k v := by
  rw [← a.start] at g
  exact g.weaken a.sub a.good a.back

abbrev Values (D : Schema) (start : Nat) (ns : Bank) := Paired (Typed D start ns)

def encode (vs : List Value) := vs.map (fun v => word v.1)

theorem _root_.Yuta.Paired.encodeAt {α} {R : α → Value → Prop} {as a}
    (pairs : Paired R as vs) (slot : as[i]? = some a) :
    ∃ v, (encode vs)[i]? = some (word v.1) ∧ R a v := by
  obtain ⟨v,read,rel⟩ := pairs.atIndex slot
  exact ⟨v,by simp [encode,read],rel⟩

theorem Values.edges {start} (g : Values D start ns ks vs) :
    Edges D start ns ks (encode vs) := by
  constructor
  · exact (List.length_map _).trans g.size.symm
  intro i kind w slot read
  obtain ⟨v,get,typed⟩ := g.encodeAt slot
  rw [get] at read
  cases read
  simpa only [word,Nat.mod_eq_of_lt typed.2.1] using typed.1

theorem Edges.grow (g : Edges D h.start ns ks ws) (a : Growth h ns t bs) :
    Edges D t.start bs ks ws := by
  rw [a.start]
  exact ⟨g.1,fun i k w l m => (g.2 i k w l m).weaken a.sub⟩

-- Both allocation paths in Wasm.exp. No direct-reuse slot.
theorem construct {n : Nat} {eligible : Bool} {grow : Grow}
    (world : World h ns) (head : Header D k n ks)
    (small : n < modulus) (fields : Values D h.start ns ks vs)
    (size : vs.length+1 < limit) :
    let xs := n :: vs.map Prod.fst
    match make h eligible xs grow with
    | .trap u => u.mem = h.mem
    | .violation _ => False
    | .ok t p => ∃ y, Growth h ns t (y::ns) ∧ Typed D t.start (y::ns) k (p,t.epoch p) ∧
        y.ptr = p ∧ y.data = word n :: encode vs ∧ UnchangedOff h t p xs.length ∧
        t.start ≤ p ∧ p + 8*xs.length ≤ t.top := by
  intro xs
  have made := make_safe (xs := xs) world.good (by simp [xs]) (by simpa [xs] using size) eligible grow
  cases e : make h eligible xs grow <;> rw [e] at made
  · rename_i t p
    let y := freshCell p (t.epoch p) xs
    obtain ⟨good,frame⟩ := make_frame world.good e
    obtain ⟨sizes,start⟩ := make_layout e
    have back := world.back.make world.good e made
    have growth : Growth h ns t (y::ns) :=
      ⟨⟨good,back⟩,frame,start,sizes,fun _ m => List.mem_cons_of_mem _ m⟩
    have live := made.1.2.1.1
    have pos : 0 < t.width p := by rw [live.2.1]; exact live.1
    have edges := fields.edges.grow growth
    have stored : y.data = word n :: encode vs := by simp [y,freshCell,xs,encode,Function.comp_def]
    have htag : Header D k (word n).val ks := by simpa [word,Nat.mod_eq_of_lt small]
    have fit := good.fit _ pos
    rw [live.2.1] at fit
    refine ⟨y,growth,⟨.node List.mem_cons_self stored htag edges.1 edges.2,
      Nat.lt_trans (good.range pos).2 (by decide),?_⟩,rfl,stored,made.2.1,
      Nat.le_trans good.table fit.1,fit.2.1⟩
    intro z m eq _
    exact (back.valid _ m).gen.trans (congrArg t.epoch eq)
  · exact made.1
  · exact made

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
