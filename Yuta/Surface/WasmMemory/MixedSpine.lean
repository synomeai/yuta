import Yuta.Surface.WasmMemory.MixedEval
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

-- A second ledger records just the constructors on the return path.
inductive Spine : Bank → Nat → Prop where
  | nil : Spine [] 0
  | cons {cs q p g} (rest : Spine cs q) (lt : q < modulus) :
    Spine (freshCell p g [1,0,q]::cs) p

def Built (h : Heap) (v : Nat) :=
  ∃ cs, Backed h cs ∧ Spine cs v ∧ v < modulus

theorem push {q p : Nat} {g : Grow} (good : Good h) (prev : Built h q)
    (made : make h true [1,0,q] g = .ok t p) : Built t p := by
  obtain ⟨cs,back,tree,lt⟩ := prev
  have done := make_safe (xs := [1,0,q]) good (by simp) (by change 3 < limit; decide) true g
  rw [made] at done
  have fresh := done.1
  have pos : 0 < t.width p := by rw [fresh.2.1.1.2.1]; simp
  exact ⟨_,back.make good made done,.cons tree lt,
    Nat.lt_trans (fresh.1.range pos).2 (by decide)⟩

theorem gaps {key page : String} {cs : Bank}
    (shape : D.shapes.lookup key = some [[],[.data page false,.data key true]])
    {rows} (pages : D.shapes.lookup page = some rows) (blank : rows[0]? = some [])
    (world : World h ns) (back : Backed h cs) (tree : Spine cs n) :
    Gaps D h.start ns (.data key true) n := by
  induction tree with
  | nil =>
    exact .owned (fun x m eq => False.elim (by
      have low := lower world.good world.back m
      have pos := world.good.start
      omega))
  | @cons cs q p g rest lt ih =>
    have prev : Backed h cs := ⟨(List.nodup_cons.mp back.unique).2,
      fun x m => back.valid _ (List.mem_cons_of_mem _ m)⟩
    have child := ih prev
    have live := back.valid _ List.mem_cons_self
    refine .owned ?_
    intro x m eq tag ws rs row data decl hit i kind w atKind atWord
    have same := world.back.valid _ m
    have head := same.words 0 tag (by rw [data]; rfl)
    rw [eq] at head
    have one := live.words 0 (word 1) rfl
    change h.mem (addr p 0) = word 1 at one
    have e := head.symm.trans one
    rw [e] at hit
    rw [shape] at decl
    cases decl
    change some [IR.Kind.data page false,IR.Kind.data key true] = some row at hit
    cases hit
    have val := same.words (i+1) w (by rw [data]; exact atWord)
    rw [eq] at val
    match i with
    | 0 =>
      cases atKind
      have zero := live.words 1 (word 0) rfl
      have e := val.symm.trans zero
      rw [e]
      exact .erased rfl (.imm world.good.start pages blank)
    | 1 =>
      cases atKind
      have last := live.words 2 (word q) rfl
      have e := val.symm.trans last
      rw [e]
      simpa only [word,Nat.mod_eq_of_lt lt] using child
    | _+2 => simp at atKind

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
