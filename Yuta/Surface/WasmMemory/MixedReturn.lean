import Yuta.Surface.WasmMemory.PaintStep
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

theorem claimedValues (vsok : Values D h.start ns ks vs) :
    Values D h.start (ns.map claim) ks vs := by
  induction vsok with
  | nil => exact .nil
  | cons hd _ ih =>
    refine .cons ⟨hd.1.claimed,hd.2.1,?_⟩ ih
    intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact hd.2.2 y my

theorem mark_input {a : Marks} (given : Values D h.start ns (a.map Prod.fst) vs) :
    Paired (Meaning D ns h) a vs := by
  induction a generalizing vs with
  | nil => cases given; exact .nil
  | cons p a ih =>
    cases given with
    | cons hd tl =>
      refine .cons ?_ (ih tl)
      unfold Meaning
      split
      · exact hd
      · exact paint hd

theorem mark_output (given : Paired (Meaning D ns h) (loose ks) vs) (world : World h bs)
    (sub : ns ⊆ bs) : Paired (Missing D h.start bs) ks vs := by
  induction ks generalizing vs with
  | nil => cases given; exact .nil
  | cons k ks ih =>
    cases given with
    | cons hd tl =>
      have val : Painted D ns h k _ := hd
      exact .cons (val.2 h bs ⟨rfl,fun _ a => a⟩ world sub).1 (ih tl)

theorem result {sig : Pool.Signature} {ss spent}
    (table : m.w.CheckedFor m.env) (route : m.w.Forward m.env) (valid : m.p.Valid m.w.abi)
    (boundary : m.w.FromBorrow i h vs sig m.w.dataLayout (m.env i) ns ss)
    (tuple : Tuple (layout m.w.defs) h.start ns (sig.args.map erased) vs spent)
    (old : Old h spent)
    (decl : Projected m.D m.w.defs) (hit : m.D.signatures[i]? = some f)
    (closed : complete m.D m.keys = true) (refs : ReferenceTable m)
    (fixed : ∀ x ∈ ns, x.ptr < h.entry ∨ x.privateCell = false)
    (small : Small m.D h.start)
    (given : Values m.D h.start ns f.args vs)
    (ev : Workers.Eval m.w m.p (.enter i h vs) out) :
    Borrow.Answer m.D h (ns.map publish) f.result out := by
  have entry : m.w.Input i h vs sig ns spent [] :=
    ⟨boundary.decl,boundary.good,boundary.sizes,boundary.small,
      by simpa using boundary.backed,tuple,old.linear⟩
  have reads := Workers.forward table route valid boundary.publicCells ev
    (show Workers.Sources m.w m.p m.env ss (.enter i h vs) from
      ⟨boundary.locals,sig,ns,spent,[],entry,boundary.shared⟩)
  have ans := Workers.sound_shared table valid ev boundary.publicCells reads
    sig ns spent [] entry boundary.shared
  change Workers.ReturnedTo m.w h ns spent [] sig.result out at ans
  rw [(refs i f sig hit boundary.decl).1] at ans
  cases out with
  | error => exact ans
  | ok pair =>
    obtain ⟨u,ys⟩ := pair
    apply resume_worker decl old ans
    intro bs gained flow back vals ex
    have keep : Fixed ns h ns [] := ⟨boundary.backed.unique,fixed,by simp⟩
    have vals' := traced table valid closed refs boundary.publicCells ev reads
      (base := ns) (f := f) ⟨hit,small,mark_input (by simpa [modes,List.map_map,Function.comp_def] using given),
        _,_,_,_,entry,boundary.shared,keep⟩ u ys rfl
    exact mark_output vals' ⟨flow.good,back⟩ fun x mem => flow.old x mem (fixed x mem)

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
