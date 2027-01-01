import Yuta.Surface_WasmMemory_PaintStep

open Yuta (Paired)
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

-- Reattach the caller's ghost flags. No address, epoch or word changes.
def originalFlag (ns : Bank) (x : Cell) := ns.any fun y => y.ptr == x.ptr && y.privateCell

abbrev restoreFlag (ns : Bank) := withFlag (originalFlag ns)

theorem flag_old {x : Cell} (back : Backed h ns) (m : x ∈ ns) :
    restoreFlag ns (publish x) = x := by
  have flag : (ns.any fun y => y.ptr == x.ptr && y.privateCell) = x.privateCell := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨y,my,e,p⟩; rwa [bank_unique back.unique m my e.symm]
    · exact fun p => ⟨x,m,rfl,p⟩
  simp [restoreFlag,publish,withFlag,originalFlag,flag]

theorem unpublish (back : Backed h ns) (ans : Borrow.Answer D h (ns.map publish) ks out) :
    Borrow.Answer D h ns ks out := by
  cases out with
  | error => exact ans
  | ok pair =>
    obtain ⟨t,ys⟩ := pair
    obtain ⟨bs,g,vals⟩ := ans
    refine ⟨bs.map (restoreFlag ns),⟨⟨g.good,backed_flags g.back _ ?_⟩,g.frame,g.start,g.sizes,?_⟩,
      vals.withFlags (originalFlag ns)⟩
    · intro y _ priv ge
      obtain ⟨z,mz,ok⟩ := List.any_eq_true.mp priv
      obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp ok
      have e : z.ptr = y.ptr := beq_iff_eq.mp eq
      rw [g.frame.entry,← e] at ge
      rw [g.frame.ext,← e]; exact (back.valid _ mz).internal yes ge
    · intro x m
      exact List.mem_map.mpr ⟨_,g.sub (List.mem_map_of_mem m),flag_old back m⟩

-- No private cell can be reached by both ledgers.
theorem disjoint {xs ss : Bank} (back : Backed h ns) (internal : Internal xs)
    (sub : xs ⊆ ns) (inc : ss ⊆ ns) (pub : ∀ x ∈ ss, x.privateCell = false) :
    ∀ x ∈ xs, ∀ y ∈ ss, x.ptr ≠ y.ptr := by
  intro x m y n eq
  have e := internal x m
  rw [bank_unique back.unique (sub m) (inc n) eq,pub y n] at e
  contradiction

theorem mark_input {a : Marks} (given : Values D h.start ns (a.map Prod.fst) vs) :
    Paired (Meaning D ns h) a vs := by
  apply given.ofMapLeft
  intro p v hd
  unfold Meaning
  split
  · exact hd
  · exact paint hd

theorem mark_output (given : Paired (Meaning D ns h) (loose ks) vs) (world : World h bs)
    (sub : ns ⊆ bs) : Paired (Missing D h.start bs) ks vs := by
  apply Paired.ofMapLeft (f := fun k => (k,false)) given
  intro k v hd
  have val : Painted D ns h k v := hd
  exact (val.2 h bs ⟨rfl,fun _ a => a⟩ world sub).1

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
  have entry := boundary.input tuple old.linear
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
