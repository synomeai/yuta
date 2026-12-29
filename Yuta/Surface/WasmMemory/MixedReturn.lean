import Yuta.Surface.WasmMemory.MixedEcho
import Yuta.Surface.WasmMemory.MixedBuild
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}
variable {m : Image} {pt : Workers.Point} {l : List Task} {ds : List Nat} {Δ : List Fact}

inductive Returns (m : Image) (i : Nat) (input : List IR.Kind) : List IR.Kind → Prop where
  | closed {output} (known : output.all (covered m.keys) = true) : Returns m i input output
  | forward {key k r n} (known : covered m.keys k = true)
      (slot : input[r]? = some (.data key false)) (lt : r < (m.w.body i).params)
      (code : echo r n (tasks ((m.w.body i).code,(m.w.body i).last)) = true) :
      Returns m i input [k,.data key false]
  | rebuild {key page rows}
      (shape : m.D.shapes.lookup key = some [[],[.data page false,.data key true]])
      (pages : m.D.shapes.lookup page = some rows) (blank : rows[0]? = some [])
      (code : Builds i (tasks ((m.w.body i).code,(m.w.body i).last))) :
      Returns m i input [.data key true]

theorem claimedValues (vsok : Values D h.start ns ks vs) :
    Values D h.start (ns.map claim) ks vs := by
  induction vsok with
  | nil => exact .nil
  | cons hd _ ih =>
    refine .cons ⟨hd.1.claimed,hd.2.1,?_⟩ ih
    intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact hd.2.2 y my

theorem slotValue {k} (given : Values D h.start ns ks vs) (hit : ks[j]? = some k) :
    ∃ v, vs[j]? = some v ∧ Borrow.Typed D h.start ns k v := by
  induction given generalizing j with
  | nil => simp at hit
  | cons head _ ih =>
    cases j with
    | zero => cases hit; exact ⟨_,rfl,head⟩
    | succ j => exact ih hit

theorem knownMissing {k v} (closed : complete D m.keys = true) (known : covered m.keys k = true) :
    Missing D h.start ns k v := by
  refine ⟨complete_gap closed known,?_⟩
  cases k with
  | data _ own => cases own <;> intros <;> contradiction
  | _ => intros; contradiction

theorem result {sig : Pool.Signature} {ss spent input}
    (table : m.w.CheckedFor m.env) (route : m.w.Forward m.env) (valid : m.p.Valid m.w.abi)
    (boundary : m.w.FromBorrow i h vs sig m.w.dataLayout (m.env i) ns ss)
    (tuple : Tuple (layout m.w.defs) h.start ns (sig.args.map erased) vs spent)
    (old : Old h spent)
    (decl : Projected m.D m.w.defs) (res : sig.result = ks.map IR.Kind.root)
    (closed : complete m.D m.keys = true) (known : Returns m i input ks)
    (given : Values m.D h.start ns input vs)
    (ev : Workers.Eval m.w m.p (.enter i h vs) out) :
    Borrow.Answer m.D h (ns.map publish) ks out := by
  have entry : m.w.Input i h vs sig ns spent [] :=
    ⟨boundary.decl,boundary.good,boundary.sizes,boundary.small,
      by simpa using boundary.backed,tuple,old.linear⟩
  have reads := Workers.forward table route valid boundary.publicCells ev
    (show Workers.Sources m.w m.p m.env ss (.enter i h vs) from
      ⟨boundary.locals,sig,ns,spent,[],entry,boundary.shared⟩)
  have ans := Workers.sound_shared table valid ev boundary.publicCells reads
    sig ns spent [] entry boundary.shared
  change Workers.ReturnedTo m.w h ns spent [] sig.result out at ans
  rw [res] at ans
  cases out with
  | error => exact ans
  | ok pair =>
    obtain ⟨u,ys⟩ := pair
    apply resume_worker decl old ans
    intro bs gained flow back vals ex
    cases known with
    | closed check =>
      clear ans res ex ev reads
      induction ks generalizing ys gained with
      | nil => cases vals; exact .nil
      | cons k ks ih =>
        obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp check
        cases vals with
        | cons head tail => exact .cons (knownMissing (m := m) closed first) (ih _ _ tail rest)
    | forward check slot lt code =>
      obtain ⟨v,hit,typed⟩ := slotValue given slot
      have keep := echoed lt code ev ⟨rfl,hit⟩ u ys rfl
      have sub : ns ⊆ bs := by
        intro x mem
        by_cases e : x ∈ spent
        · exact ex.kept x mem (.inr (old x e))
        exact ex.kept x mem (.inl e)
      have growth : Growth h ns u bs := ⟨⟨flow.good,back⟩,flow.frame,flow.start,flow.sizes,sub⟩
      have typ := Borrow.Typed.grow typed growth
      cases vals with
      | cons _ tail =>
        cases tail with
        | cons _ last =>
          cases last
          cases keep
          exact .cons (knownMissing (m := m) closed check)
            (.cons ⟨.erased rfl typ.1,fun _ => typ.2.2⟩ .nil)
    | rebuild shape pages blank code =>
      obtain ⟨v,rfl,cs,shadow,tree,_⟩ := built table valid code boundary.publicCells ev reads
        ⟨rfl,_,_,_,_,entry,boundary.shared⟩ u ys rfl
      exact .cons ⟨gaps shape pages blank ⟨flow.good,back⟩ shadow tree,
        by intro eq; contradiction⟩ .nil

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
