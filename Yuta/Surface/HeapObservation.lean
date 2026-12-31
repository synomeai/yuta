import Yuta.Surface.ViewCompleteness

/-! A sufficient observation depth for closed calls, derived from their
returned heap. The alternative observer is opt-in. Only the depth of a path
is bounded here, not total work when different paths share a child. -/

namespace AutoRegion.Joint
open Surface.Machine Yuta.Term
variable {B : Type} {valid : B → Prop} {s : Array (BoxOf B)}

mutual
theorem RepFor.functional {v w p} (r : RepFor valid s v p) (q : RepFor valid s w p) :
    v = w := by
  cases r with
  | absent => cases q; rfl
  | fn e _ m =>
    cases q with
    | pair h _ _ | node h _ => cases Option.some.inj (e.symm.trans h)
    | fn h _ ys =>
      cases Option.some.inj (e.symm.trans h)
      rw [ManyFor.functional m ys]
  | pair e x y =>
    cases q with
    | fn h _ _ | node h _ => cases Option.some.inj (e.symm.trans h)
    | pair h a b =>
      cases Option.some.inj (e.symm.trans h)
      rw [RepFor.functional x a,RepFor.functional y b]
  | node e xs =>
    cases q with
    | fn h _ _ | pair h _ _ => cases Option.some.inj (e.symm.trans h)
    | node h ys =>
      cases Option.some.inj (e.symm.trans h)
      rw [ManyFor.functional xs ys]

theorem ManyFor.functional {vs ws ps} (r : ManyFor valid s vs ps) (q : ManyFor valid s ws ps) :
    vs = ws := by
  cases r with
  | nil => cases q; rfl
  | cons a b =>
    cases q with
    | cons x y => rw [RepFor.functional a x,ManyFor.functional b y]
end

variable {h : Array (BoxOf Code)} {ok : Code → Prop}

/-- Addresses still available along one path. Siblings can share addresses. -/
def Covers (ok : Code → Prop) (h : Array (BoxOf Code)) (v : Value) (ids : List Nat) :=
  ∀ {w i}, RepFor ok h w (some i) → sizeOf w ≤ sizeOf v → i ∈ ids

theorem Covers.down {v i ids} (c : Covers ok h v ids) (root : RepFor ok h v (some i))
    {x : Value} (lt : sizeOf x < sizeOf v) : Covers ok h x (ids.erase i) := by
  intro w j r le
  have ne : j ≠ i := by
    rintro rfl
    have := r.functional root
    subst w
    omega
  exact (List.mem_erase_of_ne ne).mpr (c r (by omega))

theorem ManyFor.child {xs ps} (r : ManyFor ok h xs ps) {x} (m : x ∈ xs) :
    ∃ p, RepFor ok h x p := by
  induction xs generalizing ps with
  | nil => contradiction
  | cons y ys ih =>
    cases r with
    | cons a b =>
      rcases List.mem_cons.mp m with rfl|mem
      · exact ⟨_,a⟩
      · exact ih b mem

open Yuta.Observation

theorem node_congr (d : Env) (k : String) (j : Nat) (xs : List Value)
    {f g : Value → E View} (same : ∀ x ∈ xs, f x = g x) :
    viewNode d f k j xs = viewNode d g k j xs := by
  have fields (fs : List Field) :
      ((fs.zip xs).filter fun (b,_) => (b.binding k).mode.live).mapM (fun (_,x) => f x) =
      ((fs.zip xs).filter fun (b,_) => (b.binding k).mode.live).mapM (fun (_,x) => g x) := by
    induction fs generalizing xs with
    | nil => rfl
    | cons b fs ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        have tail := ih xs (fun y m => same y (by simp [m]))
        cases e : (b.binding k).mode.live <;> simp [e,same x (by simp),tail]
  simp only [viewNode,fields]

theorem coveredView (d : Env) (n m : Nat) {v p ids}
    (root : RepFor ok h v p) (c : Covers ok h v ids)
    (hn : ids.length < n) (hm : ids.length < m) :
    viewAt d n v = viewAt d m v := by
  induction n generalizing m v p ids with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases p with
      | none => cases root; rfl
      | some i =>
        have mem := c root (Nat.le_refl _)
        have pos : 0 < ids.length := List.length_pos_of_mem mem
        have sub (x : Value) (lt : sizeOf x < sizeOf v) {q} (r : RepFor ok h x q) :
            viewAt d n x = viewAt d m x :=
          ih m r (c.down root lt)
            (by rw [List.length_erase_of_mem mem]; omega)
            (by rw [List.length_erase_of_mem mem]; omega)
        cases root with
        | fn => rfl
        | pair e a b =>
          have left := sub _ (by simp only [WithBody.pair.sizeOf_spec]; omega) a
          have right := sub _ (by simp only [WithBody.pair.sizeOf_spec]; omega) b
          rename_i l r
          cases l <;> cases r <;> simp [viewAt,viewPair,left,right]
        | node _ many =>
          rw [viewAt,viewAt]
          apply node_congr
          intro x mx
          obtain ⟨q,r⟩ := many.child mx
          exact sub x (by
            have := List.sizeOf_lt_of_mem mx
            simp only [WithBody.node.sizeOf_spec]
            omega) r

/-- One extra level permits the terminal absent value even in an empty heap. -/
theorem stableView (d : Env) {v p} (root : RepFor ok h v p) {m}
    (enough : h.size < m) : viewAt d (h.size+1) v = viewAt d m v := by
  refine coveredView d _ _ root (ids := List.range h.size) ?_ (by simp) (by simpa)
  intro w i rep _
  exact List.mem_range.mpr (by have hh := rep.bound; simp only [limit] at hh; omega)

namespace Closure.IssuedRun
open Yuta.Admission
variable {kernel : Surface.Kernel} {t : Expr}

/-- Execute once and use the size of the returned array directly. -/
def observeSized (c : kernel.Call t) (whole : Whole kernel.module.items) : E View :=
  let r := runClosed c whole
  heapView kernel.families r.2 (r.2.size+1) r.1

theorem sized_eq (c : kernel.Call t) (whole : Whole kernel.module.items) {m}
    (enough : (runClosed c whole).2.size < m) :
    observeSized c whole = observeOwned c whole m := by
  obtain ⟨v,z,out,_,_,_,_,⟨_,eq⟩,rep,_⟩ := closed c whole
  change runClosed c whole = (z,out.map pack) at eq
  unfold observeSized observeOwned
  simp only [eq,Array.size_map,heapView_eq _ _ rep] at enough ⊢
  exact stableView _ rep enough

open Yuta.Metatheory

theorem mapSuccess {xs : List Expr} {ys : List View} {f g : Expr → E View}
    (inc : ∀ x v, f x = .ok v → g x = .ok v)
    (hit : xs.mapM f = .ok ys) : xs.mapM g = .ok ys := by
  induction xs generalizing ys with
  | nil => exact hit
  | cons x xs ih =>
    rw [List.mapM_cons,bindOK] at hit ⊢
    obtain ⟨v,a,b⟩ := hit
    obtain ⟨vs,p,e⟩ := bindOK.mp b
    exact ⟨_,inc x v a,bindOK.mpr ⟨_,ih p,e⟩⟩

theorem payloadMono (d : Env) {n m : Nat} (le : n ≤ m) (x : Expr) (v : View)
    (hit : Yuta.Observation.payload d n x = .ok v) : Yuta.Observation.payload d m x = .ok v := by
  induction n generalizing m x v with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have inc := @ih m (Nat.le_of_succ_le_succ le)
      cases x <;> try contradiction
      case pack ann x y =>
        cases ann <;> try contradiction
        rw [Yuta.Observation.payload,bindOK] at hit ⊢
        obtain ⟨vs,p,e⟩ := hit
        exact ⟨_,mapSuccess inc p,e⟩
      case intro k j xs =>
        rw [Yuta.Observation.payload,bindOK] at hit ⊢
        obtain ⟨f,h,p⟩ := hit
        refine ⟨_,h,?_⟩
        cases tag : f.rows[j]? with
        | none => rw [tag] at p; contradiction
        | some row =>
          rw [tag] at p
          by_cases len : (row.fields.length == xs.length) = true
          · simp only [len,↓reduceIte] at p ⊢
            obtain ⟨vs,got,e⟩ := bindOK.mp p
            exact bindOK.mpr ⟨_,mapSuccess inc got,e⟩
          · simp only [len] at p
            contradiction

theorem sized_iff (c : kernel.Call t) (whole : Whole kernel.module.items)
    {r : Expr} (path : Star (kernel.module.scope.at_ (kernel.entry t)) r)
    (normal : Compute.settled r = true) (v : View) :
    observeSized c whole = .ok v ↔ ∃ n, Yuta.Observation.payload kernel.families n r = .ok v := by
  constructor
  · intro hit
    exact ⟨_,(c.observe_iff whole path normal ((runClosed c whole).2.size+1) v).mp hit⟩
  · rintro ⟨n,h⟩
    let m := (runClosed c whole).2.size + 1 + n
    rw [sized_eq c whole (m := m) (by unfold m; omega),c.observe_iff whole path normal]
    exact payloadMono _ (by unfold m; omega : n ≤ m) _ _ h

end Closure.IssuedRun

open Surface Yuta.Metatheory Closure.IssuedRun

/-- Only the closed branch of runViewUsing changes. -/
def sized (d : Kernel) := d.runViewUsing (fun c whole => observeSized c whole)

theorem closedSized {d : Kernel} {t ty r : Expr} (closed : d.isClosed)
    (path : Star (d.module.scope.at_ (d.entry t)) r) (normal : Compute.settled r = true)
    (refused : Unit → String) (v : View) :
    sized d t ty refused = .ok v ↔
      d.accepts t ty = true ∧ ∃ n, Yuta.Observation.payload d.families n r = .ok v := by
  unfold sized Kernel.runViewUsing
  rw [dite_eq_left closed,← d.compileCall_iff]
  cases e : d.compileCall t ty with
  | none => simp
  | some c => simpa only [Option.isSome_some,true_and] using
      (sized_iff c (d.isClosed_iff.mp closed) path normal v)

theorem preserves {α : Type} {w : World} {key : String} {xs : List α} {read : α → Err Syn}
    {text : String} (hit : w.runWith key xs read = .ok text) :
    w.runUsing sized key xs read = .ok text := by
  obtain ⟨out,scope,t,ty,v,res,args,ok,decoded,rfl⟩ := (w.runWith_iff ..).mp hit
  unfold World.runUsing
  refine bindOK.mpr ⟨_,(w.prepareRun_iff ..).mpr args,?_⟩
  refine bindOK.mpr ⟨v,?_,by simp [decoded]; rfl⟩
  by_cases c : out.env.kernel.isClosed
  · obtain ⟨fixed,j,r,p,n,shown,_⟩ := ok
    exact (closedSized c p n _ v).mpr ⟨(out.env.kernel.accepts_iff ..).mpr ⟨fixed,j⟩,_,shown⟩
  · have h := (out.env.kernel.runView_iff t ty (fun _ => "") v).mpr ok
    unfold Kernel.runView Kernel.runViewUsing at h
    rw [dite_eq_right c] at h
    unfold sized Kernel.runViewUsing
    rw [dite_eq_right c]
    cases e : out.env.kernel.checkedScope t ty <;> rw [e] at h
    · contradiction
    · exact h

theorem closedSuccess {α : Type} {w out : World} {key : String} {xs : List α}
    {read : α → Err Syn} {scope t ty r} {R : ViewRelation}
    (args : w.Inputs key xs read out scope t ty)
    (c : out.env.kernel.isClosed)
    (ok : out.env.kernel.accepts t ty = true)
    (schema : Surface.Schema out R)
    (link : R ty (out.env.kernel.module.scope.at_ (out.env.kernel.entry ty)))
    (path : Star (out.env.kernel.module.scope.at_ (out.env.kernel.entry t)) r)
    (normal : Compute.settled r = true) :
    (∃ text, w.runUsing sized key xs read = .ok text) ↔
    ∃ n v, Yuta.Observation.payload out.env.kernel.families n r = .ok v := by
  constructor
  · rintro ⟨text,hit⟩
    unfold World.runUsing at hit
    obtain ⟨a,p,q⟩ := bindOK.mp hit
    cases Except.ok.inj (p.symm.trans ((w.prepareRun_iff ..).mpr args))
    obtain ⟨v,h,_⟩ := bindOK.mp q
    obtain ⟨n,e⟩ := ((closedSized c path normal _ v).mp h).2
    exact ⟨n,v,e⟩
  · rintro ⟨n,v,e⟩
    obtain ⟨_,j⟩ := out.env.kernel.acceptedTerm ok
    have typed := _root_.Yuta.Typing.multiType out.env.kernel.log.tabled.table.2.ready.tidy j.typed path
    obtain ⟨res,decoded⟩ := (schema.readable n link typed e).read
    refine ⟨({out with readers := some scope, shapes := []} : World).print [] res,?_⟩
    unfold World.runUsing
    refine bindOK.mpr ⟨_,(w.prepareRun_iff ..).mpr args,?_⟩
    refine bindOK.mpr ⟨v,(closedSized c path normal _ v).mpr ⟨ok,n,e⟩,?_⟩
    simp [decoded]; rfl

#print axioms stableView
#print axioms sized_eq
#print axioms sized_iff
#print axioms closedSized
#print axioms preserves
#print axioms closedSuccess

end AutoRegion.Joint
