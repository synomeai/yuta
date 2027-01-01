import Yuta.Ownership_JointClosure

/-! Direct simulation of the generated callable. A pointer may occur
many times. Allocation rights are attached once to the heap extension. -/
namespace AutoRegion.Joint.Closure.Logical
open Yuta.Term Surface.Machine Emission.Closure
open Driver (term arm saveCell readCell)
open Yuta.Admission (Fams Issued Scope)

-- Every body saved in a cell is a source subderivation.
def Generated (b : Fn) := ∃ d s l t, Generates ops d s l t b

abbrev At := RepFor Generated
abbrev Env := ManyFor Generated

variable {h s z : Heap} {p q : Ptr} {v x : V} {g : List V} {ps : List Ptr} {n : Nat}

-- A cut constrains only edges that cross it. The caller may have
-- arbitrary forward edges inside its own part of the heap.
def Cut (h : Heap) (k : Nat) := ∀ {i : Nat} {b}, h[i]? = some b → i < k → Below b.children k

structure Extension (h s : Heap) : Prop where
  read : ∀ {i : Nat} {b}, h[i]? = some b → s[i]? = some b
  cut : ∀ {k}, Cut h k → Cut s k

theorem Extension.size (e : Extension h s) : h.size ≤ s.size := by
  apply Nat.le_of_not_lt
  intro lt
  have hit := e.read (Array.getElem?_eq_getElem lt)
  simp at hit

theorem Extension.refl : Extension h h := ⟨fun e => e,id⟩
theorem Extension.trans (a : Extension h s) (b : Extension s z) : Extension h z :=
  ⟨fun e => b.read (a.read e),fun c => b.cut (a.cut c)⟩

theorem extension {b : Cell} (ok : Below b.children h.size) : Extension h (h.push b) := by
  constructor
  · intro i a e
    have lt := (Array.getElem?_eq_some_iff.mp e).choose
    simpa [Array.getElem?_push,lt,Nat.ne_of_lt lt] using e
  · intro k base i a e lt
    rw [Array.getElem?_push] at e
    split at e
    · cases e; subst_vars; exact fun p m => Nat.le_trans (ok p m) (Nat.le_of_lt lt)
    · exact base e lt

theorem Extension.keeps (e : Extension h s) : Preserves h s (fun _ => True) :=
  fun hit _ => ⟨e.read hit,fun _ _ => trivial⟩

theorem _root_.AutoRegion.Joint.RepFor.extend (a : At h v p) (e : Extension h s) : At s v p :=
  a.move (live := fun _ => True) e.keeps trivial

theorem _root_.AutoRegion.Joint.ManyFor.extend (a : Env h g ps) (e : Extension h s) : Env s g ps :=
  a.move (live := fun _ => True) e.keeps fun _ _ => trivial

theorem At.finish (a : At h v p) {k} (cut : Cut h k) (bound : k ≤ h.size) (le : limit p ≤ k) :
    At (h.shrink k) v p ∧ ClosedHeap (h.shrink k) := by
  have closed : ClosedHeap (h.shrink k) := by
    intro i b hit
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp hit
    rw [Array.getElem_shrink lt] at eq
    have old : h[i]? = some b := Array.getElem?_eq_some_iff.mpr ⟨_,eq⟩
    have size : (h.shrink k).size = k := by rw [Array.size_shrink,Nat.min_eq_left bound]
    rw [size] at lt ⊢
    exact cut old lt
  exact ⟨a.cut closed le,closed⟩

-- The direct worker has no address provenance obligation. Generated
-- bodies and the preservation of existing cuts remain mandatory.
noncomputable def model (n : Nat) : HeapModel Fn (Driver.Plan Fn) where
  valid := Generated
  allow := fun _ => True
  pre := fun _ => True
  step := Extension
  refl := .refl
  trans := Extension.trans
  edges := fun _ _ _ _ _ _ => trivial
  observe := Driver.foldPlan (Driver.bounded layer n)
  unit := fun _ => rfl
  seq := Driver.foldBind (Driver.bounded layer n)

private theorem extendedFrame {qs : List Ptr} (a : (model n).step h s) :
    Retains (· ∈ qs) h s := HeapModel.allRoots (Extension.keeps a)

abbrev Rel (n : Nat) (h : Heap) := (model n).Rel (Allowed (model n).allow) h At

theorem Rel.ret (r : At h v p) : Rel n h (pure v) (pure p) :=
  HeapModel.Rel.ret r (fun _ _ => trivial)

theorem save {b : Cell} (shell : ShellFor Generated h v b) :
    Rel n h (pure v) (saveCell b) := by
  have grow := extension (b := b) shell.bound
  exact HeapModel.place (w := model n) (run := saveCell b) (live := fun _ => True)
    (s := h.push b) (i := h.size) shell (by simp) grow.keeps (fun _ _ => trivial)
    rfl grow (fun _ rep => ⟨rep,fun _ _ => trivial,trivial⟩)

def Terms (n : Nat) := ∀ {h g ps f}, Env h g ps → (Generated f ∨ ∃ b, Generated b ∧ f = ops.fn b) →
  Rel n h (eval n g f) (term ps f)
def Arms (n : Nat) := ∀ {h g ps rs bs v p}, Env h g ps → (∀ f ∈ bs, Generated f) →
  At h v p → Rel n h (branch n g rs bs v) (arm ps rs bs p)

theorem gen {d s l t f} (a : Generates ops d s l t f) : Generated f := ⟨_,_,_,_,a⟩
theorem masked {d s l t f} (a : Generates ops d s l t f) (b : Bool) :
    Generated (if b then f else ops.empty) := by
  split
  · exact gen a
  · exact gen (.univ (d := d) (s := s) (l := l) (u := 0))

theorem fields {d s l k fs xs cs} (a : GeneratesFields ops d s l k fs xs cs) :
    ∀ f ∈ cs, Generated f := by
  induction a using GeneratesFields.rec (motive_1 := fun _ _ _ _ _ => True) with
  | cons x xs _ ih =>
    intro f hit
    rcases List.mem_cons.mp hit with rfl | h
    · exact masked x _
    · exact ih f h
  | _ => simp

theorem readAt {i : Nat} {b : Cell} {a : E V} {k : Option Cell → Driver.Action Fn Ptr}
    (hit : h[i]? = some b) (r : Rel n h a (k (some b))) :
    Rel n h a (readCell (some i) >>= k) := by
  intro v ev w
  change ∃ p s, Driver.foldPlan (Driver.bounded layer n) (readCell _ _ >>= fun z => k z.1 z.2) = _ ∧ _
  simp only [Driver.readCell,hit]
  exact r v ev w

theorem calls (ev : Terms n) :
    (model n).Calls (Surface.Machine.enter (eval n)) Driver.enter :=
  fun fn arg d => HeapModel.calls (w := model n) (go := eval n) (k := term)
    readCell (fun _ => rfl) (fun hit => by simp [Driver.readCell,hit]; rfl)
    (fun m _ _ ok => ev m (.inl ok)) fn arg d

theorem feedAt (ev : Terms n) (ar : Arms n) {rs bs xs qs bits}
    (env : Env h g ps) (good : ∀ f ∈ bs, Generated f) (r : At h v p) (args : Env h xs qs) :
    Rel n h (feed (Surface.Machine.enter (eval n)) (branch n g rs bs) v (xs.zip bits))
      (feed Driver.enter (arm ps rs bs) p (qs.zip bits)) :=
  HeapModel.feedSim (w := model n) (again := branch n g rs bs) (rec := arm ps rs bs)
    (fun f x d _ => HeapModel.Rel.frame (w := model n) (calls ev f x d) extendedFrame)
    (fun grow x _ => HeapModel.Rel.frame (w := model n)
      (ar (rs := rs) (env.extend grow) good x) extendedFrame)
    args (fun _ _ _ _ => trivial) bits r (fun _ _ => trivial)

theorem unpackAt (ev : Terms n) {b} (env : Env h g ps) (body : Generated b)
    (r : At h v p) :
    Rel n h (match v with
      | .pair _ _ a b' => eval n (b'::a::g) b
      | _ => pure .absent)
      (do match ← readCell p with
          | some (.pair _ _ x y) => term (y::x::ps) b
          | _ => pure none) := by
  cases r with
  | absent => exact Rel.ret RepFor.absent
  | pair hit x y => exact readAt hit (ev (.cons y (.cons x env)) (.inl body))
  | node hit | fn hit => exact readAt hit (Rel.ret RepFor.absent)

private theorem closeAt {b} (env : Env h g ps) (ok : Generated b) :
    Rel n h (pure (.fn g b)) (saveCell (.fn ps b)) :=
  save (.fn ok env)

private theorem callAt (ev : Terms n) {f a} (env : Env h g ps)
    (hf : Generated f ∨ ∃ b, Generated b ∧ f = ops.fn b) (ha : Generated a) :
    Rel n h (Eval.binary (eval n g) (Surface.Machine.enter (eval n)) f a)
      (Eval.binary (term ps) Driver.enter f a) :=
  HeapModel.application (w := model n) (calls ev) (ev env hf) fun e _ =>
    HeapModel.Rel.frame (w := model n) (ev (env.extend e) (.inl ha)) extendedFrame

theorem layerAt (ev : Terms n) (ar : Arms n) {f}
    (env : Env h g ps) (hf : Generated f ∨ ∃ b, Generated b ∧ f = ops.fn b) :
    Rel n h (eval (n+1) g f) (layer ps f) := by
  rw [eval]
  rcases hf with ⟨d,s,l,t,genf⟩ | ⟨b,hb,rfl⟩
  · cases genf with
    | slot =>
      rename_i i
      by_cases e : l[i]? == some true
      · rw [ite_eq_left e]; simp only [ops,Fn.apply,layer,lookup_slot]; exact Rel.ret (env.slot i)
      · rw [ite_eq_right e]; exact Rel.ret RepFor.absent
    | univ | pi | sigma | fam => exact Rel.ret RepFor.absent
    | lam b => exact closeAt env (gen b)
    | redex b a => exact callAt ev env (.inr ⟨_,gen b,rfl⟩) (masked a _)
    | app _ _ f a => exact callAt ev env (.inl (gen f)) (masked a _)
    | pack _ x y =>
      simp only [ops,Fn.apply,layer,Eval.binary]
      refine (ev env (.inl (masked x _))).bind fun a first _ => ?_
      refine (ev (env.extend a) (.inl (masked y _))).bind fun b second _ => ?_
      exact save (.pair (first.extend b) second)
    | unpack _ x b =>
      simp only [ops,Fn.apply,layer,Eval.split]
      refine (ev env (.inl (gen x))).bind fun {_ v _} e r _ => ?_
      cases v <;> exact unpackAt ev (env.extend e) (gen b) r
    | node _ _ xs =>
      simp only [ops,Fn.apply,layer]
      refine (HeapModel.argumentsOfPreserves (w := model n) (h := h) (f := eval n g) (k := term ps)
        Extension.keeps (fun grow f mem => ev (env.extend grow) (.inl (fields xs f mem)))).bind fun _ vs _ => ?_
      exact save (.node vs)
    | elim len arms x =>
      simp only [ops,Fn.apply,layer]
      refine (ev env (.inl (gen x))).bind fun e r _ => ar (env.extend e) ?_ r
      intro f m
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
      have lt := (List.getElem?_eq_some_iff.mp hi).choose
      exact gen (arms i _ _ (List.getElem?_eq_getElem (by omega)) hi)
  · exact closeAt env hb

private theorem choose (ev : Terms n) (ar : Arms n) {rs bs}
    (env : Env h g ps) (good : ∀ f ∈ bs, Generated f) (r : At h v p) :
    Rel n h (branch (n+1) g rs bs v)
      (Driver.selectArm ps rs bs p) := by
  unfold Driver.selectArm
  cases r with
  | absent => simp only [branch]; exact Rel.ret RepFor.absent
  | pair hit | fn hit => simp only [branch]; exact readAt hit (Rel.ret RepFor.absent)
  | node hit xs =>
    apply readAt hit
    rename_i j _ _
    simp only [branch,Eval.select,Eval.applyArm,Val.strictFields]
    split <;> try exact Rel.ret RepFor.absent
    rename_i bits b eq hb
    exact (ev env (.inl (good b (List.mem_of_getElem? hb)))).bind fun e u _ =>
      feedAt ev ar (env.extend e) good u (ManyFor.extend xs e)

private theorem query {a : E V} {b : Driver.Action Fn Ptr} {q}
    (eq : Driver.bounded layer (n+1) q = Driver.foldPlan (Driver.bounded layer n) (b h)) (r : Rel n h a b) :
    Rel (n+1) h a (fun _ => .ask q pure) := by
  intro v hit w
  obtain ⟨p,s,e,grow,rep⟩ := r _ hit w
  refine ⟨p,s,?_,grow,rep⟩
  change Driver.foldPlan (Driver.bounded layer (n+1)) (.ask q pure) = _
  rw [Driver.foldAsk,eq]
  exact e

theorem simulation (n : Nat) : Terms n ∧ Arms n := by
  induction n with
  | zero =>
    constructor
    · intro h g ps f _ _ v hit; rw [eval] at hit; contradiction
    · intro h g ps rs bs x p _ _ _ v hit; rw [branch] at hit; contradiction
  | succ n ih =>
    constructor
    · intro h g ps f a b
      exact query (q := .term ps f h) rfl (layerAt ih.1 ih.2 a b)
    · intro h g ps rs bs x p a b r
      exact query (q := .arm ps rs bs p h) rfl (choose ih.1 ih.2 a b r)

/-- The physical worker terminates at the same bound as the logical
function. This lemma also handles calls in nonempty environments. -/
theorem realizes {f : Fn} (env : Env h g ps) (gen : Generated f)
    (ran : eval n g f = .ok v) :
    ∃ p s, Driver.bounded layer n (.term ps f h) = .ok (p,s) ∧ Extension h s ∧ At s v p := by
  obtain ⟨p,s,done,more,r,_⟩ := (simulation n).1 env (.inl gen) _ ran trivial
  refine ⟨p,s,?_,more,r⟩
  change Driver.foldPlan (Driver.bounded layer n) (term ps f h) = _ at done
  rwa [Driver.term,Driver.foldAsk] at done

variable {D : Fams} {t : Expr}

/-- A signature alone suffices for an already issued, closed term. -/
theorem runs (ok : Yuta.Typing.Ready D.sig) (q : Issued D {} t Fn)
    (has : Generates ops D.sig ({} : Scope) [] t q.emit) :
    Runs (fun n => eval n [] q.emit) (HoldsFor semantics D true · (({} : Scope).at_ t)) := by
  refine projectedRuns (R := semantics) (ρ := Expr.var) (g := []) ok q.typed q.admit emptyFrame ?_ has
  · rw [show Yuta.Metatheory.run Expr.var ∘ ({} : Scope).sub = ({} : Scope).sub from
      funext fun i => by rw [Function.comp_apply,Yuta.Metatheory.idRun]; rfl]
    rfl

theorem Extension.finish (e : Extension h s) (base : ClosedHeap h) (r : At s v p) :
    let out := s.shrink (max h.size (limit p))
    At out v p ∧ ClosedHeap out ∧ Accounted h s out ∧
      ∀ {i : Nat} {b}, h[i]? = some b → out[i]? = some b := by
  let out := s.shrink (max h.size (limit p))
  have lo : h.size ≤ out.size := by
    unfold out
    rw [Array.size_shrink]
    exact Nat.le_min.mpr ⟨Nat.le_max_left _ _,e.size⟩
  have hi : out.size ≤ s.size := by unfold out; rw [Array.size_shrink]; exact Nat.min_le_right _ _
  have cut : Cut h (max h.size (limit p)) :=
    fun hit _ q mem => Nat.le_trans (base hit q mem) (Nat.le_max_left _ _)
  obtain ⟨rep,closed⟩ := r.finish (e.cut cut) (Nat.max_le.mpr ⟨e.size,r.bound⟩) (Nat.le_max_right _ _)
  refine ⟨rep,closed,accountRange lo hi,?_⟩
  intro i b hit
  have lt := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hit).choose lo
  rw [Array.getElem?_eq_getElem lt,Array.getElem_shrink lt]
  exact (Array.getElem?_eq_getElem (Array.getElem?_eq_some_iff.mp (e.read hit)).choose).symm.trans (e.read hit)

end AutoRegion.Joint.Closure.Logical
