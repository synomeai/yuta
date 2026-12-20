import Yuta.Kernel.Typing

/-! Executable M0.35d fragment. Directional call checking and one built-in
    type name only. A scope check alone does not establish typability. -/
namespace Yuta.Check
open Expr

inductive Error where
  | expectedSigma | escapingIndex | depthLimit | unsupportedLet | unknown | unbound | expectedSort | expectedPi | mismatch
  | unstablePosition | expectedProvider | erasedAccess | linearAccess | usage | capture | reuse | phase
  deriving DecidableEq, Repr

abbrev Result := Except Error
private abbrev Ctx := List (Binder × Expr)

private structure Info where
  ty : Expr
  /-- Indices of linear binders used by this expression, with repetitions. -/
  uses : List Nat := []

private def Info.unbind (r : Info) (b : Binder) : Result (List Nat) := do
  if b.usage == .linear && r.uses.count 0 != 1 then throw .usage
  return (r.uses.filter (· != 0)).map Nat.pred

private def Info.universe (r : Info) : Result Universe :=
  match r.ty with
  | .sort u => pure u
  | _ => throw .expectedSort

private def level : Universe → Nat
  | .prop => 0
  | .type i => i

private def productSort (u : Universe) : Universe → Universe
  | .prop => .prop
  | .type i => .type (max (level u) i)

private def reusable : Expr → Bool
  | .sigma b s .. => b.usage == .unrestricted && s.usage == .unrestricted
  | .const "Nat" | .sort _ | .pi .unrestricted .. => true
  | _ => false

/-- Type parameters and type-valued families are checked at index position.
    Input is the observed type, not the raw domain. -/
private def typeValued (v : Expr) : Bool := (Typing.resultSort v).isSome

private def observe (depth : Nat) (a : Expr) : Result Expr :=
  match TypeView.view depth a with
  | none => throw .depthLimit
  | some v => pure v

private def allows (c : Ctx) (a : Expr) (need : Requirement) : Result Unit := do
  if need.value && !Typing.valueShape c a then throw .phase
  if need.share && !reusable a && !(Typing.assumed c a).share then throw .reuse

private def validBinder (depth : Nat) (c : Ctx) (b : Binder) (raw : Expr) (u : Universe) : Result Unit := do
  let a ← observe depth raw
  if b.phase == .exist && u == .prop then throw .phase
  if b.requires != {} && !Typing.provider a then throw .expectedProvider
  allows c a ⟨b.phase == .exist, b.usage == .unrestricted && u != .prop⟩

private def supply : Nat → Ctx → Expr → Requirement → Result Unit
  | 0, _, _, _ => throw .depthLimit
  | n+1, c, x, need => do
    if need == {} then return ()
    let v ← observe (n+1) x
    match v with
    | .lam b a t => supply n ((b,a)::c) t need
    | _ => allows c v need

private def transfer (depth : Nat) (c : Ctx) (b : Binder) (x : Expr) (uses : List Nat) :
    Result Unit := do
  if b.usage == .unrestricted && !uses.isEmpty then throw .capture
  supply depth c x b.requires

private def route (p : Position) (b : Binder) (domain : Expr) : Position :=
  if p == .index || typeValued domain then .index
  else if b.phase == .erase then .proof else p

private def argument (depth : Nat) (c : Ctx) (p : Position) (b : Binder) (raw : Expr) : Result Position := do
  let domain ← observe depth raw
  let q := route p b domain
  if q == .proof && !Typing.valueShape c domain then
    throw .unstablePosition
  return q

private def lookupLocal (c : Ctx) (p : Position) (i : Nat) : Result Info := do
  let some (b, a) := c[i]? | throw .unbound
  if p == .run && b.phase == .erase then throw .erasedAccess
  if b.usage == .linear &&
      (p == .index || (p == .proof && b.phase == .exist)) then throw .linearAccess
  -- The stored type is relative to the context just before this binder.
  return ⟨rename (fun j => j+i+1) a, if b.usage == .linear then [i] else []⟩

/-- Exact comparison stays cheap. Only a changed runtime contract
    requires a formation check. Internal linear slots cannot be indices. -/
private def expectType (p : Position) (eligible : Bool) (e actual target : Expr)
    (form : Unit → Result Universe) : Result Unit := do
  if actual == target then return ()
  if p != .run || !eligible || !Call.accepts e actual target then throw .mismatch
  let _ ← form ()

/-- Rechecking an inferred function type can recurse outside the source
    syntax. Exhaustion is inconclusive, distinct from a typing error. -/
private def infer : Nat → Ctx → Position → Expr → Result Info
  | 0, _, _, _ => throw .depthLimit
  | _+1, _, p, .sort u => do
    if p != .index then throw .phase
    return ⟨.sort (.type (match u with | .prop => 0 | .type i => i+1)), []⟩
  | _+1, _, p, .const n => do
    if n != "Nat" then throw .unknown
    if p != .index then throw .phase
    return ⟨.sort (.type 0), []⟩
  | _+1, c, p, .var i => lookupLocal c p i
  | fuel+1, c, p, .pi calls b a t => do
    if p != .index then throw .phase
    let u ← (← infer fuel c .index a).universe
    validBinder fuel c b a u
    let v ← (← infer fuel ((b,a)::c) .index t).universe
    if v == .prop && (b.phase == .exist || calls == .linear) then throw .phase
    return ⟨.sort (productSort u v), []⟩
  | fuel+1, c, p, .lam b a body => do
    let u ← (← infer fuel c .index a).universe
    validBinder fuel c b a u
    let r ← infer fuel ((b,a)::c) p body
    let used ← r.unbind b
    let calls := if used.isEmpty then Usage.unrestricted else Usage.linear
    let ty := Expr.pi calls b a r.ty
    let _ ← (← infer fuel c .index ty).universe
    return ⟨ty, used⟩
  | fuel+1, c, p, .app f x => do
    let rf ← infer fuel c p f
    let .pi _ b a t := rf.ty | throw .expectedPi
    let q ← argument fuel c p b a
    let rx ← infer fuel c q x
    expectType q (b.usage == .linear) x rx.ty a (fun _ => do (← infer fuel c .index a).universe)
    transfer fuel c b x rx.uses
    return ⟨instantiate t x, rf.uses ++ rx.uses⟩
  | fuel+1, c, p, .sigma b s a t => do
    if p != .index then throw .phase
    let u ← (← infer fuel c .index a).universe
    validBinder fuel c b a u
    let v ← (← infer fuel ((b,a)::c) .index t).universe
    validBinder fuel ((b,a)::c) s t v
    return ⟨.sort (.type (max (level u) (level v))), []⟩
  | fuel+1, c, p, .pair ann x y => do
    let .sigma b s a t := ann | throw .expectedSigma
    let _ ← (← infer fuel c .index ann).universe
    let q ← argument fuel c p b a
    let rx ← infer fuel c q x
    expectType q (b.usage == .linear) x rx.ty a (fun _ => do (← infer fuel c .index a).universe)
    transfer fuel c b x rx.uses
    let ty := instantiate t x
    let w ← argument fuel c p s ty
    let ry ← infer fuel c w y
    expectType w (s.usage == .linear) y ry.ty ty (fun _ => do (← infer fuel c .index ty).universe)
    transfer fuel c s y ry.uses
    return ⟨ann, rx.uses ++ ry.uses⟩
  | fuel+1, c, p, .unpack x body => do
    let rx ← infer fuel c p x
    let .sigma b s a t := rx.ty | throw .expectedSigma
    let r ← infer fuel ((s,t)::(b,a)::c) p body
    let tail ← r.unbind s
    let outer ← Info.unbind ⟨r.ty, tail⟩ b
    -- Lower the result under both binders, then check the inverse.
    -- Any reference to a local component makes the round trip fail.
    let result := rename (· - 2) r.ty
    if rename (· + 2) result != r.ty then throw .escapingIndex
    return ⟨result, rx.uses ++ outer⟩
  | _+1, _, _, .letE .. => throw .unsupportedLet

def formation (a : Expr) (depth : Nat := 512) : Result Universe := do
  (← infer depth [] .index a).universe

def check (p : Position) (e expected : Expr) (depth : Nat := 512) : Result Unit := do
  let u ← formation expected depth
  let v ← observe depth expected
  if p == .run && (u == .prop || !Typing.valueShape [] v) then throw .phase
  let r ← infer depth [] p e
  expectType p true e r.ty expected (fun _ => pure u)
  if !r.uses.isEmpty then throw .usage

end Yuta.Check

namespace Yuta.Check
open Typing Expr

private def demand (xs : List Nat) : Demand := fun i => xs.count i

private theorem demand_zero (xs : List Nat) : demand xs = zero ↔ xs = [] := by
  cases xs with
  | nil => exact iff_of_true rfl rfl
  | cons x xs =>
    constructor
    · intro h
      have hx := congrFun h x
      simp [demand, zero] at hx
    · simp

private theorem demand_unbind (xs : List Nat) :
    demand ((xs.filter (· != 0)).map Nat.pred) = fun i => demand xs (i+1) := by
  funext i
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [demand, List.count_cons] at ih ⊢
    exact ih
    rw [ih]

private theorem family_iff (a : Expr) : typeValued a = true ↔ Family a := by
  unfold typeValued
  induction a <;> simp [resultSort, Family, *]

private theorem reusable_sound {a : Expr} (h : reusable a = true) : Reusable a := by
  unfold reusable at h
  split at h
  · simp at h
    exact .both h.1 h.2
  all_goals first | constructor | contradiction

private theorem bind_ok {α β : Type} (m : Result α) (k : α → Result β) (r : β) :
    (m >>= k) = .ok r ↔ ∃ a, m = .ok a ∧ k a = .ok r := by
  cases m <;> simp [Bind.bind, Except.bind]

private theorem pure_ok {α : Type} (x r : α) :
    (pure x : Result α) = .ok r ↔ x = r := by change Except.ok x = (Except.ok r : Result α) ↔ _; simp

private theorem throw_ok {α : Type} (e : Error) (r : α) :
    (throw e : Result α) = .ok r ↔ False := by
  change Except.error e = (Except.ok r : Result α) ↔ False
  simp

private theorem observe_sound (h : observe depth a = .ok v) : TypeView.Observes a v := by
  unfold observe at h
  split at h
  · contradiction
  rw [pure_ok] at h
  subst v
  exact TypeView.view_sound (by assumption)

private theorem allows_sound (h : allows c a need = .ok ()) : Allows c a need := by
  unfold allows at h
  split at h
  · split at h <;> contradiction
  split at h
  · contradiction
  unfold Allows
  grind [reusable_sound]

private theorem supply_sound (h : supply n c x need = .ok ()) : Supplies c x need := by
  induction n generalizing c x with
  | zero => contradiction
  | succ n ih =>
    rw [supply] at h
    split at h
    · have he : need = {} := by grind
      rw [he]
      exact .trivial
    simp only [bind_ok] at h
    obtain ⟨v,hv,h⟩ := h
    split at h
    · exact .family (observe_sound hv) (ih h)
    · exact .direct (observe_sound hv) (allows_sound h)

private theorem binder_sound {b : Binder} {a : Expr} {u : Universe}
    (h : validBinder fuel c b a u = .ok ()) : Admitted c b a u := by
  simp only [validBinder, bind_ok] at h
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, observe_sound hv, ?_⟩
  split at h
  · contradiction
  split at h
  · contradiction
  refine ⟨by grind, by grind, ?_⟩
  cases u with
  | prop => exact .inl rfl
  | type i =>
    rw [show (Universe.type i != Universe.prop) = true from rfl, Bool.and_true] at h
    exact .inr (allows_sound h)

private theorem arg_pos {b : Binder} (h : argument fuel c p b a = .ok q) :
    Positioned c p b a q := by
  simp only [argument, bind_ok] at h
  obtain ⟨v, hv, h⟩ := h
  split at h
  · contradiction
  rw [pure_ok] at h
  subst q
  refine ⟨v, observe_sound hv, ?_, by grind⟩
  unfold route Argument
  cases b.phase <;> simp [← family_iff] <;> grind

private theorem lookup_sound {c : Ctx} {p i r}
    (h : lookupLocal c p i = .ok r) :
    HasType c p (.var i) r.ty (demand r.uses) := by
  unfold lookupLocal at h
  split at h
  · rename_i b a entry
    simp only at h
    split at h
    · contradiction
    split at h
    · contradiction
    rw [pure_ok] at h
    subst r
    have same : demand (if b.usage == .linear then [i] else []) = charge b i := by
      funext j
      cases hb : b.usage <;> simp [demand, charge, hb, List.count_singleton] <;> grind
    simp only [same]
    apply HasType.var entry
    simp [Access]
    grind
  · contradiction

private theorem domain_sound {c a} {r : Info} {u} (ha : HasType c .index a r.ty (demand r.uses))
    (h : Info.universe r = .ok u) : HasType c .index a (.sort u) zero := by
  have eq : r.ty = .sort u := by
    unfold Info.universe at h
    split at h
    · rw [pure_ok] at h; subst u; assumption
    · contradiction
  rw [ha.index_zero rfl, eq] at ha
  exact ha

private theorem unbind_sound {b : Binder} {r : Info} {xs}
    (h : r.unbind b = .ok xs) :
    (b.usage = .linear → demand r.uses 0 = 1) ∧
    demand xs = fun i => demand r.uses (i+1) := by
  simp only [Info.unbind] at h
  split at h
  · contradiction
  rw [pure_ok] at h
  subst xs
  exact ⟨by unfold demand; grind, demand_unbind _⟩

private theorem demand_add (xs ys : List Nat) :
    demand (xs ++ ys) = add (demand xs) (demand ys) := by
  funext i
  simp [demand, add]

private theorem transfer_sound (h : transfer fuel c b x xs = .ok ()) :
    Transfer c b x (demand xs) := by
  unfold transfer at h
  split at h
  · contradiction
  exact ⟨by rw [demand_zero]; grind, supply_sound h⟩

private theorem expect_sound (term : HasType c p e a d)
    (h : expectType p allowed e a t form = .ok ())
    (formed : ∀ u, form () = .ok u → HasType c .index t (.sort u) zero) :
    HasType c p e t d := by
  unfold expectType at h
  split at h
  · have : a = t := by grind
    exact this ▸ term
  split at h
  · contradiction
  simp only [bind_ok] at h
  obtain ⟨u,hu,_⟩ := h
  have hp : p = .run := by grind
  subst p
  exact .restrict term (Call.accepts_sound (by grind)) (formed u hu)

private theorem infer_sound {c : Ctx} {p e r depth} (h : infer depth c p e = .ok r) :
    HasType c p e r.ty (demand r.uses) := by
  induction depth generalizing c p e r with
  | zero => rw [infer] at h; contradiction
  | succ fuel ih =>
    have rechecked (a : Expr) (u : Universe)
        (hu : (do (← infer fuel c .index a).universe) = .ok u) :
        HasType c .index a (.sort u) zero := by
      simp only [bind_ok] at hu
      obtain ⟨r,hr,h⟩ := hu
      exact domain_sound (ih hr) h
    cases e with
    | sort u =>
      cases u <;> cases p <;> simp [infer, pure_ok] at h <;> first | contradiction | subst r; exact .sort
    | const n =>
      simp only [infer] at h
      split at h
      · contradiction
      split at h
      · contradiction
      rw [pure_ok] at h
      subst r
      have : p = .index := by grind
      have hn : n = "Nat" := by grind
      subst p n
      exact .nat
    | var => rw [infer] at h; exact lookup_sound h
    | letE => rw [infer] at h; contradiction
    | pi k b a t =>
      rw [infer] at h
      split at h
      · contradiction
      have : p = .index := by grind
      subst p
      simp only [bind_ok] at h
      obtain ⟨ra, ha, u, hu, ⟨⟩, hb, rt, ht, v, hv, h⟩ := h
      split at h
      · contradiction
      rw [pure_ok] at h
      subst r
      have hs : productSort u v = product u v := by
        cases u <;> cases v <;> simp [productSort, level, product]
      simp only [hs]
      exact .pi (domain_sound (ih ha) hu) (binder_sound hb)
        (domain_sound (ih ht) hv) (by grind)
    | sigma b s a t =>
      rw [infer] at h
      split at h
      · contradiction
      have : p = .index := by grind
      subst p
      simp only [bind_ok, pure_ok] at h
      obtain ⟨ra,ha,u,hu,⟨⟩,hb,rt,ht,v,hv,⟨⟩,hs,rfl⟩ := h
      have eq : level = rank := by funext w; cases w <;> rfl
      simp only [eq]
      exact .sigma (domain_sound (ih ha) hu) (binder_sound hb)
        (domain_sound (ih ht) hv) (binder_sound hs)
    | pair ann x y =>
      cases ann <;> rw [infer] at h <;> try contradiction
      rename_i b s a t
      simp only [bind_ok, pure_ok] at h
      obtain ⟨ra,ha,v,hv,q,hq,rx,hx,⟨⟩,ex,⟨⟩,supX,w,hw,ry,hy,⟨⟩,ey,⟨⟩,supY,rfl⟩ := h
      have dx := expect_sound (ih hx) ex (rechecked _)
      have dy := expect_sound (ih hy) ey (rechecked _)
      simp only [demand_add]
      exact .pair (domain_sound (ih ha) hv) (arg_pos hq) dx (transfer_sound supX)
        (arg_pos hw) dy (transfer_sound supY)
    | unpack x body =>
      simp only [infer, bind_ok] at h
      obtain ⟨rx,hx,h⟩ := h
      split at h
      · rename_i b s a t he
        simp only [bind_ok] at h
        obtain ⟨ry,hy,tail,ht,outer,ho,h⟩ := h
        split at h
        · contradiction
        have er : rename (· + 2) (rename (· - 2) ry.ty) = ry.ty := by grind
        rw [pure_ok] at h
        subst r
        have dx := ih hx
        have dy := ih hy
        rw [he] at dx
        rw [← er] at dy
        obtain ⟨ps,es⟩ := unbind_sound ht
        obtain ⟨pb,eb⟩ := unbind_sound ho
        simp only [es] at pb eb
        simp only [demand_add, eb]
        exact .unpack dx dy pb ps
      · contradiction
    | lam b a t =>
      simp only [infer, bind_ok, pure_ok] at h
      obtain ⟨ra, ha, u, hu, ⟨⟩, hb, rt, ht, xs, hx, raTy, hTy, v, hv, rfl⟩ := h
      obtain ⟨paid, tail⟩ := unbind_sound hx
      simp only [tail]
      apply HasType.lam (domain_sound (ih ha) hu) (binder_sound hb) (ih ht) (domain_sound (ih hTy) hv) paid
      rw [← tail, demand_zero]
      cases xs <;> simp
    | app f x =>
      simp only [infer, bind_ok] at h
      obtain ⟨rf,hf,h⟩ := h
      split at h
      · rename_i k b a t he
        simp only [bind_ok, pure_ok] at h
        obtain ⟨q,hq,rx,hx,⟨⟩,ex,⟨⟩,supX,rfl⟩ := h
        have df := ih hf
        rw [he] at df
        have dx := expect_sound (ih hx) ex (rechecked _)
        simp only [demand_add]
        exact HasType.app df (arg_pos hq) dx (transfer_sound supX)
      · contradiction

theorem formation_sound {a u depth} (h : formation a depth = .ok u) :
    HasType [] .index a (.sort u) zero := by
  simp only [formation, bind_ok] at h
  obtain ⟨r, hr, hu⟩ := h
  exact domain_sound (infer_sound hr) hu

theorem check_sound {p e a depth} (h : check p e a depth = .ok ()) : Closed p e a := by
  simp only [check, bind_ok] at h
  obtain ⟨u, hu, v, hv, h⟩ := h
  split at h
  · contradiction
  simp only [bind_ok] at h
  obtain ⟨r, hr, ⟨⟩, he, h⟩ := h
  split at h
  · contradiction
  have noUses : demand r.uses = zero := (demand_zero _).mpr (by grind)
  have deriv := expect_sound (infer_sound hr) he (by
    intro w hw
    rw [pure_ok] at hw
    exact hw ▸ formation_sound hu)
  rw [noUses] at deriv
  exact ⟨u, formation_sound hu, ⟨v, observe_sound hv, by grind⟩, deriv⟩

end Yuta.Check
