import research.Declarations.Filling
import research.Declarations.Lazy

/-! A checker for one column of declarations. Next to the kernel of UK2 there
are three changes: conversion unfolds the bodies that a view shows where names
do not settle it, a constant may claim that its values can be copied, and a constant of mode `index` may have
a body. What is accepted is a `Column`. -/
namespace Decl
open UK2 UK3
open YutaUsage (Mode Fits)

abbrev Claims := List (String × Nat)

/-- The constants of a column that claim to be copyable, with the number of their arguments. -/
def claims : List Item → Claims
  | [] => []
  | .const a (some n)::s => (a.name,n)::claims s
  | _::s => claims s

/-- `t` applied to `n` more arguments is a constant with its claim. -/
def claimed (cl : Claims) : Expr → Nat → Bool
  | .global id,n => cl.lookup id == some n
  | .app f _,n => claimed cl f (n+1)
  | _,_ => false

def shares (data : List String) (cl : Claims) (δ : Bodies) : Nat → Expr → Bool
  | 0,_ => false
  | n+1,t => match weak δ limit t with
    | .univ _ | .pi .many .. => true
    | .fam id _ => data.contains id
    | .sigma b c a e => (b == .index || shares data cl δ n a) && (c == .index || shares data cl δ n e)
    | t => claimed cl t 0

section
variable (d : Env) (cl : Claims) (θ : SigMap) (δ : Bodies)

/-- What a type is at its head. -/
def head (t : Expr) : E Expr := .ok (weak δ limit t)

def validate (b : Binder) (data : List String := d.data) : E Unit := do
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    unless shares data cl δ 1000 b.ty do throw "sharing requires evidence"

/-- The universe that a motive with `n` indices lands in. -/
def landing : Nat → Expr → Nat
  | n,t => match n,weak δ limit t with
    | n+1,.pi _ _ _ t => landing n t
    | 0,.pi _ _ _ t => match weak δ limit t with | .univ l => l | _ => 0
    | _,_ => 0

def checkArgs (check : Bool → Expr → E Info) (active : Bool) : List Expr → List Binder → List Expr → E Uses
  | _,[],[] => return fun _ => 0
  | seen,b::bs,x::xs => do
    let p ← check (active && b.mode.consumes) x
    equal θ δ p.ty (UK2.subst seen b.ty)
    let rest ← checkArgs check active (x::seen) bs xs
    return fun i => b.scale (p.use i) + rest i
  | _,_,_ => throw "arity"

def level (a : Expr) : E Nat := do
  let .univ l ← head δ a | throw "expected universe"
  return l

def infer : Nat → Bool → Ctx → Expr → E Info
  | 0,_,_,_ => throw checkingExhausted
  | n+1,active,g,t => do
    let check := infer n active g
    let args := checkArgs θ δ (fun live => infer n live g) active []
    let sortOf := fun ctx a => do level δ (← infer n false ctx a).ty
    match t with
    | .var i =>
      let some b := g[i]? | throw "unbound index"
      return ⟨lift (i+1) b.ty,fun j => if active && i == j then 1 else 0⟩
    | .global id =>
      let some (e,i) := d.globals.zipIdx.find? (fun (e,_) => e.name == id) | throw "unknown global"
      return ⟨e.binding.ty,fun j => if active && j == g.length+i then 1 else 0⟩
    | .univ l => return {ty := .univ (l+1)}
    | .pi _ b a e =>
      let l ← sortOf g a
      validate d cl δ ⟨b,a⟩
      let r ← sortOf (⟨b,a⟩::g) e
      return {ty := .univ (max l r)}
    | .sigma b c a e =>
      let l ← sortOf g a
      validate d cl δ ⟨b,a⟩
      let r ← sortOf (⟨b,a⟩::g) e
      validate d cl δ ⟨c,e⟩
      return {ty := .univ (max l r)}
    | .lam k b a e =>
      let _ ← sortOf g a
      validate d cl δ ⟨b,a⟩
      let p ← infer n active (⟨b,a⟩::g) e
      (Binder.mk b a).close active (p.use 0)
      unless !(active && k == .many) || (resources d g).zipIdx.all fun (c,i) =>
        c.mode.weight.get 0 == .many || (p.use (i+1)).get 0 == 0 do throw "capture"
      return ⟨.pi k b a p.ty,fun i => p.use (i+1)⟩
    | .app f x =>
      let p ← check f
      let .pi _ b a e ← head δ p.ty | throw "expected pi"
      let uses ← args [⟨b,a⟩] [x]
      return ⟨UK2.subst [x] e,fun i => p.use i + uses i⟩
    | .pack s x y =>
      let _ ← sortOf g s
      let .sigma b c a e ← head δ s | throw "expected sigma"
      return ⟨s,← args [⟨b,a⟩,⟨c,e⟩] [x,y]⟩
    | .split x m e =>
      let p ← check x
      let .sigma b c a u ← head δ p.ty | throw "expected pair"
      let _ ← sortOf (.index p.ty::g) m
      let q ← infer n active (⟨c,u⟩::⟨b,a⟩::g) e
      equal θ δ q.ty (exposePair p.ty m)
      (Binder.mk b a).close active (q.use 1)
      (Binder.mk c u).close active (q.use 0)
      return ⟨UK2.subst [x] m,fun i => p.use i + q.use (i+2)⟩
    | .fam id xs =>
      let f ← family d id
      let _ ← checkArgs θ δ (fun live => infer n live g) false [] (f.indices.map Binder.index) xs
      return {ty := .univ 0}
    | .intro id j xs =>
      let f ← family d id
      let some row := f.rows[j]? | throw "invalid constructor"
      let u ← args (row.fields.map (Field.binding id)) xs
      return ⟨.fam id (row.result.map (UK2.subst xs.reverse)),u⟩
    | .elim id routes m bs x =>
      let f ← family d id
      unless routes.length == f.rows.length && bs.length == f.rows.length do throw "coverage"
      let p ← infer n false g m
      equal θ δ p.ty (motiveTy id f (landing δ f.indices.length p.ty))
      let p ← check x
      let .fam k ix ← head δ p.ty | throw "expected family"
      unless k == id do throw "wrong subject"
      let plans ← ((f.rows.zipIdx).zip (routes.zip bs)).mapM fun ((row,j),(bits,b)) => do
        let scope ← branchScope id row bits m
        let q ← check b
        equal θ δ q.ty (scope.expected id j row m)
        return (scope.recursive,q)
      return ⟨apps m (ix ++ [x]),fun i => p.use i + charge plans i⟩
end

/-! Declarations -/

section
variable (d : Env) (cl : Claims) (θ : SigMap) (δ : Bodies)

def indices : Ctx → List Expr → E Unit
  | _,[] => return
  | g,a::as => do
    equal θ δ (← infer d cl θ δ limit false g a).ty (.univ 0)
    indices (.index a::g) as

def fields (key : String) (f : Family) (share : Bool) (result : List Expr) : Ctx → List Field → E Unit
  | g,[] => do
    let _ ← checkArgs θ δ (fun live => infer d cl θ δ limit live g) false [] (f.indices.map Binder.index) result
  | g,.stored b::fs => do
    equal θ δ (← infer d cl θ δ limit false g b.ty).ty (.univ 0)
    validate d cl δ b
    if share && b.mode != .index then
      unless shares d.data cl δ 1000 b.ty do throw "opaque resource in data"
    fields key f share result (b::g) fs
  | g,.child m ix::fs => do
    let _ ← checkArgs θ δ (fun live => infer d cl θ δ limit live g) false [] (f.indices.map Binder.index) ix
    validate d cl δ ⟨m,.fam key ix⟩ (if share then key::d.data else d.data)
    fields key f share result (⟨m,.fam key ix⟩::g) fs

/-- With `n` more arguments, `t` is a type whose values can be copied. -/
def everywhere (data : List String) : Nat → Expr → Bool
  | 0,t => shares data cl δ 1000 t
  | n+1,t => match weak δ limit t with
    | .lam _ _ _ t => everywhere data n t
    | t => claimed cl t (n+1)

/-- A type former `Δ → Type` with `n` arguments. -/
def former : Nat → Expr → Bool
  | n,t => match n,weak δ limit t with
    | 0,.univ 0 => true
    | n+1,.pi _ _ _ t => former n t
    | _,_ => false

/-- Which condition an experiment leaves out. -/
inductive Mutation where
  | none | noClaim | liveLaw | noStored
  deriving BEq, Repr

def fresh (key : String) : Bool := !(d.globals.any (·.name == key) || (d.families.lookup key).isSome)

/-- What an entry must satisfy over the older ones, seen through `θ`. -/
def accept (mu : Mutation := .none) : Item → E Unit
  | .data key share f => do
    unless fresh d key do throw "duplicate name"
    unless familyScoped key f do throw "unbound declaration variable"
    indices d cl θ δ [] f.indices
    f.rows.forM fun row => fields d cl θ δ key f (share && mu != .noStored) row.result [] row.fields
  | .const a share => do
    unless fresh d a.name do throw "duplicate name"
    let _ ← level δ (← infer d cl θ δ limit false [] a.binding.ty).ty
    validate d cl δ a.binding
    if let some n := share then unless former δ n a.binding.ty do throw "only a type can be shared"
    if let some t := body a then
      let p ← infer d cl θ δ limit a.binding.mode.consumes [] t
      equal θ δ p.ty a.binding.ty
      unless mu == .liveLaw || (resources d []).zipIdx.all fun (b,i) =>
        (p.use i).get 0 == 0 || (b.mode.weight.get 0 == .many && decide (Fits b.mode (p.use i))) do throw "global capture"
      if let some n := share then
        unless mu == .noClaim || everywhere cl δ d.data n t do throw "the type holds a resource"
end

/-- An entry as a view shows it. -/
def mask (p : String → Bool) (a : Entry) : Entry := if p a.name then a else {a with source := .external}

/-- The view that shows the bodies of `p`. -/
def sight (p : String → Bool) (es : List Entry) : SigMap := full (es.map (mask p))

/-! Soundness -/

section
variable {p : String → Bool}

@[simp] theorem maskName (a : Entry) : (mask p a).name = a.name := by unfold mask; split <;> rfl
@[simp] theorem maskBinding (a : Entry) : (mask p a).binding = a.binding := by unfold mask; split <;> rfl
theorem maskBody (a : Entry) : body (mask p a) = if p a.name then body a else none := by
  unfold mask; split <;> simp [body]
theorem maskSome {a : Entry} {x} (h : body (mask p a) = some x) : body a = some x := by
  rw [maskBody] at h; split at h
  · exact h
  · contradiction

theorem sightBody {k x} : ∀ {es}, bodyOf (es.map (mask p)) k = some x → bodyOf es k = some x
  | [],h => by simp [bodyOf] at h
  | a::es,h => by
    simp only [List.map_cons,bodyOf,maskName] at h ⊢
    split
    · rename_i n; rw [ite_eq_left n] at h; exact maskSome h
    · rename_i n; rw [ite_eq_right n] at h; exact sightBody h

theorem maskFresh {es k} : Delta.Fresh (es.map (mask p)) k ↔ Delta.Fresh es k := by simp [Delta.Fresh]

theorem maskOrder {es} (o : Ordered es) : Ordered (es.map (mask p)) := by
  have w : ∀ {es t}, Within es t → Within (es.map (mask p)) t := fun h k f => h k (maskFresh.mp f)
  induction o with
  | nil => exact .nil
  | cons _ f t b ih =>
    exact .cons ih (by simpa using maskFresh.mpr f) (by simpa using w t) fun x e => w (b x (maskSome e))

theorem Column.sight {s} (h : Column s) (p) : View (env s).globals (sight p (env s).globals) := by
  have cl : (Decl.sight p (env s).globals).Closed := by
    unfold Decl.sight
    induction h with
    | empty => exact fun k s => runGlobal _ _
    | data _ _ _ _ _ _ ih => exact ih
    | @const s θ a share l h _ _ _ b _ ih =>
      intro k r
      simp only [env,List.map_cons]
      rw [full]
      split
      · rename_i t e
        simp only [maskName]
        by_cases q : k = a.name
        · simp only [q,ite_true]
          exact SigMap.keepsClosed ih (fun s => (b t (maskSome e)).bound s) r
        · simp only [q,ite_false]
          exact ih k r
      · exact ih k r
  have v := fullView (maskOrder (p := p) h.ordered.1) cl
  refine ⟨v.fam,v.closed,fun k => ?_⟩
  rcases v.glob k with e | ⟨t,e,q⟩
  · exact .inl e
  · exact .inr ⟨t,sightBody e,q⟩
end

variable {d : Env} {cl : Claims} {θ : SigMap} {δ : Bodies} {n : Nat}

/-- The bodies of `p`, numbered by age. -/
def bodies (p : String → Bool) : List Entry → Bodies
  | [],_ => none
  | a::es,k => if a.name = k then (if p k then (body a).map (es.length,·) else none) else bodies p es k

theorem bodiesOf {p : String → Bool} {k i t} : ∀ {es}, bodies p es k = some (i,t) → bodyOf (es.map (mask p)) k = some t
  | [],h => by simp [bodies] at h
  | a::es,h => by
    simp only [bodies,List.map_cons,bodyOf,maskName] at h ⊢
    split
    · rename_i n
      rw [ite_eq_left n] at h
      split at h
      · rename_i q
        obtain ⟨t',e,r⟩ := Option.map_eq_some_iff.mp h
        cases r
        rw [maskBody,n,ite_eq_left q,e]
      · contradiction
    · rename_i n; rw [ite_eq_right n] at h; exact bodiesOf h

theorem Column.reads {s} (h : Column s) (p) : Reads (Decl.sight p (env s).globals) (bodies p (env s).globals) :=
  ⟨(h.sight p).closed,fun _ _ _ e => fullBody (maskOrder h.ordered.1) (bodiesOf e)⟩

theorem headOK {a b} (s : Reads θ δ) (h : head δ a = .ok b) : Same θ a b := by
  cases h; exact weakSame s _ _

theorem levelOK {a l} (s : Reads θ δ) (h : level δ a = .ok l) : Same θ a (.univ l) := by
  unfold level at h
  rw [bindOK] at h
  obtain ⟨v,h,e⟩ := h
  split at e
  · cases e; exact headOK s h
  · contradiction

def Typed (d : Env) (cl : Claims) (θ : SigMap) (δ : Bodies) (n : Nat) := ∀ {live g t p}, infer d cl θ δ n live g t = .ok p → Types d θ g t p.ty
def Counted (d : Env) (cl : Claims) (θ : SigMap) (δ : Bodies) (n : Nat) := ∀ {g t p}, infer d cl θ δ n true g t = .ok p → Costs d θ g t p.use

theorem argsTyped (s : Reads θ δ) (ih : Typed d cl θ δ n) {live g seen bs xs u}
    (ok : checkArgs θ δ (fun l => infer d cl θ δ n l g) live seen bs xs = .ok u) : Insts d θ g seen bs xs := by
  induction bs generalizing seen xs u with
  | nil => cases xs with
    | nil => exact .nil
    | cons => simp [checkArgs,throw] at ok
  | cons b bs rec =>
    cases xs with
    | nil => simp [checkArgs,throw] at ok
    | cons x xs =>
      simp only [checkArgs,bindOK,pureOK] at ok
      obtain ⟨_,a,_,h,_,tail,_⟩ := ok
      exact .cons (.conv (ih a) (equalSame s h)) (rec tail)

theorem armsTyped (s : Reads θ δ) (ih : Typed d cl θ δ n) {live g key m plans} {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d cl θ δ n live g x.2.2
      equal θ δ q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : Arms d θ g key m cs := by
  induction cs generalizing plans with
  | nil => exact .empty
  | cons x xs rec =>
    obtain ⟨⟨row,j⟩,bits,b⟩ := x
    rw [List.mapM_cons] at ok
    simp only [bindOK,pureOK] at ok
    obtain ⟨_,⟨_,scope,_,term,_,eq,_⟩,_,tail,_⟩ := ok
    exact .branch scope (.conv (ih term) (equalSame s eq)) (rec tail)

theorem typed (d : Env) (s : Reads θ δ) (n : Nat) : Typed d cl θ δ n := by
  induction n with
  | zero => intro live g t p h; rw [infer] at h; contradiction
  | succ n ih =>
    intro live g t p h
    cases t <;> simp only [infer,bindOK,pureOK] at h
    case univ => subst p; exact .univ
    case var =>
      split at h
      · rename_i e; cases h; exact .var e
      · contradiction
    case global =>
      split at h
      · rename_i e
        cases h
        have m := List.mem_of_find?_eq_some e
        exact .global (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m)) (eq_of_beq (by simpa using List.find?_some e))
      · contradiction
    case pi =>
      obtain ⟨_,⟨_,a,l⟩,_,_,_,⟨_,b,r⟩,rfl⟩ := h
      exact .pi (.conv (ih a) (levelOK s l)) (.conv (ih b) (levelOK s r))
    case sigma =>
      obtain ⟨_,⟨_,a,l⟩,_,_,_,⟨_,b,r⟩,_,_,rfl⟩ := h
      exact .sigma (.conv (ih a) (levelOK s l)) (.conv (ih b) (levelOK s r))
    case lam =>
      obtain ⟨_,⟨_,a,l⟩,_,_,_,b,_,_,h⟩ := h
      split at h
      · cases h; exact .lam (.conv (ih a) (levelOK s l)) (ih b)
      · contradiction
    case app =>
      obtain ⟨_,a,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .app (ih a) (headOK s ty) (argsTyped s ih u)
      · contradiction
    case pack =>
      obtain ⟨_,⟨_,a,l⟩,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .pack (.conv (ih a) (levelOK s l)) (headOK s ty) (argsTyped s ih u)
      · contradiction
    case split =>
      obtain ⟨_,x,_,ty,h⟩ := h
      split at h
      · simp only [bindOK,pureOK] at h
        obtain ⟨_,⟨_,m,l⟩,_,e,_,eq,_,_,_,_,rfl⟩ := h
        exact .split (ih x) (headOK s ty) (.conv (ih m) (levelOK s l)) (.conv (ih e) (equalSame s eq))
      · contradiction
    case fam =>
      obtain ⟨_,f,_,u,rfl⟩ := h
      exact .fam f (argsTyped s ih u)
    case intro =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i row
        rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .intro f row (argsTyped s ih u)
      · contradiction
    case elim =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,m,_,eq,_,x,_,ty,h⟩ := h
        split at h
        · split at h
          · rename_i key
            have e := eq_of_beq key
            subst_vars
            rw [bindOK] at h
            obtain ⟨_,plans,h⟩ := h
            cases h
            exact .elim f coverage.1 coverage.2 (.conv (ih m) (equalSame s eq)) (ih x) (headOK s ty) (armsTyped s ih plans)
          · contradiction
        · contradiction
      · contradiction

theorem argsCounted (ih : Counted d cl θ δ n) {g seen bs xs u}
    (ok : checkArgs θ δ (fun l => infer d cl θ δ n l g) true seen bs xs = .ok u) :
    Args d θ g (bs.map Binder.mode) xs u := by
  induction bs generalizing seen xs u with
  | nil =>
    cases xs <;> simp [checkArgs] at ok
    cases ok
    exact .nil
  | cons b bs rec =>
    cases xs with
    | nil => simp [checkArgs,throw] at ok
    | cons x xs =>
      simp only [checkArgs,bindOK,pureOK] at ok
      obtain ⟨p,a,_,_,v,h,rfl⟩ := ok
      exact .cons (u := p.use) (fun live => ih (by simpa [live] using a)) (rec h)

theorem armsCounted (ih : Counted d cl θ δ n) {g key m plans} {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d cl θ δ n true g x.2.2
      equal θ δ q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : Choices d θ g key cs (charge plans) := by
  suffices aux : ∀ (zs : Cases) ps, (zs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d cl θ δ n true g x.2.2
      equal θ δ q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok ps → ps ⊆ plans → Choices d θ g key zs (charge plans) from aux _ _ ok (by simp)
  intro zs
  induction zs with
  | nil => intros; exact .empty
  | cons x xs rec =>
    intro ps h sub
    obtain ⟨⟨row,j⟩,bits,b⟩ := x
    rw [List.mapM_cons] at h
    simp only [bindOK,pureOK] at h
    obtain ⟨_,⟨s,scope,q,term,_,_,rfl⟩,_,rest,rfl⟩ := h
    exact .branch scope (ih term) (fun i c => (captureCost (sub (List.mem_cons_self ..)) i c).2)
      (rec _ rest (fun _ mem => sub (List.mem_cons_of_mem _ mem)))

theorem counted (d : Env) (s : Reads θ δ) (n : Nat) : Counted d cl θ δ n := by
  induction n with
  | zero => intro g t p h; rw [infer] at h; contradiction
  | succ n ih =>
    intro g t p h
    cases t <;> simp only [infer,bindOK,pureOK] at h
    case univ => subst p; exact .univ
    case var =>
      split at h
      · rename_i e; cases h; exact .var e
      · contradiction
    case global =>
      split at h
      · rename_i e
        cases h
        have r := Costs.global (θ := θ) (g := g) (List.mem_of_find?_eq_some e) (eq_of_beq (by simpa using List.find?_some e))
        have flip : ∀ i, delta i = (fun j => if true && j == i then 1 else 0) := by
          intro i; funext j; simp [delta]; split <;> split <;> first | rfl | grind
        rw [flip] at r
        exact r
      · contradiction
    case pi => obtain ⟨_,_,_,_,_,_,rfl⟩ := h; exact .pi
    case sigma => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h; exact .sigma
    case lam k b a t =>
      obtain ⟨_,_,_,_,v,body,_,ok,h⟩ := h
      split at h
      · rename_i all
        cases h
        refine .lam (ih body) (closed ok) ?_
        intro m i c found
        subst m
        simp only [Bool.true_and,beq_self_eq_true,Bool.not_true,Bool.false_or,List.all_eq_true] at all
        have := all (c,i) (List.mem_zipIdx_iff_getElem?.mpr found)
        change _ ∨ (v.use (i+1)).get 0 = 0
        simpa using this
      · contradiction
    case app =>
      obtain ⟨_,a,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .app (typed d s n a) (headOK s ty) (ih a) (argsCounted ih u)
      · contradiction
    case pack =>
      obtain ⟨_,_,_,ty,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .pack (headOK s ty) (argsCounted ih u)
      · contradiction
    case split =>
      obtain ⟨_,x,_,ty,h⟩ := h
      split at h
      · simp only [bindOK,pureOK] at h
        obtain ⟨_,_,_,e,_,_,_,l,_,r,rfl⟩ := h
        exact .split (typed d s n x) (headOK s ty) (ih x) (ih e) (closed l) (closed r)
      · contradiction
    case fam => obtain ⟨_,_,_,_,rfl⟩ := h; exact .fam
    case intro =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i row
        rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact .intro f row (argsCounted ih u)
      · contradiction
    case elim =>
      obtain ⟨_,f,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,_,_,_,_,x,_,_,h⟩ := h
        split at h
        · split at h
          · rw [bindOK] at h
            obtain ⟨_,plans,h⟩ := h
            cases h
            exact .elim f coverage.1 coverage.2 (ih x) (armsCounted ih plans)
          · contradiction
        · contradiction
      · contradiction

theorem indicesOK (s : Reads θ δ) : ∀ {as g}, indices d cl θ δ g as = .ok () → IndexTypes d θ g as
  | [],_,_ => trivial
  | _::_,_,h => by
    simp only [indices,bindOK] at h
    obtain ⟨_,i,_,e,h⟩ := h
    exact ⟨.conv (typed d s _ i) (equalSame s e),indicesOK s h⟩

theorem fieldsOK (s : Reads θ δ) {key f share result} : ∀ {fs g}, fields d cl θ δ key f share result g fs = .ok () →
    RowTypes d θ key f result g fs
  | [],_,h => by
    simp only [fields,bindOK] at h
    obtain ⟨_,h,_⟩ := h
    exact argsTyped s (typed d s _) h
  | .stored _::_,_,h => by
    simp only [fields,bindOK] at h
    obtain ⟨_,i,_,e,_,_,h⟩ := h
    refine ⟨.conv (typed d s _ i) (equalSame s e),fieldsOK (share := share) s ?_⟩
    split at h
    · split at h
      · exact h
      · contradiction
    · exact h
  | .child _ _::_,_,h => by
    simp only [fields,bindOK] at h
    obtain ⟨_,i,_,_,h⟩ := h
    exact ⟨argsTyped s (typed d s _) i,fieldsOK s h⟩

theorem freshOK {key} (h : fresh d key = true) : Delta.Fresh d.globals key ∧ d.families.lookup key = none := by
  simp only [fresh,Bool.not_eq_true',Bool.or_eq_false_iff,List.any_eq_false,beq_iff_eq] at h
  exact ⟨h.1,by simpa using h.2⟩

theorem allOK {α : Type} {f : α → E PUnit} : ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [],_ => by simp
  | x::xs,h => by
    change (f x >>= fun _ => xs.forM f) = _ at h
    rw [bindOK] at h
    obtain ⟨_,a,b⟩ := h
    exact List.forall_mem_cons.mpr ⟨a,allOK b⟩

/-- What the checker accepts, in any view of the older entries, is a column. -/
theorem Column.accept {s x} (h : Column s) (v : View (env s).globals θ) (t : Reads θ δ)
    (ok : accept (env s) cl θ δ .none x = .ok ()) :
    Column (x::s) := by
  cases x with
  | data key share f =>
    simp only [Decl.accept] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i new sc
    rw [bindOK] at ok
    obtain ⟨_,ix,rows⟩ := ok
    exact .data h v (freshOK new).2 sc (indicesOK t ix) fun row m => fieldsOK t (allOK rows row m)
  | const a share =>
    simp only [Decl.accept] at ok
    split at ok <;> try contradiction
    rename_i new
    simp only [bindOK] at ok
    obtain ⟨p,i,l,e,_,_,ok⟩ := ok
    have rest : ∀ x, body a = some x → Types (env s) θ [] x a.binding.ty ∧
        (a.binding.mode.consumes = true → ∃ u, Costs (env s) θ [] x u ∧ Usage.Upper (resources (env s) []) u) := by
      intro x q
      rw [q] at ok
      have ok : ∃ p, infer (env s) cl θ δ limit a.binding.mode.consumes [] x = .ok p ∧ equal θ δ p.ty a.binding.ty = .ok () ∧
          ((resources (env s) []).zipIdx.all fun (b,i) =>
            (p.use i).get 0 == 0 || (b.mode.weight.get 0 == .many && decide (Fits b.mode (p.use i)))) = true := by
        split at ok
        · split at ok
          · simp only [bindOK] at ok
            obtain ⟨p,i,_,e,ok⟩ := ok
            split at ok
            · rename_i all; exact ⟨p,i,e,by simpa [show (Mutation.none == Mutation.liveLaw) = false from rfl] using all⟩
            · contradiction
          · contradiction
        · simp only [bindOK] at ok
          obtain ⟨p,i,_,e,ok⟩ := ok
          split at ok
          · rename_i all; exact ⟨p,i,e,by simpa [show (Mutation.none == Mutation.liveLaw) = false from rfl] using all⟩
          · contradiction
      obtain ⟨p,i,e,all⟩ := ok
      refine ⟨.conv (typed _ t _ i) (equalSame t e),fun use => ⟨p.use,counted _ t _ (use ▸ i),?_⟩⟩
      intro j b found
      have := (List.all_eq_true.mp all) (b,j) (List.mem_zipIdx_iff_getElem?.mpr found)
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at this
      rcases this with z | ⟨m,_⟩
      · rw [z]; exact Nat.zero_le _
      · rw [m]; cases (p.use j).get 0 <;> decide
    exact .const h v (freshOK new).1 (.conv (typed _ t _ i) (levelOK t e)) (fun x q => (rest x q).1) fun x q => (rest x q).2

#print axioms typed
#print axioms counted
#print axioms Column.sight
#print axioms Column.accept
end Decl
