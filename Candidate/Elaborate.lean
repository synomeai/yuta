import Candidate.Check
import Candidate.Reduction

/-! R4. Certify type computation before entering the exact core.
    A certificate always names the elaborated expression. -/
namespace Yuta.Pilot.Elab
open Expr Conversion Checker

def nextStep : (a : Expr) → Option {v // Step a v}
  | .pi k b dom body => do
    let t ← nextStep body
    return ⟨.pi k b dom t.val,.result t.property⟩
  | e => do
    let t ← reduce e
    return ⟨_,.head t.property⟩

def normalize (fuel : Nat) (a : Expr) : Result {t // Path a t} := do
  match nextStep a with
  | none => return ⟨a,.refl⟩
  | some v =>
    match fuel with
    | 0 => throw .exhausted
    | k+1 =>
      let rest ← normalize k v.val
      return ⟨rest.val,.step v.property rest.property⟩

-- Comparison gives a common reduct, not a transport rule for inhabitants.
structure Join (a b : Expr) where
  term : Expr
  left : Path a term
  right : Path b term

def compareTypes (fuel : Nat) (a b : Expr) : Result (Join a b) := do
  if h : a = b then return ⟨b,h ▸ Path.refl,.refl⟩
  let l ← normalize fuel a
  let r ← normalize fuel b
  if eq : l.val = r.val then
    return ⟨r.val,eq ▸ l.property,r.property⟩
  else throw .mismatch

def Join.flip (j : Join a b) : Join b a := ⟨_,j.right,j.left⟩

theorem Join.transitive (i : Join a b) (j : Join b c) : Nonempty (Join a c) := by
  rcases i.right.prefix j.left with h | h
  · exact ⟨⟨_,i.left.append h,j.right⟩⟩
  · exact ⟨⟨_,i.left,j.right.append h⟩⟩

theorem Join.allowed (j : Join a b) (l : Has g a (.sort u) []) (r : Has g b (.sort u) []) :
    Allowed g param a u ↔ Allowed g param b u :=
  (allowedPath j.left l).trans (allowedPath j.right r).symm

theorem Join.sub (j : Join a b) (σ : Sub) :
    ∃ z, Path (subst σ a) z ∧ Path (subst σ b) z :=
  ⟨_,pathSub j.left σ,pathSub j.right σ⟩

-- Each changed annotation has first been checked in its actual context.
inductive Maps : Ctx → Code → Expr → Prop where
  | sort : Maps g (.sort v) (.sort v)
  | nat : Maps g .nat (.const "Nat")
  | var : Maps g (.var i) (.var i)
  | compute : Maps g c a → Has g a (.sort u) [] → Path a t → Maps g c t
  | pi : Maps g c a → Maps ((b,a)::g) r t → Maps g (.pi k b c r) (.pi k b a t)
  | lam : Maps g c a → Maps ((b,a)::g) r t → Maps g (.lam k b c r) (.lam b a t)
  | app : Maps g c a → Maps g r t → Maps g (.app c r) (.app a t)
  | sigma : Maps g c a → Maps ((b,a)::g) r t → Maps g (.sigma b s c r) (.sigma b s a t)
  | pair : Maps g c a → Maps g l x → Maps g r y → Maps g (.pair c l r) (.pair a x y)
  | unpack : Maps g c x → Maps g z a → Has g x (.sigma b s p q) d →
      Maps ((s,q)::(b,p)::g) r t → Maps g (.unpack c z r) (.unpack x t)

structure Built (g : Ctx) (c : Code) where
  term : Expr
  checked : Checked g term
  origin : Maps g c term

structure Annotation (g : Ctx) (c : Code) where
  term : Expr
  level : Universe
  formation : Has g term (.sort level) []
  origin : Maps g c term

variable {g : Ctx} {c : Code}

def annotation (fuel : Nat) (v : Built g c) : Result (Annotation g c) := do
  let u ← asSort v.checked
  let t ← normalize fuel v.term
  return ⟨t.val,u.val,(path (c := .value) t.property u.property).1,
    .compute v.origin u.property t.property⟩

-- A type supplied as an erased parameter may itself be an alias.
-- No term of computational type is reduced here.
def typeArg (fuel : Nat) (b : Binder) (v : Built g c) : Result (Built g c) := do
  match v.checked.ty, v.checked.uses with
  | .sort _, [] =>
    if b.phase = .erase then
      let a ← annotation fuel v
      return ⟨a.term,⟨.sort a.level,[],a.formation,none,⟨_,rfl⟩⟩,a.origin⟩
    else return v
  | _,_ => return v

def build (fuel : Nat) (g : Ctx) (wf : Well g) : (c : Code) → Result (Built g c)
  | .sort u => do return ⟨_,← infer fuel g wf (.sort u),.sort⟩
  | .nat => do return ⟨_,← infer fuel g wf .nat,.nat⟩
  | .var i => do return ⟨_,← infer fuel g wf (.var i),.var⟩
  | .pi k b a t => do
    let l ← annotation fuel (← build fuel g wf a)
    let ok ← allowed fuel g b l.term l.level
    let r ← annotation fuel (← build fuel ((b,l.term)::g) (.bind wf l.formation ok.down) t)
    return ⟨.pi k b l.term r.term,⟨.sort (product l.level r.level),[],
      .pi l.formation ok.down r.formation,none,⟨_,rfl⟩⟩,.pi l.origin r.origin⟩
  | .lam k b a e => do
    let l ← annotation fuel (← build fuel g wf a)
    let ok ← allowed fuel g b l.term l.level
    let body ← build fuel ((b,l.term)::g) (.bind wf l.formation ok.down) e
    let r ← close wf k b l.formation ok.down body.checked
    return ⟨_,r,.lam l.origin body.origin⟩
  | .app f x => do
    let fn ← build fuel g wf f
    let arg ← build fuel g wf x
    let .pi _ b dom _ := fn.checked.ty | throw .expectedPi
    let arg ← typeArg fuel b arg
    -- A new redex can appear only after instantiating a dependent family.
    -- Report that boundary separately from a genuine structural mismatch.
    if arg.checked.ty ≠ dom then
      let _ ← compareTypes fuel arg.checked.ty dom
      throw .conversionRequired
    let r ← invoke fuel fn.checked arg.checked
    return ⟨_,r,.app fn.origin arg.origin⟩
  | .sigma b s a t => do
    let l ← annotation fuel (← build fuel g wf a)
    let ok ← allowed fuel g b l.term l.level
    let r ← annotation fuel (← build fuel ((b,l.term)::g) (.bind wf l.formation ok.down) t)
    let right ← allowed fuel ((b,l.term)::g) s r.term r.level
    return ⟨.sigma b s l.term r.term,⟨.sort (sumSort l.level r.level),[],
      .sigma l.formation ok.down r.formation right.down,none,⟨_,rfl⟩⟩,.sigma l.origin r.origin⟩
  | .pair ann x y => do
    let a ← annotation fuel (← build fuel g wf ann)
    let .sigma b s _ _ := a.term | throw .expectedSigma
    let l ← typeArg fuel b (← build fuel g wf x)
    let r ← typeArg fuel s (← build fuel g wf y)
    let v ← buildPair fuel a.term a.formation l.checked r.checked
    return ⟨_,v,.pair a.origin l.origin r.origin⟩
  | .unpack pkg z body => do
    let p ← build fuel g wf pkg
    let a ← annotation fuel (← build fuel g wf z)
    match h : p.checked.ty with
    | .sigma b s dom fam =>
      have src : Has g p.term (.sigma b s dom fam) p.checked.uses := h ▸ p.checked.sound
      let v ← build fuel ((s,fam)::(b,dom)::g) (extendSigma wf src) body
      let checked ← finishSplit p.checked src a.formation v.checked
      return ⟨_,checked,.unpack p.origin a.origin src v.origin⟩
    | _ => throw .expectedSigma

-- Never attach the core certificate to the unelaborated source.
structure Artifact (c : Code) where
  term : Expr
  ty : Expr
  output : Output [] term
  origin : Maps [] c term
  sound : Accept [] term ty

def check (fuel : Nat) (c : Code) : Result (Artifact c) := do
  let v ← build fuel [] .nil c
  if z : v.checked.uses = [] then
    return ⟨v.term,v.checked.ty,v.checked.output,v.origin,
      .nil,_,v.checked.sound,List.Perm.of_eq z⟩
  else throw .usage

-- If a Pi is already visible, no computation here may change its
-- calling convention, requirements, or argument type.
theorem piPath (p : Path (.pi k b a t) v) :
    ∃ r, v = .pi k b a r ∧ Path t r := by
  generalize eq : Expr.pi k b a t = start at p
  induction p generalizing t with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step s _ ih =>
    cases eq
    cases s with
    | head w => cases w
    | result w =>
      obtain ⟨r,h,q⟩ := ih rfl
      exact ⟨r,h,.step w q⟩

theorem sameContract (l : Path (.pi k b a t) v) (r : Path (.pi j s x y) v) :
    k = j ∧ b = s ∧ a = x := by
  obtain ⟨_,e,_⟩ := piPath l
  obtain ⟨_,f,_⟩ := piPath r
  cases e.symm.trans f
  exact ⟨rfl,rfl,rfl⟩

end Yuta.Pilot.Elab
