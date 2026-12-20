import research.ConvertSimulation

/-! R4c. A proof-producing checker for the unchanged raw input.
    No descent through Pi results in the conversion algorithm. -/
namespace Yuta.Pilot.R4.Check
open Expr Gate Checker
open Conversion (position hidden)
variable {g : Ctx} {e a t x y : Expr} {d : Bag}

theorem reducible (h : Head a t) : ∃ z, (reduce a).map Subtype.val = some z := by
  induction h with
  | beta => exact ⟨_,rfl⟩
  | @left f f' x s ih =>
    obtain ⟨z,eq⟩ := ih
    cases f <;> try cases s
    · exact ⟨_,rfl⟩
    · simp [reduce] at eq ⊢
      grind

structure View (a : Expr) where
  term : Expr
  steps : Spine a term
  stop : Rigid term

def expose (fuel : Nat) (a : Expr) : Result (View a) := do
  match h : reduce a with
  | none =>
    return ⟨a,.refl,by
      intro z s
      obtain ⟨_,eq⟩ := reducible s
      simp [h] at eq⟩
  | some v =>
    match fuel with
    | 0 => throw .exhausted
    | n+1 =>
      let r ← expose n v.val
      return ⟨r.term,.step v.property r.steps,r.stop⟩

theorem viewMeet (l : View a) (r : View t) : Meet a t ↔ l.term = r.term := by
  have p : Meet a l.term := ⟨_,l.steps,.refl⟩
  have q : Meet t r.term := ⟨_,r.steps,.refl⟩
  constructor
  · intro h
    exact rigidMeet l.stop r.stop (trans (sym p) (trans h q))
  · intro h
    rw [h] at p
    exact trans p (sym q)

-- Internal differences below a common outer constructor are not solved
-- by this checker. Never identify two different binding contracts.
def difference : Expr → Expr → Error
  | .pi k b _ _, .pi j s _ _ =>
    if k = j ∧ b = s then .conversionRequired else .mismatch
  | .sigma b s _ _, .sigma c r _ _ =>
    if b = c ∧ s = r then .conversionRequired else .mismatch
  | .app f _, .app f' _ => if f = f' then .conversionRequired else .mismatch
  | _,_ => .mismatch

def compareTypes (fuel : Nat) (a t : Expr) : Except Error (Cert (Meet a t)) := do
  if eq : a = t then return ⟨by subst t; exact ⟨_,.refl,.refl⟩⟩
  let l ← expose fuel a
  let r ← expose fuel t
  if eq : l.term = r.term then return ⟨(viewMeet l r).mpr eq⟩
  else throw (difference l.term r.term)

-- Independent successful exposures, including ones with different budgets,
-- must expose exactly the same term.
theorem exposedUnique (_p : expose n a = .ok l) (_q : expose m a = .ok r) :
    l.term = r.term := by
  exact (viewMeet l r).mp ⟨_,.refl,.refl⟩

theorem follow (p : Spine a t) (v : Deriv g a x d) : Deriv g t x d := by
  induction p with
  | refl => exact v
  | step s _ ih => exact ih (head s v)

-- The common reduct has both sorts. Sort agreement is a theorem of R4b.
theorem convert (v : Deriv g e a d) (l : Form g a) (r : Form g t) (m : Meet a t) :
    Deriv g e t d := by
  obtain ⟨_,p⟩ := l
  obtain ⟨_,q⟩ := r
  obtain ⟨z,s,u⟩ := m
  cases (agreement (follow s p) (follow u q)).sortEq
  exact .conv v p q ⟨z,s,u⟩

theorem components (p : Deriv g (.sigma b s a t) x d) :
    ∃ u v, Deriv g a (.sort u) [] ∧ Allowed g b a u ∧
      Deriv ((b,a)::g) t (.sort v) [] ∧ Allowed ((b,a)::g) s t v := by
  generalize eq : Expr.sigma b s a t = z at p
  induction p <;> cases eq
  case sigma => exact ⟨_,_,by assumption,by assumption,by assumption,by assumption⟩
  case perm _ _ ih => exact ih rfl
  case conv ih => exact ih rfl

theorem expandWF (wf : WF g) (p : Deriv g e (.sigma b s a t) d) :
    WF ((s,t)::(b,a)::g) := by
  obtain ⟨_,h⟩ := regular p wf
  obtain ⟨_,_,l,o,r,z⟩ := components h
  exact .bind (.bind wf l o) r z

abbrev Output (g : Ctx) (e : Expr) := Option {r // Projected g e r}

variable {g : Ctx} {e t a x f : Expr} {b : Binder} {d r : Bag}

def variableOut (g : Ctx) (i : Nat) : Output g (.var i) :=
  match h : position g i with
  | some j => some ⟨.var j,.var h⟩
  | none => none

def lambdaOut (v : Output ((b,a)::g) e) : Output g (.lam b a e) := do
  let p ← v
  match h : b.phase with
  | .exist => return ⟨_,.lam h p.property⟩
  | .erase => return ⟨_,.ghost h p.property⟩

def applyOut (b : Binder) (r : Bag) (fn : Deriv g f (.pi k b a t) d)
    (arg : Deriv g x a r) (u : Output g f) (v : Output g x) : Output g (.app f x) := do
  let p ← u
  match h : b.phase with
  | .exist =>
    let q ← v
    return ⟨_,.app fn h p.property q.property⟩
  | .erase =>
    let w ← hidden g r
    return ⟨_,.skip fn h arg w.down p.property⟩

def pairOut (b s : Binder) (a t : Expr) (d r : Bag)
    (l : Deriv g x a d) (h : Deriv g y (instantiate t x) r)
    (u : Output g x) (v : Output g y) : Output g (.pair (.sigma b s a t) x y) := do
  match hb : b.phase, hs : s.phase with
  | .exist, .exist =>
    let i ← u
    let j ← v
    return ⟨_,.both hb hs i.property j.property⟩
  | .exist, .erase =>
    let i ← u
    let j ← hidden g r
    return ⟨_,.first hb hs i.property h j.down⟩
  | .erase, .exist =>
    let i ← hidden g d
    let j ← v
    return ⟨_,.second hb hs l i.down j.property⟩
  | .erase, .erase =>
    let i ← hidden g d
    let j ← hidden g r
    return ⟨_,.neither hb hs l i.down h j.down⟩

def unpackOut (p : Deriv g x (.sigma b s a t) d) (u : Output g x)
    (v : Output ((s,t)::(b,a)::g) e) : Output g (.unpack x e) := do
  let i ← u
  let j ← lambdaOut (lambdaOut v)
  return ⟨_,.unpack p i.property j.property⟩

structure Checked (g : Ctx) (e : Expr) where
  ty : Expr
  uses : Bag
  sound : Deriv g e ty uses
  output : Output g e
  -- Reuse the reconstructed subtree. The equality prevents a cached
  -- expression from diverging from the term in the typing derivation.
  term : {v : Expr // v = e}


theorem opened (wf : WF g) (r : Checked g e) (v : View r.ty) : Deriv g e v.term r.uses := by
  obtain ⟨_,p⟩ := regular r.sound wf
  exact .conv r.sound p (follow v.steps p) ⟨_,v.steps,.refl⟩

def asSort (fuel : Nat) (wf : WF g) (r : Checked g e) :
    Result {u // Deriv g e (.sort u) []} := do
  let v ← expose fuel r.ty
  match eq : v.term with
  | .sort u =>
    if z : r.uses = [] then return ⟨u,by rw [← eq,← z]; exact opened wf r v⟩
    else throw .usage
  | _ => throw .expectedSort

-- Re-introduce a lambda at an expected codomain. This principle is
-- deliberately unavailable for an opaque function or a variable.
def Fits (e a t : Expr) := ∀ {g d}, WF g → Deriv g e a d → Form g t → Deriv g e t d

theorem byMeet (m : Meet a t) : Fits e a t :=
  fun wf v target => convert v (regular v wf) target m

theorem piParts (p : Deriv g (.pi k b a t) x d) :
    ∃ u v, Deriv g a (.sort u) [] ∧ Allowed g b a u ∧ Deriv ((b,a)::g) t (.sort v) [] := by
  generalize eq : Expr.pi k b a t = z at p
  induction p <;> cases eq
  case pi => exact ⟨_,_,by assumption,by assumption,by assumption⟩
  case perm _ _ ih => exact ih rfl
  case conv ih => exact ih rfl

theorem underLambda (p : Fits e a t) :
    Fits (.lam b dom e) (.pi k s f a) (.pi k s f t) := by
  intro g d wf v target
  obtain ⟨rfl,rfl,cap,w,body,perm⟩ := invert v ⟨_,.refl,.refl⟩
  obtain ⟨_,ty⟩ := target
  obtain ⟨_,_,l,ok,r⟩ := piParts ty
  have h := p (.bind wf l ok) body ⟨_,r⟩
  have demand := perm.map Nat.succ
  exact .lam l ok r (h.perm (demand.append_left _)) cap

def fit (fuel : Nat) (e a t : Expr) : Except Error (Cert (Fits e a t)) := do
  if eq : a = t then return ⟨by subst t; exact fun _ v _ => v⟩
  match he : e, ha : a, ht : t with
  | .lam b dom body, .pi k s f l, .pi j r x u =>
    if eq : k = j ∧ s = r ∧ f = x then
      let p ← fit fuel body l u
      return ⟨by rw [he,ha,ht]; obtain ⟨rfl,rfl,rfl⟩ := eq; exact underLambda p.down⟩
    else throw (difference (.pi k s f l) (.pi j r x u))
  | e,a,t =>
    let m ← compareTypes fuel a t
    return ⟨by rw [he,ha,ht]; exact byMeet m.down⟩

def transfer (fuel : Nat) (wf : WF g) (b : Binder) (a : Expr) (form : Form g a)
    (v : Checked g x) :
    Except Error (Cert (Deriv g x a v.uses ∧ safe b.usage v.uses ∧ Supply g b x)) := do
  let eq ← fit fuel v.term.val v.ty a
  if h : safe b.usage v.uses then
    let cap ← supply fuel g b v.term.val
    return ⟨by rw [v.term.property] at eq; exact eq.down wf v.sound form,h,
      by simpa only [v.term.property] using cap.down⟩
  else throw .capture

def invoke (fuel : Nat) (wf : WF g) (fn : Checked g f) (arg : Checked g x) :
    Result (Checked g (.app f x)) := do
  let v ← expose fuel fn.ty
  match h : v.term with
  | .pi k b a t =>
    have hf : Deriv g f (.pi k b a t) fn.uses := h ▸ opened wf fn v
    have dom : Form g a := by
      obtain ⟨_,p⟩ := regular hf wf
      obtain ⟨_,_,l,_⟩ := piParts p
      exact ⟨_,l⟩
    let checked ← transfer fuel wf b a dom arg
    have hx := checked.down.1
    return ⟨instantiate t arg.term.val,fn.uses ++ arg.uses,
      by rw [arg.term.property]; exact Deriv.app hf hx checked.down.2.1 checked.down.2.2,
      applyOut b arg.uses hf hx fn.output arg.output,
      ⟨.app fn.term.val arg.term.val,by rw [fn.term.property,arg.term.property]⟩⟩
  | _ => throw .expectedPi

def close (wf : WF g) (k : Usage) (b : Binder) (form : Deriv g a (.sort u) [])
    (ok : Allowed g b a u) (body : Checked ((b,a)::g) e) :
    Result (Checked g (.lam b a e)) := do
  let d := (body.uses.filter (· != 0)).map Nat.pred
  if count : body.uses.Perm (inside b d) then
    if cap : safe k d then
      return ⟨.pi k b a body.ty,d,by
        obtain ⟨_,ret⟩ := regular body.sound (.bind wf form ok)
        exact .lam form ok ret (body.sound.perm count) cap,lambdaOut body.output,
        ⟨.lam b a body.term.val,by rw [body.term.property]⟩⟩
    else throw .capture
  else throw .usage


def buildPair (fuel : Nat) (wf : WF g) (ann : Expr) (form : Deriv g ann (.sort u) [])
    (l : Checked g x) (r : Checked g y) : Result (Checked g (.pair ann x y)) := by
  cases ann
  case sigma b s a t => exact do
    have dom : Form g a := by
      obtain ⟨_,_,p,_⟩ := components form
      exact ⟨_,p⟩
    let i ← transfer fuel wf b a dom l
    have cod : Form g (instantiate t x) := by
      obtain ⟨_,_,_,_,q,_⟩ := components form
      exact ⟨_,q.sub (R4.plug i.down.1 i.down.2.1 i.down.2.2)⟩
    let j ← transfer fuel wf s (instantiate t x) cod r
    return ⟨_,l.uses ++ r.uses,
      .pair form i.down.1 i.down.2.1 i.down.2.2 j.down.1 j.down.2.1 j.down.2.2,
      pairOut b s a t l.uses r.uses i.down.1 j.down.1 l.output r.output,
      ⟨.pair (.sigma b s a t) l.term.val r.term.val,by rw [l.term.property,r.term.property]⟩⟩
  all_goals exact .error .expectedSigma


def splitPair (fuel : Nat) (wf : WF g) (pkg : Checked g x) (ret : Deriv g z (.sort u) [])
    (body : Code) (visit : (ctx : Ctx) → WF ctx → Result (Checked ctx (raw body))) :
    Result (Checked g (.unpack x (raw body))) := do
  let view ← expose fuel pkg.ty
  match h : view.term with
  | .sigma b s a t =>
    have src : Deriv g x (.sigma b s a t) pkg.uses := h ▸ opened wf pkg view
    have extended := expandWF wf src
    let v ← visit _ extended
    let eq ← fit fuel (raw body) v.ty (liftTwo z)
    have form : Form ((s,t)::(b,a)::g) (liftTwo z) :=
      ((Form.weaken ⟨_,ret⟩ (b,a)).weaken (s,t))
    have out := eq.down extended v.sound form
    let d := (v.uses.filter (· >= 2)).map (· - 2)
    if valid : v.uses.Perm (inside s (inside b d)) then
      return ⟨z,pkg.uses ++ d,.unpack src ret (out.perm valid),
        unpackOut src pkg.output v.output,
        ⟨.unpack pkg.term.val v.term.val,by rw [pkg.term.property,v.term.property]⟩⟩
    else throw .usage
  | _ => throw .expectedSigma

-- Fuel bounds each head computation and public-condition search separately.
def infer (fuel : Nat) (g : Ctx) (wf : WF g) : (e : Code) → Result (Checked g (raw e))
  | .sort u => .ok ⟨.sort (next u),[],.sort,none,⟨.sort u,rfl⟩⟩
  | .nat => .ok ⟨.sort (.type 0),[],.nat,none,⟨.const "Nat",rfl⟩⟩
  | .var i => do
    let p ← entry g i
    return ⟨p.val.2,charge p.val.1 i,.var p.property,variableOut g i,⟨.var i,rfl⟩⟩
  | .pi _k b a t => do
    let u ← asSort fuel wf (← infer fuel g wf a)
    let ok ← allowed fuel g b (raw a) u.val
    let cod ← infer fuel ((b,raw a)::g) (.bind wf u.property ok.down) t
    let v ← asSort fuel (.bind wf u.property ok.down) cod
    return ⟨.sort (product u.val v.val),[],.pi u.property ok.down v.property,none,
      ⟨.pi _k b (raw a) cod.term.val,by rw [cod.term.property]; rfl⟩⟩
  | .lam k b a e => do
    let u ← asSort fuel wf (← infer fuel g wf a)
    let ok ← allowed fuel g b (raw a) u.val
    let body ← infer fuel ((b,raw a)::g) (.bind wf u.property ok.down) e
    close wf k b u.property ok.down body
  | .app f x => do
    let fn ← infer fuel g wf f
    let arg ← infer fuel g wf x
    invoke fuel wf fn arg

  | .sigma b s a t => do
    let u ← asSort fuel wf (← infer fuel g wf a)
    let l ← allowed fuel g b (raw a) u.val
    let cod ← infer fuel ((b,raw a)::g) (.bind wf u.property l.down) t
    let v ← asSort fuel (.bind wf u.property l.down) cod
    let r ← allowed fuel ((b,raw a)::g) s (raw t) v.val
    return ⟨.sort (sumSort u.val v.val),[],.sigma u.property l.down v.property r.down,none,
      ⟨.sigma b s (raw a) cod.term.val,by rw [cod.term.property]; rfl⟩⟩
  | .pair ann x y => do
    let u ← asSort fuel wf (← infer fuel g wf ann)
    let l ← infer fuel g wf x
    let r ← infer fuel g wf y
    buildPair fuel wf (raw ann) u.property l r
  | .unpack v z body => do
    let src ← infer fuel g wf v
    let u ← asSort fuel wf (← infer fuel g wf z)
    splitPair fuel wf src u.property body (fun ctx w => infer fuel ctx w body)

def verify (fuel : Nat) (c expected : Code) : Except Error (Cert (Valid [] (raw c) (raw expected))) := do
  let formed ← asSort fuel .nil (← infer fuel [] .nil expected)
  let v ← infer fuel [] .nil c
  let p ← fit fuel (raw c) v.ty (raw expected)
  if z : v.uses = [] then
    return ⟨.nil,_,p.down .nil v.sound ⟨_,formed.property⟩,List.Perm.of_eq z⟩
  else throw .usage

theorem verify_sound (h : (verify fuel c expected).isOk = true) :
    Valid [] (raw c) (raw expected) := by
  cases eq : verify fuel c expected with
  | ok cert => exact cert.down
  | error => rw [eq] at h; contradiction

def check (fuel : Nat) (e : Code) : Result Expr :=
  match infer fuel [] .nil e with
  | .error err => .error err
  | .ok r => if r.uses = [] then .ok r.ty else .error .usage

theorem check_sound (h : check fuel code = .ok a) : Valid [] (raw code) a := by
  unfold check at h
  split at h
  · contradiction
  · rename_i r _
    split at h
    · rename_i z
      cases h
      exact ⟨.nil,r.uses,r.sound,List.Perm.of_eq z⟩
    · contradiction

-- Logical acceptance is independent of the availability of a projection.
-- A projection alone is not a statement about evaluation or a runtime ABI.
def project (fuel : Nat) (e : Code) : Result (Expr × Option Expr) :=
  match infer fuel [] .nil e with
  | .error err => .error err
  | .ok r => if r.uses = [] then .ok (r.ty,r.output.map Subtype.val) else .error .usage

theorem project_sound (h : project fuel code = .ok (a,some x)) :
    Valid [] (raw code) a ∧ Projected [] (raw code) x := by
  unfold project at h
  split at h
  · contradiction
  · rename_i r _
    split at h
    · rename_i z
      cases w : r.output with
      | none => simp [w] at h
      | some v =>
        simp [w] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨⟨.nil,r.uses,r.sound,List.Perm.of_eq z⟩,v.property⟩
    · contradiction


theorem outputUnique (p : project n c = .ok (a,some x))
    (q : project m c = .ok (t,some y)) : x = y :=
  R4.unique (project_sound p).2 (project_sound q).2

theorem execution (ok : project fuel c = .ok (a,some out))
    (run : Simulation.Runs (raw c) e) :
    Valid [] e a ∧ ∃ r, Simulation.Steps out r ∧ Projected [] e r := by
  obtain ⟨⟨wf,_,v,all⟩,p⟩ := project_sound ok
  obtain ⟨q,rest⟩ := forward run v p
  exact ⟨⟨wf,_,q,all⟩,rest⟩

-- A declared target can differ from the synthesized result type. The
-- projection is still for the same input, so simulation uses that target.
theorem verifiedExecution (h : (verify fuel c expected).isOk = true)
    (p : project projectionFuel c = .ok (a,some out)) (run : Simulation.Runs (raw c) e) :
    Valid [] e (raw expected) ∧ ∃ r, Simulation.Steps out r ∧ Projected [] e r := by
  obtain ⟨wf,_,v,all⟩ := verify_sound h
  obtain ⟨q,rest⟩ := forward run v (project_sound p).2
  exact ⟨⟨wf,_,q,all⟩,rest⟩

end Yuta.Pilot.R4.Check
