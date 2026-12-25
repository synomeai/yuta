import YutaCheck.Infer

namespace YutaCheck
open YutaCore YutaUsage

def allow (fuel : Nat) (b : Mode) (a : Term n) : Result (PLift (Allows b a)) :=
  match b with
  | .index => .ok ⟨trivial⟩
  | .pass u => do
    if h : u.many = true then
      let ⟨z,p,_⟩ ← norm fuel a
      if e : shareable z = true then return ⟨fun _ => ⟨z,p,e⟩⟩
      throw (.rejected .sharing)
    else return ⟨fun e => False.elim (h e)⟩

def validate (fuel : Nat) : {n : Nat} → (t : Term n) → Result (PLift (Valid t))
  | _, .univ _ | _, .var _ => .ok ⟨trivial⟩
  | _, .pi _ b a t | _, .lam _ b a t => do
    let w ← allow fuel b a
    let p ← validate fuel a
    let q ← validate fuel t
    return ⟨w.down,p.down,q.down⟩
  | _, .sigma b c a t => do
    let w ← allow fuel b a
    let v ← allow fuel c t
    let p ← validate fuel a
    let q ← validate fuel t
    return ⟨w.down,v.down,p.down,q.down⟩
  | _, .app f x => do
    let p ← validate fuel f
    let q ← validate fuel x
    return ⟨p.down,q.down⟩
  | _, .pack r m t | _, .split r m t => do
    let p ← validate fuel r
    let q ← validate fuel m
    let v ← validate fuel t
    return ⟨p.down,q.down,v.down⟩

def context (fuel : Nat) : {n : Nat} → (g : Ctx n) → Result (PLift (WellFormed g ∧ ValidCtx g))
  | _, .nil => .ok ⟨.nil,.nil⟩
  | _, .bind g b a => do
    let w ← context fuel g
    let p ← formation fuel g a
    let q ← validate fuel a
    let r ← allow fuel b a
    return ⟨.bind w.down.1 p.down,.bind w.down.2 q.down r.down⟩

abbrev Usage (g : Ctx n) (t : Term n) (active := true) := {p // Uses g active t p}

private def argument {g : Ctx n} {t : Term n} (b : Mode)
    (visit : Unit → Result (Usage g t)) : Result (Usage g t b.consumes) :=
  match b with
  | .index => .ok ⟨.missing,.skip⟩
  | .pass _ => visit ()

instance (g : Ctx n) (k : Calls) (p : Plan (n+1)) : Decidable (Capture g k p) := by
  unfold Capture; infer_instance

instance (g : Ctx n) (d : Demand n) : Decidable (Budget g d) := by
  unfold Budget; infer_instance

def scan (fuel : Nat) : {n : Nat} → (g : Ctx n) → (t : Term n) → Result (Usage g t)
  | _, _, .univ _ => .ok ⟨.missing,.univ⟩
  | _, _, .var i => .ok ⟨.var i,.var⟩
  | _, _, .pi .. => .ok ⟨.missing,.pi⟩
  | _, _, .sigma .. => .ok ⟨.missing,.sigma⟩
  | _, g, .lam k b a t => do
    let ⟨p,u⟩ ← scan fuel (.bind g b a) t
    if f : Fits b (p.demand 0) then
      if c : Capture g k p then return ⟨.lam b p,.lam u f c⟩
      throw (.rejected .capture)
    throw (.rejected .binder)
  | _, g, .app f x => do
    let ⟨s,h⟩ ← infer fuel g f
    let v ← functionView fuel s
    let ⟨p,u⟩ ← scan fuel g f
    let ⟨q,w⟩ ← argument v.b (fun _ => scan fuel g x)
    return ⟨.app v.b p q,.app h v.path u w⟩
  | _, g, .pack s x y => do
    let v ← pairView fuel s
    let ⟨p,u⟩ ← argument v.b (fun _ => scan fuel g x)
    let ⟨q,w⟩ ← argument v.c (fun _ => scan fuel g y)
    return ⟨.pack v.b v.c p q,.pack v.path u w⟩
  | _, g, .split x _ t => do
    let ⟨s,h⟩ ← infer fuel g x
    let v ← pairView fuel s
    let ⟨p,u⟩ ← scan fuel g x
    let ⟨q,w⟩ ← scan fuel (.bind (.bind g v.b v.a) v.c v.body) t
    if b : Fits v.b (q.demand 1) then
      if c : Fits v.c (q.demand 0) then return ⟨.split v.b v.c p q,.split h v.path u w b c⟩
    throw (.rejected .binder)

/-- Once the plan has been derived, a failing budget rules out every plan. -/
def checkBudget {g : Ctx n} {t : Term n} {p : Plan n} (u : Uses g true t p) :
    Sum (PLift (Budget g p.demand)) (PLift (∀ a q, ¬ Accepted g t a q)) :=
  if b : Budget g p.demand then .inl ⟨b⟩
  else .inr ⟨by
    intro a q h
    have e := u.agree (Maps.identity _) h.usage
    exact b (e.symm ▸ h.budget)⟩

/-- The expected type is itself checked, including annotations in erased positions. -/
def certify (fuel : Nat) (g : Ctx n) (t a : Term n) :
    Result {p // Accepted g t a p} := do
  let ctx ← context fuel g
  let ty ← formation fuel g a
  let ⟨s,h⟩ ← infer fuel g t
  let j ← convert fuel s a
  let v ← validate fuel t
  let w ← validate fuel a
  let ⟨p,u⟩ ← scan fuel g t
  match checkBudget u with
  | .inl b => return ⟨p,⟨ctx.down.1,ty.down,s,h,j.down⟩,ctx.down.2,v.down,w.down,u,b.down⟩
  | .inr _ => throw (.rejected .budget)

def check (fuel : Nat) (g : Ctx n) (t a : Term n) : Result (Plan n) :=
  match certify fuel g t a with
  | .ok p => .ok p.val
  | .error e => .error e

theorem sound {g : Ctx n} {t a : Term n} {p : Plan n}
    (h : check fuel g t a = .ok p) : Accepted g t a p := by
  unfold check at h
  cases e : certify fuel g t a <;> rw [e] at h
  case error => contradiction
  case ok q => cases h; exact q.property

theorem agree {g : Ctx n} {t a b : Term n} {p q : Plan n}
    (x : check i g t a = .ok p) (y : check j g t b = .ok q) :
    Join a b ∧ p.demand = q.demand ∧ p = q :=
  (sound x).unique (sound y)

end YutaCheck
