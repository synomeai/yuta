import YutaCheck.Conversion

namespace YutaCheck
open YutaCore YutaUsage

def level (fuel : Nat) (t : Term n) : Result {i // Path t (.univ i)} := do
  let ⟨z,p,_⟩ ← norm fuel t
  match e : z with
  | .univ i => return ⟨i,e ▸ p⟩
  | _ => throw (.rejected .universe)

structure FunctionView (t : Term n) where
  k : Calls
  b : Mode
  a : Term n
  body : Term (n+1)
  path : Path t (.pi k b a body)

structure PairView (t : Term n) where
  b : Mode
  c : Mode
  a : Term n
  body : Term (n+1)
  path : Path t (.sigma b c a body)

def functionView (fuel : Nat) (t : Term n) : Result (FunctionView t) := do
  let ⟨z,p,_⟩ ← norm fuel t
  match e : z with
  | .pi k b a body => return ⟨k,b,a,body,e ▸ p⟩
  | _ => throw (.rejected .function)

def pairView (fuel : Nat) (t : Term n) : Result (PairView t) := do
  let ⟨z,p,_⟩ ← norm fuel t
  match e : z with
  | .sigma b c a body => return ⟨b,c,a,body,e ▸ p⟩
  | _ => throw (.rejected .pair)

def infer (fuel : Nat) : {n : Nat} → (g : Ctx n) → (t : Term n) →
    Result {a // Typed g t a}
  | _, _, .univ i => .ok ⟨.univ (i+1),.univ⟩
  | _, g, .var i => .ok ⟨lookup g i,.var i⟩
  | _, g, .pi _ b a t => do
    let ⟨s,p⟩ ← infer fuel g a
    let ⟨i,h⟩ ← level fuel s
    let ⟨u,q⟩ ← infer fuel (.bind g b a) t
    let ⟨j,r⟩ ← level fuel u
    return ⟨.univ (max i j),.pi p h q r⟩
  | _, g, .sigma b _ a t => do
    let ⟨s,p⟩ ← infer fuel g a
    let ⟨i,h⟩ ← level fuel s
    let ⟨u,q⟩ ← infer fuel (.bind g b a) t
    let ⟨j,r⟩ ← level fuel u
    return ⟨.univ (max i j),.sigma p h q r⟩
  | _, g, .lam k b a t => do
    let ⟨s,p⟩ ← infer fuel g a
    let ⟨_,h⟩ ← level fuel s
    let ⟨u,q⟩ ← infer fuel (.bind g b a) t
    return ⟨.pi k b a u,.lam p h q⟩
  | _, g, .app f x => do
    let ⟨s,p⟩ ← infer fuel g f
    let v ← functionView fuel s
    let ⟨u,q⟩ ← infer fuel g x
    let e ← convert fuel u v.a
    return ⟨inst v.body x,.app p v.path q e.down⟩
  | _, g, .pack s x y => do
    let ⟨u,p⟩ ← infer fuel g s
    let ⟨_,h⟩ ← level fuel u
    let v ← pairView fuel s
    let ⟨a,q⟩ ← infer fuel g x
    let e ← convert fuel a v.a
    let ⟨b,r⟩ ← infer fuel g y
    let j ← convert fuel b (inst v.body x)
    return ⟨s,.pack p h v.path q e.down r j.down⟩
  | _, g, .split x m t => do
    let ⟨s,p⟩ ← infer fuel g x
    let v ← pairView fuel s
    let sig := Term.sigma v.b v.c v.a v.body
    let ⟨u,q⟩ ← infer fuel (.bind g (.pass .linear) sig) m
    let ⟨_,h⟩ ← level fuel u
    let ⟨a,r⟩ ← infer fuel (.bind (.bind g v.b v.a) v.c v.body) t
    let e ← convert fuel a (expose sig m)
    return ⟨inst m x,.split p v.path q h r e.down⟩

def formation (fuel : Nat) (g : Ctx n) (a : Term n) : Result (PLift (IsType g a)) := do
  let ⟨u,p⟩ ← infer fuel g a
  let ⟨i,h⟩ ← level fuel u
  return ⟨⟨i,u,p,h.join⟩⟩

end YutaCheck
