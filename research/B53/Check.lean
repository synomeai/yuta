import research.B53.Typing
import YutaCore.Usage

namespace B53
open YutaUsage (Mode Calls Demand D Fits)

-- One deterministic parallel pass. A newly exposed redex can wait one pass.
open YutaRun.Direct (Tag Decl row)
def fire (k : Key) (p : Routes) (M : Term n) (arms : Tag k.decl → Term n) (x : Term n) : Term n :=
  match x with
  | .node u j xs => if h : k = u then step u p j M (h ▸ arms) xs else .elim k p M arms x
  | _ => .elim k p M arms x

def sweep : Term n → Term n
  | .pi c b A B => .pi c b (sweep A) (sweep B)
  | .lam c b A t => .lam c b (sweep A) (sweep t)
  | .app f x => let g := sweep f; match f,g with
    | .lam .., .lam _ _ _ t => inst t (sweep x)
    | _,_ => .app g (sweep x)
  | .sigma a b A B => .sigma a b (sweep A) (sweep B)
  | .pack S x y => .pack (sweep S) (sweep x) (sweep y)
  | .split x M t => let v := sweep x; match x,v with
    | .pack ..,.pack _ a b => unpack (sweep t) a b
    | _,_ => .split v (sweep M) (sweep t)
  | .node k j xs => .node k j (fun i => sweep (xs i))
  | .elim k p M f x => let y := sweep x; match x with
    | .node .. => fire k p (sweep M) (fun i => sweep (f i)) y
    | _ => .elim k p (sweep M) (fun i => sweep (f i)) y
  | t => t

theorem sweep_ok (t : Term n) : Par t (sweep t) := by
  induction t with
  | app f x a b =>
    cases f <;> try exact .app a b
    cases a with | lam _ h => exact .beta h b
  | split x M t a b c =>
    cases x <;> try exact .split a b c
    cases a with | pack _ h g => exact .openPair c h g
  | elim k p M f x a b c =>
    cases x <;> try exact .elim a b c
    simp only [sweep,fire]; split
    · subst_vars; cases c with | node h => exact .descend a b h
    · exact .elim a b c
  | _ => constructor <;> assumption

def reduce : Nat → Term n → Term n
  | 0,t => t
  | k+1,t => let u := sweep t; if u = t then t else reduce k u

theorem reduced (k : Nat) (t : Term n) : Steps t (reduce k t) := by
  induction k generalizing t with
  | zero => exact .refl
  | succ k ih =>
    simp only [reduce]
    split
    · exact .refl
    · exact .cons (sweep_ok _) (ih _)

theorem comparison (k : Nat) {a b : Term n} (h : reduce k a = reduce k b) : Join a b :=
  ⟨_,reduced k a,h.symm ▸ reduced k b⟩
end B53

namespace B53
open YutaUsage (Mode Calls Demand D Fits)
open YutaRun.Direct (Tag Decl row)
abbrev E := Except String
-- Family parameters are instantiated at slot zero (Nat) in this probe.
def valid (table : List Decl) (k : Key) : E Unit := do
  unless table[0]? == some natK.decl && table[k.slot]? == some k.decl do throw "unknown family"

inductive Code where
  | skip | var (i : Nat) | lam (body : Code) | app (f x : Code)
  | pair (x y : Code) | split (x body : Code)
  | node (k : Key) (j : Tag k.decl) (xs : Pos k j → Code)
  | fold (k : Key) (p : Routes) (arms : Tag k.decl → Code) (x : Code)

-- B5.4 keeps the checked calling convention until target selection.
-- missing is a logical term with no data representation, never a call slot.
inductive IR where
  | missing | off | var (i : Nat) | lam (live : Bool) (body : IR) | app (f x : IR)
  | pair (x y : IR) | split (x body : IR)
  | node (k : Key) (j : Tag k.decl) (xs : Pos k j → IR)
  | fold (k : Key) (p : Routes) (arms : Tag k.decl → IR) (x : IR)

-- The legacy evaluation remains available for differential tests.
def IR.forget : IR → Code
  | .missing | .off => .skip
  | .var i => .var i
  | .lam _ b => .lam b.forget
  | .app f x => .app f.forget x.forget
  | .pair x y => .pair x.forget y.forget
  | .split x t => .split x.forget t.forget
  | .node k j xs => .node k j fun i => (xs i).forget
  | .fold k p bs x => .fold k p (fun j => (bs j).forget) x.forget

structure Info (n : Nat) where
  ty : Term n
  use : Demand n := fun _ => 0
  ir : IR := .missing

def Info.code (a : Info n) := a.ir.forget

structure Scope (n : Nat) where
  ty : Fin n → Term n
  mode : Fin n → Mode

def Scope.push (g : Scope n) (b : Mode) (A : Term n) : Scope (n+1) :=
  ⟨Fin.cases (wk A) (wk ∘ g.ty),Fin.cases b g.mode⟩

def same (a b : Term n) : E Unit := do
  unless reduce 40 a == reduce 40 b do throw "no common reduct within budget"

def level (t : Term n) : E Nat := do
  let .univ i := reduce 40 t | throw "expected universe"
  return i

def bindUse (active : Bool) (b : Mode) (d : D) : E Unit := do
  if active then unless Fits b d do throw "binder usage"

def capture (g : Scope n) (d : Demand n) : E Unit := do
  for i in List.finRange n do
    unless (g.mode i).weight.get 0 == .many || (d i).get 0 == 0 do throw "repeated capture"

def emit (b : Mode) (p : Info n) := if b.live then p.ir else IR.off

-- In this table all payloads are pure naturals and children of the same
-- pure family. This rule must not be extended to opaque capabilities.
def checkMode (b : Mode) (A : Term n) : E Unit := do
  if b == many || b == .pass .ghostReuse then
    match reduce 40 A with
    | .ref _ | .pi .many .. | .univ _ => pure ()
    | _ => throw "no sharing evidence"

-- Conservative summary: .many also covers path-dependent 0/1 usage.
def count (x : YutaUsage.Q) : Nat := YutaUsage.rank x
def grade (k : Key) (p : Routes) (c : Tag k.decl → YutaUsage.Q) : YutaUsage.Q :=
  if ∀ j, c j = 0 then 0
  else if B52.Balanced (policy k p) (count ∘ c) 1 then 1 else .many

def charge (k : Key) (p : Routes) (c : Tag k.decl → D) : D :=
  let l := grade k p fun j => (c j).get 0
  let r := grade k p fun j => (c j).get 1
  if h : count r ≤ count l then YutaUsage.pair l r h else many.weight

def infer (table : List Decl) (active : Bool) (g : Scope n) (t : Term n) : E (Info n) := do
  match t with
  | .univ i => return {ty := .univ (i+1)}
  | .ref k => valid table k; return {ty := .univ 0}
  | .var i => return ⟨g.ty i,fun j => if active && i == j then 1 else 0,.var i.val⟩
  | .pi _ b A B | .sigma b _ A B =>
    let i ← level (← infer table false g A).ty
    checkMode b A
    if let .sigma _ c _ _ := t then checkMode c B
    let j ← level (← infer table false (g.push b A) B).ty
    return {ty := .univ (max i j)}
  | .lam c b A body =>
    let _ ← level (← infer table false g A).ty
    checkMode b A
    let p ← infer table active (g.push b A) body
    bindUse active b (p.use 0)
    let d := fun i => p.use (Fin.succ i)
    if active && c == .many then capture g d
    return ⟨.pi c b A p.ty,d,.lam b.live p.ir⟩
  | .app f x =>
    let p ← infer table active g f
    let .pi _ b A B := reduce 40 p.ty | throw "expected function"
    let q ← infer table (active && b.consumes) g x
    same q.ty A
    return ⟨inst B x, fun i => p.use i + b.weight * q.use i,.app p.ir (emit b q)⟩
  | .pack S x y =>
    let _ ← level (← infer table false g S).ty
    let .sigma a b A B := reduce 40 S | throw "expected sigma"
    let p ← infer table (active && a.consumes) g x
    let q ← infer table (active && b.consumes) g y
    same p.ty A; same q.ty (inst B x)
    return ⟨S,fun i => a.weight * p.use i + b.weight * q.use i,.pair (emit a p) (emit b q)⟩
  | .split x M t =>
    let p ← infer table active g x
    let .sigma a b A B := reduce 40 p.ty | throw "expected pair"
    let _ ← level (← infer table false (g.push .index p.ty) M).ty
    let q ← infer table active ((g.push a A).push b B) t
    same q.ty (expose (.sigma a b A B) M)
    bindUse active a (q.use 1); bindUse active b (q.use 0)
    return ⟨inst M x,fun i => p.use i + q.use i.succ.succ,.split p.ir q.ir⟩
  | .node k j xs =>
    valid table k
    let ps ← YutaRun.Direct.Elim.collect (B := fun _ : Pos k j => Info n) fun i => do
      let a ← infer table active g (xs i)
      same a.ty (.ref (if (row k.decl j).get i == .param then natK else k))
      return a
    return ⟨.ref k,fun v => (List.finRange _).foldl (fun d i => d + (ps i).use v) 0,
      .node k j (fun i => (ps i).ir)⟩
  | .elim k p M arms x =>
    valid table k
    let .pi .many .index A (.univ _) := reduce 40 (← infer table false g M).ty
      | throw "expected motive"
    same A (.ref k)
    let v ← infer table active g x
    same v.ty (.ref k)
    let ps ← YutaRun.Direct.Elim.collect (B := fun _ : Tag k.decl => Info n) fun j => do
      let a ← infer table active g (arms j)
      same a.ty (methodTy k p M j)
      return a
    return ⟨.app M x,fun i => v.use i + charge k p (fun j => (ps j).use i),
      .fold k p (fun j => (ps j).ir) v.ir⟩
end B53

namespace B53
theorem same_sound {a b : Term n} (pass : same a b = .ok ()) : Join a b := by
  apply comparison 40
  by_cases h : reduce 40 a = reduce 40 b
  · exact h
  simp [same,h] at pass
end B53
