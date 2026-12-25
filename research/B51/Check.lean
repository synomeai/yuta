import research.B51.Conversion
import YutaCore.Usage

namespace B51
open YutaUsage (Mode Calls Demand D Fits)

-- One deterministic parallel pass. A newly exposed redex can wait one pass.
def fire (k : Key) (M z s : Term n) (x : Term n) : Term n :=
  match x with
  | .base j => if j = k then z else .elim k M z s x
  | .node j a l r => if j = k then step k M z s a l r else .elim k M z s x
  | _ => .elim k M z s x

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
  | .node k a l r => .node k (sweep a) (sweep l) (sweep r)
  | .elim k M z s x => let v := sweep x; match x with
    | .base .. | .node .. => fire k (sweep M) (sweep z) (sweep s) v
    | _ => .elim k (sweep M) (sweep z) (sweep s) v
  | t => t

theorem sweep_ok (t : Term n) : Par t (sweep t) := by
  induction t with
  | app f x a b =>
    cases f <;> try exact .app a b
    cases a with | lam _ h => exact .beta h b
  | split x M t a b c =>
    cases x <;> try exact .split a b c
    cases a with | pack _ h g => exact .openPair c h g
  | elim k M z s x a b c d =>
    cases x <;> try exact .elim a b c d
    · simp only [sweep,fire]; split
      · subst_vars; exact .stop b
      · exact .elim a b c d
    · simp only [sweep,fire]; split
      · subst_vars; cases d with | node u v w => exact .descend a b c u v w
      · exact .elim a b c d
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
end B51

namespace B51
open YutaUsage (Mode Calls Demand D Fits)
abbrev E := Except String
def lin : Mode := .pass .linear
def many : Mode := .pass .reuse
def natK : Key := ⟨0,.unary⟩
-- Slot 0 is the payload type in this monomorphic probe.
def valid (table : List Shape) (k : Key) : E Unit := do
  unless table[0]? == some .unary && table[k.slot]? == some k.shape do throw "unknown family"

inductive Code where
  | skip | var (i : Nat) | lam (body : Code) | app (f x : Code)
  | pair (x y : Code) | split (x body : Code)
  | base (k : Key) | node (k : Key) (a l r : Code) | fold (k : Key) (z s x : Code)
  deriving DecidableEq, Repr

structure Info (n : Nat) where
  ty : Term n
  use : Demand n := fun _ => 0
  code : Code := .skip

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

-- Each recursive result is linear. Raw children are bound as indices only.
def methodTy (k : Key) (M : Term n) : Term n :=
  let T := Term.ref (n := n) k
  match k.shape with
  | .unit => T
  | .unary =>
    .pi .many .index T (.pi .once lin (.app (wk M) (.var 0))
      (.app (wk (wk M)) (.node k (.base k) (.var 1) (.base k))))
  | .chain =>
    .pi .many lin (.ref natK) (.pi .once .index (.ref k)
      (.pi .once lin (.app (wk (wk M)) (.var 0))
        (.app (wk (wk (wk M))) (.node k (.var 2) (.var 1) (.base k)))))
  | .binary =>
    let N := wk (wk (wk M))
    .pi .many lin (.ref natK) (.pi .once .index (.ref k) (.pi .once .index (.ref k)
      (.pi .once lin (.app N (.var 1)) (.pi .once lin (.app (wk N) (.var 1))
        (.app (wk (wk N)) (.node k (.var 4) (.var 3) (.var 2)))))))

def emit (b : Mode) (p : Info n) := if b.live then p.code else Code.skip

-- In this table all payloads are pure naturals and children of the same
-- pure family. This rule must not be extended to opaque capabilities.
def checkMode (b : Mode) (A : Term n) : E Unit := do
  if b == many || b == .pass .ghostReuse then
    match reduce 40 A with
    | .ref _ | .pi .many .. | .univ _ => pure ()
    | _ => throw "no sharing evidence"

-- Experimental boundary: synthesized type plus checked uses.
-- No parser, search, general recursion, or user-defined rewrite rules.
-- One outer slot at a time. The annotations are for fold, not case.
def charge (k : Shape) (z s x : D) : D :=
  x + (if k == .binary then many.weight else 1) * z + many.weight * s

def infer (table : List Shape) (active : Bool) (g : Scope n) (t : Term n) : E (Info n) := do
  match t with
  | .univ i => return {ty := .univ (i+1)}
  | .ref k => valid table k; return {ty := .univ 0}
  | .base k => valid table k; return {ty := .ref k, code := .base k}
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
    return ⟨.pi c b A p.ty,d,.lam p.code⟩
  | .app f x =>
    let p ← infer table active g f
    let .pi _ b A B := reduce 40 p.ty | throw "expected function"
    let q ← infer table (active && b.consumes) g x
    same q.ty A
    return ⟨inst B x, fun i => p.use i + b.weight * q.use i,.app p.code (emit b q)⟩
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
    return ⟨inst M x,fun i => p.use i + q.use i.succ.succ,.split p.code q.code⟩
  | .node k a l r =>
    valid table k
    if k.shape == .unit then throw "no step constructor"
    let hasA := k.shape != .unary
    let hasR := k.shape == .binary
    unless (hasA || a == .base k) && (hasR || r == .base k) do throw "noncanonical padding"
    let p ← infer table (active && hasA) g a
    let q ← infer table active g l
    let u ← infer table (active && hasR) g r
    if hasA then same p.ty (.ref natK)
    same q.ty (.ref k); same u.ty (.ref k)
    return ⟨.ref k,fun i => p.use i + q.use i + u.use i,
      .node k (if hasA then p.code else .skip) q.code (if hasR then u.code else .skip)⟩
  | .elim k M z s x =>
    valid table k
    if k.shape == .unit then throw "unit only used as terminal"
    let .pi .many .index A (.univ _) := reduce 40 (← infer table false g M).ty
      | throw "expected motive"
    same A (.ref k)
    let p ← infer table active g x
    same p.ty (.ref k)
    let b ← infer table active g z
    same b.ty (.app M (.base k))
    let q ← infer table active g s
    same q.ty (methodTy k M)
    if active then
      capture g q.use
      if k.shape == .binary then capture g b.use
    return ⟨.app M x,fun i => charge k.shape (b.use i) (q.use i) (p.use i),
      .fold k b.code q.code p.code⟩
end B51

namespace B51
theorem same_sound {a b : Term n} (pass : same a b = .ok ()) : Join a b := by
  apply comparison 40
  by_cases h : reduce 40 a = reduce 40 b
  · exact h
  simp [same,h] at pass
end B51
