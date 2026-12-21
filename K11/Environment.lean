import K11.Conversion
import K10.Compare
import K10.Zero.Rescan
import K10.Zero.Projection

namespace Yuta.K11
open K10 K10.Z

-- A public telescope. There is no definition table in the checking path.
structure Public where
  size : Nat
  names : List String
  ctx : Ctx size
  layout : K7.Layout size

def empty : Public := ⟨0,[],.nil,Fin.elim0⟩

structure Entry (g : Public) where
  label : String
  ty : Term g.size
  mode : Mode
  code : Option K7.Code
  certified : ∃ t, Conv.AtType g.ctx t ty ∧ contracts t = true ∧
    ((mode = .index ∧ family (norm ty) = true ∧ code = none) ∨
      (mode = .pass .reuse ∧ shareable (norm ty) = true ∧
       ∃ u q c, scan g.ctx t = some (u,q) ∧
         (∀ j, accepts (modes g.ctx j) (UseTree.demand u j) = true) ∧
         K7.emit g.layout q = some c ∧ code = some c))

def extend (g : Public) (e : Entry g) : Public :=
  ⟨g.size+1,e.label :: g.names,.bind g.ctx e.mode e.ty,K7.extend (live e.mode) g.layout⟩

-- Traverse the telescope once, keeping the original positions in the tree.
def budgets {n : Nat} (u : UseTree.Tree n) :
    {m : Nat} → Ctx m → (Fin m → Fin n) → Bool
  | _,.nil,_ => true
  | _,.bind g b _,f => accepts b (UseTree.demand u (f 0)) && budgets u g (f ∘ Fin.succ)

theorem budgets_exact {n m : Nat} (u : UseTree.Tree n) (g : Ctx m) (f : Fin m → Fin n) :
    budgets u g f = true ↔ ∀ j, accepts (modes g j) (UseTree.demand u (f j)) = true := by
  induction g with
  | nil => simp [budgets]
  | bind g b a ih =>
    rw [budgets,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨l,r⟩ j
      cases j using Fin.cases with
      | zero => exact l
      | succ k => exact r k
    · exact fun h => ⟨h 0,fun k => h k.succ⟩

def compileWith (localDefs : Z.Defs) (g : Public) (d : Self.DeclF Mode) : Except String (Entry g) := do
  if g.names.contains d.label then throw "duplicate"
  let a ← Z.lower localDefs g.names g.size d.ty
  let t ← Z.lower localDefs g.names g.size d.body
  let some (.univ _) := norm <$> inferWith norm g.ctx a | throw "expected type or unresolved conversion"
  unless contracts a do throw "contract"
  if ht : contracts t then
    match infer : inferWith norm g.ctx t with
    | none => throw "typing or unresolved conversion"
    | some b =>
      match cmp : compareAt 64 b a with
      | .distinct => throw "signature mismatch"
      | .unknown => throw "unresolved conversion"
      | .equal =>
        have typed : Conv.AtType g.ctx t a :=
          ⟨b,Conv.sound (view := norm) (fun x => Conv.reduces 64 x) infer,
            (verdict 64 b a).1 cmp⟩
        if fam : family (norm a) then
          return ⟨d.label,a,.index,none,t,typed,ht,.inl ⟨rfl,fam,rfl⟩⟩
        if share : shareable (norm a) then
          match sc : scan g.ctx t with
          | none => throw "usage"
          | some (u,q) =>
            if ok : budgets u g.ctx id then
              match em : K7.emit g.layout q with
              | none => throw "no projection"
              | some c =>
                return ⟨d.label,a,.pass .reuse,some c,t,typed,ht,.inr
                  ⟨rfl,share,u,q,c,sc,(budgets_exact u g.ctx id).mp ok,em,rfl⟩⟩
            else throw "import budget"
        else throw "nonshareable export"
  else throw "contract"

def compile (g : Public) (d : Self.DeclF Mode) := compileWith [] g d

structure Object where
  api : Public
  -- Newest first, no slots for index-only entries.
  codes : List K7.Code

def add (o : Object) (d : Self.DeclF Mode) : Except String Object := do
  let e ← (compile o.api d).mapError fun msg => s!"{d.label}: {msg}"
  return ⟨extend o.api e, e.code.toList ++ o.codes⟩

def build (src : String) : Except String Object := do
  (← Z.parse.run src).foldlM add ⟨empty,[]⟩

def instantiate (o : Object) : Option (List K7.Value) :=
  o.codes.reverse.foldlM (fun env c => do return (← K7.run 256 env c) :: env) []

def unary : {n : Nat} → Ctx n → Bool
  | _,.nil => false
  | _,.bind _ _ a =>
    match norm a with
    | .pi _ b (.univ 0) (.pi _ (.pass .linear) (.var i) (.var j)) =>
      !live b && i.val == 0 && j.val == 1
    | _ => false

def call (o : Object) (input : Nat) : Option Nat := do
  guard (unary o.api.ctx)
  if h : 0 < o.api.size then guard (o.api.layout ⟨0,h⟩ == some 0) else none
  let env ← instantiate o
  let .atom v ← K7.run 256 (.atom input :: env) (.app (.var 1) (.var 0)) | none
  return v

def cost (o : Object) := (o.codes.map Compare.nodes).sum

-- Substituting a certified implementation is admissible in the logical
-- model. Neither this lemma nor the executable linker evaluates sub.
theorem fill {n : Nat} {g : Ctx n} {a x : Term n} {b t : Term (n+1)} {m : Mode}
    (client : Conv.Typed (.bind g m a) t b) (provider : Conv.AtType g x a) :
    Conv.AtType g (inst t x) (inst b x) :=
  client.substitute (Conv.oneMap provider)

-- Compare two fresh links. This is not admission for a behavioural contract.
-- Both candidates use the very same client suffix, checked only once.
def alternatives (o : Object) (d e : Self.DeclF Mode) (client : List (Self.DeclF Mode)) :
    Except String (Object × Object) := do
  let a ← compile o.api d
  let b ← compile o.api e
  unless a.label == b.label && a.mode == b.mode && a.ty == b.ty do throw "different interface"
  if a.mode == .index then throw "abstract identity requires migration"
  let some x := a.code | throw "missing code"
  let some y := b.code | throw "missing code"
  let left ← client.foldlM add ⟨extend o.api a,x :: o.codes⟩
  let suffix := left.codes.take (left.codes.length - o.codes.length - 1)
  return (left,{left with codes := suffix ++ y :: o.codes})

end Yuta.K11
