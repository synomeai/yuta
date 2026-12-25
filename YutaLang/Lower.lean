import YutaLang.Parser
import YutaLink.Link

namespace YutaLang
open YutaCore YutaUsage YutaLink

abbrev E := Except String
abbrev Defs := List (String × Term 0)

def lower (ds : Defs) (xs : List String) (n : Nat) : Expr → E (Term n)
  | .univ i => return .univ i
  | .ref x => do
    let i := xs.idxOf x
    if h : i < n then return .var ⟨i,h⟩
    let some a := ds.lookup x | throw s!"unknown name {x}"
    return ren Fin.elim0 a
  | .bind lam k b x a t => do
    let A ← lower ds xs n a
    let B ← lower ds (x::xs) (n+1) t
    return if lam then .lam k b A B else .pi k b A B
  | .sig b c x a t => do
    return .sigma b c (← lower ds xs n a) (← lower ds (x::xs) (n+1) t)
  | .app f x => return .app (← lower ds xs n f) (← lower ds xs n x)
  | .pack s x y => return .pack (← lower ds xs n s) (← lower ds xs n x) (← lower ds xs n y)
  | .split p w m x y t => do
    return .split (← lower ds xs n p) (← lower ds (w::xs) (n+1) m) (← lower ds (y::x::xs) (n+2) t)

def bindParams (lam : Bool) (ps : List Param) (t : Expr) : Expr :=
  ps.foldr (fun p r => .bind lam p.calls p.mode p.name p.ty r) t

structure Slot where
  name : String
  mode : Mode
  params : List Param
  ty : Expr

def Slot.signature (s : Slot) := bindParams false s.params s.ty

-- A single erased proof is packaged with a type-only field, never promoted
-- to an executable entry. For two fields preserve the A3 pair exactly.
def bundle : List Slot → Expr × Expr
  | [] => (.univ 1,.univ 0)
  | [s] =>
    let a := Expr.sig s.mode .index s.name s.signature (.univ 1)
    (a,.pack a (.ref s.name) (.univ 0))
  | [s,t] =>
    let a := Expr.sig s.mode t.mode s.name s.signature t.signature
    (a,.pack a (.ref s.name) (.ref t.name))
  | s::t::u::rest =>
    let (b,v) := bundle (t::u::rest)
    let a := Expr.sig s.mode (.pass .linear) s.name s.signature b
    (a,.pack a (.ref s.name) v)

structure Telescope where
  n : Nat
  ctx : Ctx n
  slots : Fin n → Slot
  names : List String

structure OpenSpec where
  name : String
  defs : Defs
  tel : Telescope
  client : Client tel.n

def unique (label : String) (xs : List String) : E Unit := do
  unless xs.Nodup do throw s!"duplicate {label}"

def prepareSpec (fuel : Nat) (name : String) (fields : List Field) : E OpenSpec := do
  unique "fn" (fields.map (·.name))
  let mut defs : Defs := []
  let mut slots : List Slot := []
  for f in fields do
    unique "parameter" (f.params.map (·.name))
    match f.mode, f.value with
    | none, some v =>
      let t ← lower defs [] 0 (bindParams true f.params v)
      let a ← lower defs [] 0 (bindParams false f.params f.ty)
      let _ ← (YutaKernel.check fuel ⟨.nil,a⟩ t).mapError fun e => s!"{f.name}: {repr e}"
      defs := (f.name,t)::defs
    | some m, none => slots := slots ++ [⟨f.name,m,f.params,f.ty⟩]
    | _, _ => throw s!"{f.name}: expected a mode for a requirement or a body for a definition"
  if slots.isEmpty then throw "no requirements"
  let mut g : Telescope := ⟨0,.nil,Fin.elim0,[]⟩
  for s in slots do
    let a ← lower defs g.names g.n s.signature
    g := ⟨g.n+1,.bind g.ctx s.mode a,Fin.cases s g.slots,s.name::g.names⟩
  let (a,t) := bundle slots
  let client ← (prepare fuel g.ctx (← lower defs g.names g.n t)
    (← lower defs g.names g.n a)).mapError fun e => s!"Spec.{name}: {repr e}"
  return ⟨name,defs,g,client⟩

end YutaLang
