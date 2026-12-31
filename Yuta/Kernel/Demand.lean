import Yuta.Kernel.Realization
import Yuta.Kernel.Declarations

/-! What a term may consume. A column keeps the types and bodies of its
constants with every older body unfolded. A term is written with the names, is
typed with the bodies in their places (`Column.view`), and pays for the names.
The rules are those of `Yuta.Decision.Total.Allow`. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (Mode Fits Calls)
open Yuta.Decision.Total (Rule yields reject thenR require found StableForm ChildRules actual viaPi viaPair)

/-- May values of this normal type be copied? `free i` says so for a type
variable. A family answers for its parameters, a constant for itself. -/
def copies (d : Sig) (free : Nat → Bool) : Expr → Bool
  | .univ _ | .pi .many .. => true
  | .var i => free i
  | .fam k xs => match (d.find k).bind Decl.share with
    | some ps => ps.all fun i => if h : i < xs.length then copies d free xs[i] else false
    | none => false
  | .sigma b c a e => (b == .index || copies d free a) &&
      (c == .index || copies d (fun i => i != 0 && free (i-1)) e)
  | t => claimed d 0 t
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.getElem_mem h); simp_wf; omega)

def Normal (d : Sig) (g : Ctx) (a : Expr) : Rule Expr := fun n =>
  Formed d g ∧ TypeOf d g a ∧ Star a n ∧ StableForm n
def Head (d : Sig) (g : Ctx) (t : Expr) : Rule Expr := fun n =>
  Formed d g ∧ Types d g t n ∧ StableForm n

def MayShare (d : Sig) (g : Ctx) (b : Binder) : Prop :=
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    ∃ n, Normal d g b.ty n ∧ copies d (fun _ => false) n = true
  else True

/-- A constant of the column. `body` is absent for a hole. -/
structure Slot extends Const where
  body : Option Expr := none
  deriving BEq

/-- `sig` has the families and the holes; `slots` has all constants. -/
structure Column where
  sig : Sig := {}
  slots : List Slot := []

def Column.slot? (c : Column) (k : String) : Option Slot := c.slots.find? (·.name == k)

/-- Every visible body in its place. -/
def Column.view (c : Column) : SigMap := {glob := fun k => ((c.slot? k).bind Slot.body).getD (.global k)}

/-- The constants stand below the local variables. -/
def resources (d : Column) (g : Ctx) : Ctx := g ++ d.slots.map (·.binding)

def LambdaOK (d : Column) (g : Ctx) (live : Bool) (k : Calls) (b : Mode) (u : Uses) :=
  live = true → Fits b (u 0) ∧ (k = .many → Yuta.Decision.Total.FreeCapture (resources d g) (tail u))

def arms (n : Nat) (k : String) (ps : List Expr) (m : Expr) (live : Bool) :
    List (Row × Nat) → Routes → (xs : List Expr) → ChildRules xs → Rule BranchPlans
  | [],[],[],_ => yields []
  | (r,_)::rs,bits::p,x::xs,go =>
    found (branchScope n k ps r bits m).toOption >>>= fun s =>
    go x (by simp) live >>>= fun u =>
    arms n k ps m live rs p xs (fun y h => go y (List.mem_cons_of_mem _ h)) >>>= fun rest =>
    yields ((s.recursive,⟨.univ 0,u⟩)::rest)
  | _,_,_,_ => reject

def viaFam (p : Rule Expr) (q : List Expr → Rule Uses) : Rule Uses :=
  p >>>= fun | .fam _ ix => q ix | _ => reject

def Allow (d : Column) (g : Ctx) (live : Bool) : Expr → Rule Uses
  | .univ _ => yields Yuta.Metatheory.zero
  | .var i => require (g[i]?.isSome = true) (yields (delta i))
  | .global k =>
    found (d.slots.zipIdx.find? (fun z => z.1.name == k)) >>>= fun z =>
    yields (delta (g.length+z.2))
  | .pi _ b a e =>
    require (MayShare d.sig g ⟨b,d.view.act a⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,d.view.act a⟩::g) false e >>>= fun _ => yields Yuta.Metatheory.zero
  | .sigma b c a e =>
    require (MayShare d.sig g ⟨b,d.view.act a⟩) <| require (MayShare d.sig (⟨b,d.view.act a⟩::g) ⟨c,d.view.act e⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,d.view.act a⟩::g) false e >>>= fun _ => yields Yuta.Metatheory.zero
  | .lam k b a t =>
    require (MayShare d.sig g ⟨b,d.view.act a⟩) <|
    Allow d g false a >>>= fun _ => Allow d (⟨b,d.view.act a⟩::g) live t >>>= fun u =>
    require (LambdaOK d g live k b u) (yields (tail u))
  | .app f x =>
    viaPi (Head d.sig g (d.view.act f)) fun b =>
    Allow d g live f >>>= fun u => Allow d g (live && b.consumes) x >>>= fun v =>
    yields (plus u (plus (times b.weight v) Yuta.Metatheory.zero))
  | .pack s x y =>
    viaPair (Normal d.sig g (d.view.act s)) fun b c _ _ =>
    Allow d g false s >>>= fun _ =>
    Allow d g (live && b.consumes) x >>>= fun u =>
    Allow d g (live && c.consumes) y >>>= fun v =>
    yields (plus (times b.weight u) (plus (times c.weight v) Yuta.Metatheory.zero))
  | .split x m t =>
    viaPair (Head d.sig g (d.view.act x)) fun b c a e =>
    Allow d g live x >>>= fun u =>
    Allow d (.index (.sigma b c a e)::g) false m >>>= fun _ =>
    Allow d (⟨c,e⟩::⟨b,a⟩::g) live t >>>= fun v =>
    require (live = true → Fits b (v 1) ∧ Fits c (v 0)) (yields (plus u (tail (tail v))))
  | .fam k xs =>
    found (d.sig.find k) >>>= fun f =>
    actual false (f.shape.indices.map fun _ => .index) xs (fun x _ b => Allow d g b x) >>>= fun _ =>
    yields Yuta.Metatheory.zero
  | .intro k i xs =>
    found (d.sig.find k) >>>= fun f => found f.shape.rows[i]? >>>= fun r =>
    actual live ((r.fields.map (Field.binding k)).map Binder.mode) xs (fun x _ b => Allow d g b x)
  /- The parameters are read from the type of the subject. -/
  | .elim k p m bs x =>
    found (d.sig.find k) >>>= fun f =>
    require (p.length = f.shape.rows.length ∧ bs.length = f.shape.rows.length) <|
    viaFam (Head d.sig g (d.view.act x)) fun ix =>
    Allow d g false m >>>= fun _ => Allow d g live x >>>= fun u =>
    arms f.params k (ix.take f.params) (d.view.act m) live f.shape.rows.zipIdx p bs (fun y _ b => Allow d g b y) >>>= fun plans =>
    yields (plus u (charge plans))
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)
end Yuta.Typing
