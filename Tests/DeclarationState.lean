import research.Declarations.Column

/-! A column together with the bodies that a view of it shows, for the tests. -/
namespace Decl
open UK2 (Expr E Ctx Info Entry Family limit)

structure State where
  col : List Item := []
  seen : List String := []
  env : UK2.Env := {}
  view : UK3.SigMap := {}
  bodies : Bodies := fun _ => none

def State.make (col : List Item) (seen : List String) : State :=
  let d := Decl.env col
  ⟨col,seen,d,sight seen.contains d.globals,Decl.bodies seen.contains d.globals⟩
def State.act (s : State) (t : Expr) : Expr := s.view.act t
def State.infer (s : State) (n : Nat) (live : Bool) (g : Ctx) (t : Expr) : E Info := Decl.infer s.env (claims s.col) s.view s.bodies n live g t
def State.same (s : State) (a b : Expr) : E Unit := equal s.view s.bodies a b
/-- Show only the bodies that `keep` names. -/
def State.hide (s : State) (keep : List String) : State := .make s.col (s.seen.filter keep.contains)

/-- Add an entry. `visible` says whether later entries in this view may compute with its body. -/
def State.add (s : State) (x : Item) (visible : Bool) (mu : Mutation := .none) : E State := do
  accept s.env (claims s.col) s.view s.bodies mu x
  return .make (x::s.col) <| match visible,x with
    | true,.const a _ => a.name::s.seen
    | _,_ => s.seen

def given (name : String) (m : YutaUsage.Mode) (ty : Expr) (body : Option Expr := none) (share := false) : Item :=
  .const ⟨name,⟨m,ty⟩,(body.map .definition).getD .external⟩ (if share then some (arity ty) else none)
where arity : Expr → Nat
  | .pi _ _ _ t => arity t + 1
  | _ => 0
end Decl
