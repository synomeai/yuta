import Tests.SourceProof.Meaning
import Yuta.Kernel.Module
import Yuta.Kernel.FamilyArguments
import Yuta.Surface.World

/-! What it means that the translation of a program is right. `Surface.Meaning`
says what the source means, and the kernel accepts a context with holes. The
claim holds these two together. It is stated here and not proved. -/
namespace Surface.Translation
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory Meaning
open Yuta.Admission (Moved scope)

/-- The constructor `c` of the declaration `m.x` behind a constructor of the
kernel, and how many parameters the kernel's has. Several types of the source
may be one family, so the name `c` alone would not say whose it is. -/
def ctorAt (w : World) (k : String) (j : Nat) (m x c : String) (ps : Nat) : Prop :=
  (∃ i ∈ w.insts, i.ref.key = m ++ "." ++ x ∧ (((w.env.kernel.needs.get? i.family).map (·.name)).getD i.family) = k ∧ (c,j) ∈ i.ctors) ∧
    ∃ f, w.env.kernel.fams.sig.find k = some f ∧ f.params = ps

/-- The kernel as a target: its closed terms and its computation. -/
def target (w : World) : Target where
  Term := Expr
  app := .app
  same := Join
  builds t m x c ts := ∃ k j ps, ctorAt w k j m x c ps.length ∧ Join t (.intro k j (ps ++ ts))
  pairs t x y := ∃ s, Join t (.pack s x y)

/-- The type that a reference means. `unknown` gives the types put in place of
type parameters. -/
def typeOf (all : List Spec) (n : Nat) (unknown : String → Option Ty) : TRef → Ty
  | .mk key as => (unknown key).getD <|
    let home := ".".intercalate (key.splitOn ".").dropLast
    -- A declared type has a name, so this reads the declaration and what fills it.
    let ts := as.attach.map fun ⟨a,_⟩ => typeOf all n unknown a
    let names := ts.zipIdx.map fun (t,i) => (toString i,t)
    typeAt all (n+2) {home, types := names} (.name default (key.splitOn ".").getLast! (names.map fun (x,_) => .name default x []))
  | .pair _ _ x y => .sigma (typeOf all n unknown x) fun _ => typeOf all n unknown y
  | .fn _ _ x y => .pi (typeOf all n unknown x) fun _ => typeOf all n unknown y

/-- The term for a declaration at some types, with `θ` in the holes: the entry
of the accepted context, or its body, as every mention of the name reads it. -/
def made (all : List Spec) (n : Nat) (unknown : String → Option Ty) (w : World) (θ : Sub) (m : Spec) (d : FnDecl) (args : List Ty) (t : Expr) : Prop :=
  ∃ (key : String) (e : FnEntry) (f : FnInfo), (key,e) ∈ w.fns ∧ (key.splitOn "[").head? = some s!"{m.name}.{d.name}" ∧ e.state = .done f ∧
    args = e.tps.map (fun (_,a) => typeOf all n unknown a) ∧ t = Yuta.Metatheory.run θ ((scope w.env.kernel.module.items).at_ (w.env.kernel.entry (.global f.key)))

/-- **The claim.** `w` is the result of checking `own`, whose holes may be open.
However `more` and typed terms `θ` fill them, every declaration computes to what
its source says, if the terms in the holes do. -/
def Right (own : List Spec) (w : World) : Prop :=
  ∀ (more : List Spec) (unknown : String → Option Ty) (θ : Sub),
    Moved w.env.kernel.fams θ (scope w.env.kernel.module.items).ctx [] →
    ∃ N, ∀ n ≥ N, (target w).Faithful own more n (made (own ++ more) n unknown w θ)

/-! ### What the target gives -/

theorem same_builds {w t u m x c ts} (h : (target w).same t u) (b : (target w).builds t m x c ts) : (target w).builds u m x c ts := by
  obtain ⟨k,j,ps,n,r⟩ := b
  exact ⟨k,j,ps,n,(Join.symm h).trans r⟩

theorem same_pairs {w t u x y} (h : (target w).same t u) (b : (target w).pairs t x y) : (target w).pairs u x y := by
  obtain ⟨s,r⟩ := b
  exact ⟨s,(Join.symm h).trans r⟩

end Surface.Translation
