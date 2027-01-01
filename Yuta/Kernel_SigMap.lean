import Yuta.Kernel_Environment

/-! The action of a signature morphism on raw terms. A morphism renames the
families and sends every global to a closed term of the target signature. -/
namespace Yuta.Metatheory
open Yuta.Term

structure SigMap where
  fam : String → String := id
  glob : String → Expr := .global

/-- Images are closed, so they are inserted unchanged under binders. -/
def SigMap.act (θ : SigMap) : Expr → Expr
  | .univ l => .univ l
  | .var i => .var i
  | .global key => θ.glob key
  | .pi k b a t => .pi k b (θ.act a) (θ.act t)
  | .lam k b a t => .lam k b (θ.act a) (θ.act t)
  | .app f x => .app (θ.act f) (θ.act x)
  | .sigma b c a t => .sigma b c (θ.act a) (θ.act t)
  | .pack s x y => .pack (θ.act s) (θ.act x) (θ.act y)
  | .split x m t => .split (θ.act x) (θ.act m) (θ.act t)
  | .fam key xs => .fam (θ.fam key) (xs.map θ.act)
  | .intro key j xs => .intro (θ.fam key) j (xs.map θ.act)
  | .elim key p m bs x => .elim (θ.fam key) p (θ.act m) (bs.map θ.act) (θ.act x)

def SigMap.binder (θ : SigMap) (b : Binder) : Binder := ⟨b.mode,θ.act b.ty⟩

def SigMap.field (θ : SigMap) : Field → Field
  | .stored b => .stored (θ.binder b)
  | .child m ix => .child m (ix.map θ.act)

def SigMap.row (θ : SigMap) (r : Row) : Row := ⟨r.fields.map θ.field,r.result.map θ.act⟩

/-- First `θ`, then `η`. -/
def SigMap.comp (η θ : SigMap) : SigMap := ⟨η.fam ∘ θ.fam,η.act ∘ θ.glob⟩

/-- No elimination of a family listed in `abs`. Constructors need no
condition, since the families in question have none. -/
def avoids (abs : String → Bool) : Expr → Bool
  | .univ _ | .var _ | .global _ => true
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => avoids abs a && avoids abs t
  | .app f x => avoids abs f && avoids abs x
  | .pack s x y | .split s x y => avoids abs s && avoids abs x && avoids abs y
  | .fam _ xs | .intro _ _ xs => (xs.map (avoids abs)).all id
  | .elim key _ m bs x => !abs key && avoids abs m && (bs.map (avoids abs)).all id && avoids abs x

end Yuta.Metatheory
