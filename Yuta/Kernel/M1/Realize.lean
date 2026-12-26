import Yuta.Kernel.M1.Scopes
import Yuta.Kernel.M1.AuditSound
import Yuta.Kernel.M1.Infer
namespace M1.Total
open UK2 UK3
open Real
variable {d : Env} {g : Ctx}

-- Only evaluate the continuation after proving its prerequisites.
def both {P Q : Prop} (p : Decidable P) (q : P → Decidable Q) : Decidable (P ∧ Q) := by
  cases p with
  | isFalse bad => exact .isFalse fun h => bad h.1
  | isTrue h =>
    cases q h with
    | isFalse bad => exact .isFalse fun a => bad a.2
    | isTrue b => exact .isTrue ⟨h,b⟩

/-- The demand of a term at a given type, both from one walk. -/
def claimR (v : Ready d) (w : Formed d g) {a : Expr} (ty : TypeOf d g a) (live : Bool) (t : Expr) :
    Real (require (Judges d g t a) (Allow d g live t)) :=
  let r := walk v.toBasis v.schema w t
  under (against v.toBasis w ty r.ans) fun j => r.use ⟨_,j⟩ live

/-- A type may be formed and charged nothing. -/
def TypeOK (d : Env) (g : Ctx) (a : Expr) := TypeOf d g a ∧ ∃ u, Allow d g false a u

def typeR (v : Ready d) (w : Formed d g) (a : Expr) : Decidable (TypeOK d g a) :=
  let r := walk v.toBasis v.schema w a
  both (match r.sort v.toBasis w with | .yes i j => .isTrue ⟨i,j⟩ | .no bad => .isFalse bad)
    fun ty => existsR (r.use (ty.elim fun _ j => ⟨_,j⟩) false)

def binderR (v : Ready d) (w : Formed d g) (b : Binder) :
    Decidable (TypeOK d g b.ty ∧ MayShare d g b) :=
  both (typeR v w b.ty) fun h => shareR v.toBasis w b h.1

def frameR (v : Ready d) : (g : Ctx) → Decidable (Formed d g ∧ FrameOK d g)
  | [] => .isTrue ⟨.nil,trivial⟩
  | b::g =>
    match frameR v g with
    | .isFalse bad => .isFalse fun | ⟨.cons w _,f⟩ => bad ⟨w,f.1⟩
    | .isTrue h =>
      match binderR v h.1 b with
      | .isFalse bad => .isFalse fun | ⟨.cons _ j,f⟩ => bad ⟨⟨⟨_,j⟩,f.2.2⟩,f.2.1⟩
      | .isTrue k => .isTrue ⟨k.1.1.elim fun _ j => .cons h.1 j,h.2,k.2,k.1.2⟩

def budgetR (frame : Ctx) (u : Uses) : Decidable (InBudget frame u) := by
  unfold InBudget
  infer_instance

-- The context decision can be shared across every output.
def factorWith (v : Ready d) (g : Ctx) (frame : Decidable (Formed d g ∧ FrameOK d g))
    (a t : Expr) : Real (Factor d g a t) :=
  let r := under frame fun w => under (typeR v w.1 a) fun ty => claimR v w.1 ty.1 true t
  ⟨r.run,fun u => (r.iff_run u).trans
    ⟨fun ⟨⟨w,f⟩,⟨ty,e⟩,j,p⟩ => ⟨w,ty,j,f,e,p⟩,fun ⟨w,ty,j,f,e,p⟩ => ⟨⟨w,f⟩,⟨ty,e⟩,j,p⟩⟩⟩

def factorR (v : Ready d) (g : Ctx) := factorWith v g (frameR v g)

def decideRequest (ok : Ready d) (q : Request) (t : Expr) :
    Decidable (RequestOK d q t) := by
  rw [request_factor]
  exact satisfies (factorR ok q.ctx q.expected t) (budgetR (resources d q.ctx))

def admitIn (ok : d.audit true = .ok ()) (q : Request) (t : Expr) :
    Decidable (Admits d q t) := by
  cases decideRequest (Ready.legacy ok) q t with
  | isTrue h => exact .isTrue ⟨auditSound ok,h⟩
  | isFalse h => exact .isFalse fun a => h a.2

def acceptIn (ok : d.audit true = .ok ()) (q : Request) (t : Expr) : Bool :=
  @decide _ (admitIn ok q t)

theorem acceptIn_iff (ok : d.audit true = .ok ()) (q : Request) (t : Expr) :
    acceptIn ok q t = true ↔ Admits d q t :=
  @decide_eq_true_iff _ (admitIn ok q t)

-- The bounded audit is a prerequisite of this entry point only.
def accept (d : Env) (q : Request) (t : Expr) : Bool :=
  match ok : d.audit true with
  | .error _ => false
  | .ok () => acceptIn ok q t

theorem accept_iff (d : Env) (q : Request) (t : Expr) :
    accept d q t = true ↔ d.audit true = .ok () ∧ Admits d q t := by
  unfold accept
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h,acceptIn_iff]

theorem accept_sound {q t} (h : accept d q t = true) : Admits d q t :=
  ((accept_iff _ _ _).mp h).2

theorem soundAcceptance {q t} (h : accept d q t = true) :
    Judges d q.ctx t q.expected ∧ ∃ u, Spends d q.ctx t u ∧ InBudget (resources d q.ctx) u :=
  consequences (accept_sound h)

#print axioms accept_iff
#print axioms soundAcceptance
#print axioms factorR
#print axioms acceptIn_iff
end M1.Total
