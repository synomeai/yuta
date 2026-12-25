import research.CSZ.Z5State
import research.CSZ.IncrementalCases
namespace Z5Type
open YutaCore YutaUsage ModuleBoundary YutaRun YutaRun.Binding YutaRun.Meaning

namespace Modules
variable {I J : Interface} {f g : Component I J}

theorem active (e : f.term = g.term) (i : Fin J.n) (hi : (ceiling J i).get 0 ≠ 0) :
    f.plan i = g.plan i := by
  have h := f.supply i hi
  rw [e] at h
  exact h.agree (Maps.identity _) (g.supply i hi)

theorem determined (e : f.term = g.term) (h : ∀ i, (ceiling J i).get 0 ≠ 0) :
    f = g := same e (funext fun i => active e i (h i))

theorem liveActive (i : Fin J.n) (h : (modes J.ctx i).live = true) :
    (ceiling J i).get 0 ≠ 0 := by
  change ((modes J.ctx i).weight).get 0 ≠ 0
  cases e : modes J.ctx i with
  | index => rw [e] at h; contradiction
  | pass p => rw [e] at h; cases p <;> first | contradiction | decide

theorem supply {a d : List Value} (e : f.term = g.term) (h : Supplies f a d) :
    Supplies g a d := by
  intro i hi
  rw [← active e i (liveActive i hi)]
  exact h i hi

theorem interchange {a d : List Value} (e : f.term = g.term) (h : Supplies f a d)
    {t A : Term J.n} {p : Plan J.n} (ok : Accepted J.ctx t A p)
    {c : Code} (out : emit p = some c) :
    ∃ x y, emit (p.replace f.plan) = some x ∧ emit (p.replace g.plan) = some y ∧
      Agrees (Runs a x) (Runs a y) :=
  Z4.exchange f g h (supply e h) ok out

abbrev ix : Interface :=
  ⟨1,.bind .nil .index (.univ 0),.bind .nil ⟨1,_,.univ,_,.refl,.refl⟩,
    .bind .nil trivial trivial⟩
def skipped : Component ix ix where
  term := Term.var
  plan := fun _ => .missing
  typed := .identity ix.formed
  valid := fun _ => trivial
  safe := by
    intro d _ i
    have z : act (Plan.columns (fun _ : Fin ix.n => (Plan.missing : Plan ix.n))) d i = 0 := by
      change (0 : D) * d 0 + 0 = 0
      rw [Rig.zm]; rfl
    rw [z]
    have ei : i = 0 := Subsingleton.elim _ _
    subst i
    decide
  supply := by
    intro i hi
    have ei : i = 0 := Subsingleton.elim _ _
    subst i
    exact False.elim (hi rfl)

theorem hidden : (ident ix).term = skipped.term ∧ ident ix ≠ skipped := by
  refine ⟨rfl,fun e => ?_⟩
  have eq := congrArg (fun p : Component ix ix => p.plan 0) e
  cases eq
end Modules

namespace Cache
open Incremental
-- The cache entry is a term in a dependent family indexed by the entire request.
abbrev Answer (r : Request) := YutaCheck.Result (Checked .nil r.body r.goal)
abbrev Exact (r : Request) := {a : Answer r // a = full r}
def pack (e : Entry) : Σ r, Exact r := ⟨e.req,e.result,e.valid⟩
def unpack (p : Σ r, Exact r) : Entry := ⟨p.1,p.2.val,p.2.property⟩
theorem round (e : Entry) : unpack (pack e) = e := rfl
theorem back (p : Σ r, Exact r) : pack (unpack p) = p := rfl
theorem exactUnique (r : Request) (x y : Exact r) : x = y :=
  Subtype.ext (x.property.trans y.property.symm)

-- Transporting a logical acceptance needs no fuel equality.
def transport {old new : Request} (b : old.body = new.body) (g : old.goal = new.goal)
    (p : Checked .nil old.body old.goal) : Checked .nil new.body new.goal :=
  ⟨p.val,by rw [← b,← g]; exact p.property⟩

theorem hit (r : Request) (es : List Entry) :
    useEntry r (fetch r es) (found r es) = full r := useExact _ _ _

-- One-sided reuse is weaker than exact reconstruction.
theorem positive {X K : Type} (key : X → K) (ok : X → Prop) :
    (∀ x y, key x = key y → ok x → ok y) ↔
    ∃ valid : K → Prop, ∀ x, ok x ↔ valid (key x) :=
  (Z5.shape key ok).symm

open IncrementalCases
def passed (r : Request) := (full r).toOption.isSome
#guard oldProof.body == small.req.body && oldProof.goal == small.req.goal
#guard passed oldProof && !passed small.req
#guard oldProof.body == newProof.body && oldProof.fuel == newProof.fuel
#guard passed oldProof && !passed newProof
#guard (request 5 YutaLink.Tests.contract badProof 0).goal == oldProof.goal
#guard !(passed (request 5 YutaLink.Tests.contract badProof 0))
end Cache
end Z5Type

namespace Z5Type.Cache
open YutaCore YutaUsage
def target : Term 0 :=
  .app (.lam .many (.pass .linear) (.univ 2) (.var 0)) (.univ 1)
theorem fuelGap :
    Accepted .nil (.univ 0) target .missing ∧
    YutaCheck.check 0 .nil (.univ 0) target = .error .unknown ∧
    YutaCheck.check 1 .nil (.univ 0) target = .ok .missing :=
  ⟨YutaCheck.sound (fuel := 1) rfl,rfl,rfl⟩

theorem noReplay : ¬ ∃ q : Term 0 → Term 0 → YutaCheck.Result (Plan 0),
    ∀ k t a, q t a = YutaCheck.check k .nil t a := by
  rintro ⟨q,h⟩
  have e := (h 0 (.univ 0) target).symm.trans (h 1 _ _)
  rw [fuelGap.2.1,fuelGap.2.2] at e
  contradiction
end Z5Type.Cache

namespace Z5Type.Buffer
open YutaLink.Tests YutaCore YutaUsage YutaRun
def package (impl prf : Term 0) := Term.pack api impl prf
def result (impl prf : Term 0) := YutaCheck.check 8 .nil (package impl prf) api
#guard (result update witness).toOption.isSome
#guard (result wrapped witness).toOption.isSome
#guard (match result unchanged witness with | .error (.rejected .mismatch) => true | _ => false)
#guard (result update (.univ 0)).toOption.isNone
#guard ((result update witness).toOption.bind emit).isNone
#guard ((YutaCheck.check 8 .nil unchanged editTy).toOption.bind emit).isSome
theorem erase (impl p q : Plan 0) :
    emit (.pack reuse gone impl p) = emit (.pack reuse gone impl q) := rfl
end Z5Type.Buffer

namespace Z5Type.Buffer
open YutaLink.Tests YutaCore YutaUsage YutaRun
-- The same executable code can be accompanied by distinct proofs.
def identityLaw (op : Term n) : Term n :=
  .pi .once .index cells (.pi .once .index predTy
    (.pi .once lin (.app (.var 0) (.var 1))
       (.app (.var 1) (.app (wk (wk (wk op))) (.var 2)))))
def idAPI : Term 0 := .sigma reuse gone editTy (identityLaw (.var 0))
def idProof (body : Term 3) : Term 0 :=
  .lam .once .index cells (.lam .once .index predTy
    (.lam .once lin (.app (.var 0) (.var 1)) body))
def shortProof := idProof (.var 0)
def longProof := idProof (.app (.lam .once lin (.app (.var 1) (.var 2)) (.var 0)) (.var 0))
def candidate (p : Term 0) := YutaCheck.check 8 .nil (.pack idAPI unchanged p) idAPI
#guard shortProof != longProof
#guard (candidate shortProof).toOption != (candidate longProof).toOption
#guard [shortProof,longProof].all fun p =>
  ((candidate p).toOption.bind emit) == some (.pair (.lam true (.slot 0)) .absent)
#guard (candidate (.univ 0)).toOption.isNone
end Z5Type.Buffer
