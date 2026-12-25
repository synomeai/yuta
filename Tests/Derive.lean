import YutaRun.Derive
import Tests.Ready

namespace Tests.Derive
open YutaCore YutaUsage YutaRun Readiness YutaRun.Derive ModuleBoundary
open Tests.Ready (lin)

private def takeOk {α ε} (r : Except ε α) (ok : r.isOk = true) : α :=
  match r with
  | .ok a => a
  | .error _ => by contradiction

-- The manually written profiles and localCheck from B2.2l are not inputs.
def cert := takeOk (derive 32 Tests.Ready.link) rfl
example : cert.source.ty 0 = .fn .data .data := rfl
example : cert.source.ty 1 = .data := rfl
example : cert.target.ty 1 = .off := rfl

example : ∃ d, Realizes cert.target d ∧
    Binding.Ready d [Tests.Ready.good,Tests.Ready.x,.absent] (.var 0) Tests.Ready.link.plan := by
  have env : Realizes cert.source [Tests.Ready.good,Tests.Ready.x,.absent] := by
    refine ⟨rfl,?_⟩
    intro i
    match i with
    | 0 => exact ⟨_,_,rfl,fun v hv => ⟨v,.slot rfl hv,hv⟩⟩
    | 1 | 2 => rfl
    | _+3 => rfl
  obtain ⟨d,r,h⟩ := cert.ready env
  have a : Accepted Tests.Ready.dst.ctx (.var 0) (.var 1) (.var 0) :=
    YutaCheck.sound (fuel := 32) (by rfl)
  exact ⟨d,r,h a⟩

def pair : Term 1 := .sigma lin lin (.var 0) (.var 1)
def fn : Term 1 := .pi .once lin (.var 0) (.var 1)
def poly : Term 1 := .lam .many .index (.univ 0) (.lam .once lin (.var 0) (.var 0))
def specialize (a : Term 1) : Term 1 := .app poly a
def endo (a : Term 1) : Term 1 := .pi .once lin a (wk a)
def polyPlan : Plan 1 := .app .index (.lam .index (.lam lin (.var 0))) .missing
def erased := Code.app (.lam false (.lam true (.slot 0))) .absent

example : Accepted (Family.params 1) (specialize pair) (endo pair) polyPlan :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : Accepted (Family.params 1) (specialize fn) (endo fn) polyPlan :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : emit polyPlan = some erased := rfl

-- The same plan and the same code have two different precise result types.
theorem no_exact_code_only (guess : Code → Result Ty) :
    ¬ (guess erased = project 32 (endo pair) ∧ guess erased = project 32 (endo fn)) := by
  rintro ⟨a,b⟩
  have h := a.symm.trans b
  change Except.ok (ε := Issue) (Ty.fn (.pair .data .data) (.pair .data .data)) =
    .ok (.fn (.fn .data .data) (.fn .data .data)) at h
  cases h

def trial (t a : Term n) (ctx : Ctx n) (s : Scope) : Result Ty := do
  let .ok p := YutaCheck.check 32 ctx t a | throw .unsupported
  let some c := emit p | throw .unsupported
  let u ← project 32 a
  let _ ← check 32 s t c u
  return u

def emptyScope : Scope := fun _ => .off

-- The exported abstract type is supplied by a concrete function type.
abbrev param : Interface :=
  let h := takeOk (YutaCheck.context 32 (Family.params 1)) rfl
  ⟨1,Family.params 1,h.down.1,h.down.2⟩
def idA : Term 1 := .lam .once lin (.var 0) (.var 0)
def provide : Component param Tests.Ready.dst :=
  takeOk (ModuleBoundary.certify 32 param Tests.Ready.dst (Fin.cases idA (fun _ => fn))) rfl

def fresh := takeOk (derive 32 provide) rfl
def abstractDst := takeOk (profile 32 Tests.Ready.dst Term.var) rfl
example : abstractDst.ty 0 = .data := rfl
example : fresh.target.ty 0 = .fn .data .data := rfl
example : (verify 32 provide fresh.source abstractDst).isOk = false := rfl

example : trial (specialize fn) (endo fn) (Family.params 1) emptyScope =
    .ok (.fn (.fn .data .data) (.fn .data .data)) := rfl
example : trial (specialize pair) (endo pair) (Family.params 1) emptyScope =
    .ok (.fn (.pair .data .data) (.pair .data .data)) := rfl

-- In a separately compiled client, the polymorphic body is absent.
def polyTy : Term 1 := .pi .many .index (.univ 0) (.pi .once lin (.var 0) (.var 1))
def imported := Ctx.bind (Family.params 1) lin polyTy
def use (a : Term 1) : Term 2 := .app (.var 0) (wk a)
def polyScope := cons (.fn .off (.fn .data .data)) emptyScope

example : Accepted imported (use pair) (wk (endo pair)) (.app .index (.var 0) .missing) :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : Accepted imported (use fn) (wk (endo fn)) (.app .index (.var 0) .missing) :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : trial (use pair) (wk (endo pair)) imported polyScope = .error .mismatch := rfl

theorem fixed_result {s : Scope} {a b : Ty}
    (l : Checks s (.app (.slot 0) .absent) a)
    (r : Checks s (.app (.slot 0) .absent) b) : a = b := by
  have out {z : Ty} (h : Checks s (.app (.slot 0) .absent) z) : ∃ x, s 0 = .fn x z := by
    cases h with
    | app f _ =>
      generalize e : Ty.fn _ z = u at f
      cases f
      exact ⟨_,e.symm⟩
  obtain ⟨_,h⟩ := out l
  obtain ⟨_,e⟩ := out r
  rw [e] at h
  cases h
  rfl

-- An abstract indexed result P(x) can be passed on without inspecting it.
def indexed : Ctx 3 := .bind (.bind (Family.params 1) .index
  (.pi .many .index (.var 0) (.univ 0))) lin (.var 1)
def dep : Term 3 := .app (.var 1) (.var 0)
example : project 32 dep = .ok .data := rfl
example : (YutaCheck.formation 32 indexed dep).isOk = true := rfl

def hidden : Term 1 := .sigma .index lin (.univ 0) (.var 0)
def hide : Term 1 := .pack hidden fn idA
example : Accepted (Family.params 1) hide hidden (.pack .index lin .missing (.lam lin (.var 0))) :=
  YutaCheck.sound (fuel := 32) (by rfl)
example : project 32 hidden = .ok (.pair .off .data) := rfl
example : trial hide hidden (Family.params 1) emptyScope = .error .mismatch := rfl

def swap : Term 1 := .lam .once lin pair
  (.split (.var 0) (wk (wk pair)) (.pack (wk (wk (wk pair))) (.var 0) (.var 1)))
example : trial swap (endo pair) (Family.params 1) emptyScope =
    .ok (.fn (.pair .data .data) (.pair .data .data)) := rfl

def alias (a : Term 1) : Term 1 := .app (.lam .once .index (.univ 0) (.var 0)) a
example : project 0 (alias fn) = .error (.normalization .unknown) := rfl
example : project 1 (alias fn) = project 0 fn := rfl
example : project 0 (.univ 0 : Term 0) = .error .universe := rfl
example : project 0 (.sigma (.pass .erased) lin (.var 0) (.var 1) : Term 1) =
    .ok (.pair .off .data) := rfl

-- The caller cannot recover a more precise result by simply changing
-- the fixed runtime type assigned to a separately compiled import.
example (s : Scope) :
    ¬ (Checks s (.app (.slot 0) .absent) (.fn (.pair .data .data) (.pair .data .data)) ∧
       Checks s (.app (.slot 0) .absent) (.fn (.fn .data .data) (.fn .data .data))) := by
  rintro ⟨p,q⟩
  cases fixed_result p q

-- Hiding a witness is sound as a semantic postcondition, without a
-- change to the exact Checks judgment or the emitted instruction stream.
def hiddenCode := Code.pair .absent (.lam true (.slot 0))
example : emit (.pack .index lin .missing (.lam lin (.var 0)) : Plan 1) =
    some hiddenCode := rfl
example (g) (h : FitsEnv emptyScope g) :
    ∃ v, Meaning.Runs g hiddenCode v ∧ Models (.pair .off .data) v :=
  (takeOk (exportView 32 emptyScope hide hiddenCode (.pair .off .data)) rfl).down g h

example : (forget .data (.fn .data .data)).isOk = false := rfl
example : (forget .off .data).isOk = false := rfl
example : (forget (.fn .off .data) (.fn .data .data)).isOk = false := rfl

-- P(x) has no fixed precise shape until a provider for P is known.
def choose (a : Term 1) : Sub 3 2 :=
  Fin.cases (.var 0) (Fin.cases (.lam .many .index (.var 1) (wk (wk a))) (fun _ => .var 1))
abbrev idx : Interface :=
  let h := takeOk (YutaCheck.context 32 indexed) rfl
  ⟨3,indexed,h.down.1,h.down.2⟩
#guard (ModuleBoundary.certify 32 Tests.Ready.dst idx (choose fn)).isOk
#guard (ModuleBoundary.certify 32 Tests.Ready.dst idx (choose pair)).isOk
example : project 32 (sub (choose fn) dep) = .ok (.fn .data .data) := rfl
example : project 32 (sub (choose pair) dep) = .ok (.pair .data .data) := rfl

end Tests.Derive
