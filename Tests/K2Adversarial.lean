import Tests.K2Convert
import research.LegacyCapture

namespace Yuta.K2.Tests.Probes
open Mixed Resources

abbrev U : Term n := .univ 0
def fn (k : Calls) : Term n := .pi k .reuse U U
def ignored (k : Calls) : Term n :=
  .lam .many .ghostReuse (fn .many) (.lam k .linear U (.var 0))
def make (k : Calls) : Term n := .lam .many .reuse U (.lam k .reuse U (.var 1))
def before : Term 0 :=
  .lam .many .ghostReuse U (.app (ignored .once) (.app (make .many) (.var 0)))
def after : Term 0 :=
  .lam .many .ghostReuse U (.app (ignored .once) (.lam .many .reuse U (.var 1)))
example : Step before after := .bodyLam (.arg .beta)
#guard Legacy.compile 8 .nil before == some rid
#guard (Conv.infer 8 .nil after).isSome
#guard (Legacy.scan 8 .nil after).isNone
#guard (Legacy.check 8 .nil after).isNone

def last : Term 0 := .lam .many .ghostReuse U (.lam .once .linear U (.var 0))
example : Step after last := .bodyLam .beta
example : Step before last := .bodyLam .beta
#guard Legacy.compile 8 .nil last == some rid

-- The failed intermediate check is not a normalization timeout.
theorem noFlowAfter {v p} : ¬ Legacy.Flow .nil after v p := by
  intro h
  cases h with
  | lam inner _ _ =>
    cases inner with
    | app _ _ _ arg =>
      cases arg with
      | lam body _ cap =>
        cases body
        have impossible := (repeat_iff _ _).mp (cap rfl) 0 1
        rcases impossible with bad|bad <;> contradiction

theorem lost : (∃ A p, Legacy.Accepted .nil before A p) ∧ Step before after ∧
    (∀ A p, ¬ Legacy.Accepted .nil after A p) := by
  obtain ⟨A,p,h,_⟩ := Legacy.compileSound
    (show Legacy.compile 8 .nil before = some rid by rfl)
  refine ⟨⟨A,p,h⟩,.bodyLam (.arg .beta),?_⟩
  intro B q ok
  obtain ⟨_,bad,_⟩ := ok.use
  exact noFlowAfter bad

-- 1,4: Substitute a one-shot closure capturing f into a returned function.
def wrapBody (k : Calls) : Term 3 :=
  .lam k .linear (.var 2) (.app (.var 1) (.var 0))
def wrap (k : Calls) : Term 2 :=
  .app (.lam .many .linear (arrow .once) (wrapBody k)) (closure .once)
def wrapped (k : Calls) := inst (wrapBody k) (closure .once)
example (k) : Step (wrap k) (wrapped k) := .beta
#guard (Conv.compile 8 env (wrap .once)).isSome
#guard (Conv.compile 8 env (wrapped .once)).isSome
#guard (Conv.infer 8 env (wrap .many)).isSome
#guard (Conv.check 8 env (wrap .many)).isNone
#guard (Conv.check 8 env (wrapped .many)).isNone

-- 2,5: Replace a bound erased permission by the outer ticket. Compare
-- both paths and reject a direct return and use in two calls.
def forward : Term 3 := .app
  (.lam .once .erased (.var 2) (.app (.var 2) (.var 0))) (.var 0)
example : Step forward send := .beta
#guard Conv.compile 8 ticket forward == some (.var 0 : Conv.Code 1)
#guard Conv.compile 8 ticket send == some (.var 0 : Conv.Code 1)
def leak : Term 3 := .app (.lam .once .erased (.var 2) (.var 0)) (.var 0)
#guard (Conv.infer 8 ticket leak).isSome
#guard (Conv.check 8 ticket leak).isNone
#guard (Conv.compile 8 ticket (.var 0)).isNone
#guard (Conv.check 8 ticket twice).isNone

-- 6: β in an annotation drops both mentions of a linear variable.
def tagged (a : Term 1) : Term 1 := .lam .once .reuse a (.var 1)
-- Reuse requires a many-callable domain. Test this with a many alias.
def sharedTy : Term 0 := funTy .many
def indexRedex : Term 1 := .app (.lam .many .ghostReuse (.univ 0) (wk (wk sharedTy))) mentions
example : Step (tagged indexRedex) (tagged (wk sharedTy)) := .domainLam .beta
#guard (Conv.check 8 typeSlot (tagged indexRedex)).isSome
#guard (Conv.check 8 typeSlot (tagged (wk sharedTy))).isSome
example : Conv.scan 8 typeSlot (tagged indexRedex) =
    Conv.scan 8 typeSlot (tagged (wk sharedTy)) := rfl

-- 7: Add arbitrary layers. One reusable layer anywhere must fail.
def layer (k : Calls) (x : Term n) : Term n := .lam k .ghostReuse U (wk x)
def layers (ks : List Calls) (x : Term n) := ks.foldr layer x
#guard (Conv.compile 16 env (layers [.once,.once,.once] (closure .once))).isSome
#guard (Conv.check 16 env (layers [.once,.many,.once] (closure .once))).isNone
#guard (Conv.check 16 ticket (layers [.once,.many,.once] (capturedTicket .once))).isNone

-- 8: f and g are distinct before simultaneous substitution.
def twoFns : Ctx 3 := .bind env .linear (arrow .once)
def composeBody : Term 3 :=
  .lam .once .linear (.var 2) (.app (.var 1) (.app (.var 2) (.var 0)))
def mergeFns : Sub 3 2 := Fin.cases (.var 0) Term.var
#guard (Conv.check 8 twoFns composeBody).isSome
#guard (Conv.infer 8 env (sub mergeFns composeBody)).isSome
#guard (Conv.check 8 env (sub mergeFns composeBody)).isNone

-- 9: Live beta inside an erased application vs erasing first.
def liveFirst : Term 0 := .app (.lam .many .linear onceTy (.var 0))
  (.app ignoreTy onceTy)
example : Step liveFirst (.app ignoreTy onceTy) := .beta
example : Step liveFirst (.app (.lam .many .linear onceTy (.var 0)) idOnce) := .arg .beta
#guard (Conv.compile 8 .nil liveFirst).bind (Conv.Code.run 1) == some rid
#guard Conv.compile 8 .nil (.app ignoreTy onceTy) == some rid
#guard Conv.compile 8 .nil idOnce == some rid

-- Bounded search over one beta redex under a consumer. No random sampling.
def modes4 : List Mode := [.linear,.erased,.reuse,.ghostReuse]
def calls2 : List Calls := [.once,.many]
structure Choice where
  slot : Mode
  param : Mode
  producer : Calls
  returned : Calls
  consumer : Mode
  deriving Repr

def choices : List Choice :=
  modes4.flatMap fun s => modes4.flatMap fun b =>
    calls2.flatMap fun p => calls2.flatMap fun k =>
      modes4.map fun m => ⟨s,b,p,k,m⟩

def sample (c : Choice) (arg : Term 1) : Term 0 :=
  .lam .many c.slot U (.app
    (.lam .many c.consumer (fn c.returned) (.lam .once .linear U (.var 0))) arg)
def left (c : Choice) := sample c (.app
  (.lam c.producer c.param U (.lam c.returned .reuse U (.var 1))) (.var 0))
def right (c : Choice) := sample c (.lam c.returned .reuse U (.var 1))
theorem sampledStep (c : Choice) : Step (left c) (right c) := .bodyLam (.arg .beta)

-- Historical census. K2CapturePolicy reruns it with the current checker.
def accepted (t : Term 0) := (Legacy.check 12 .nil t).isSome
def losses := choices.filter fun c => accepted (left c) && !accepted (right c)
def bothCompiled := choices.filter fun c =>
  (Legacy.compile 12 .nil (left c)).isSome && (Legacy.compile 12 .nil (right c)).isSome

def layersOf : Nat → List (List Calls)
  | 0 => [[]]
  | n+1 => (layersOf n).flatMap (fun ks => calls2.map (fun k => k :: ks))
def stacks := (List.range 6).flatMap layersOf
def stackOK (ks : List Calls) :=
  let expected := ks.all (· == .once)
  let f := layers ks (closure .once)
  let h := layers ks (capturedTicket .once)
  (Conv.infer 16 env f).isSome && (Conv.infer 16 ticket h).isSome &&
    ((Conv.check 16 env f).isSome == expected) &&
    ((Conv.check 16 ticket h).isSome == expected)

def rawDiff := bothCompiled.filter fun c =>
  Legacy.compile 12 .nil (left c) != Legacy.compile 12 .nil (right c)

-- Exercise the retained outer lambda with the same closed runtime argument.
-- No equality claim for arbitrary inputs or unreduced code.
def observe (t : Term 0) : Option (Conv.Code 0) := do
  let f ← Legacy.compile 12 .nil t
  Conv.Code.run 8 (.app f rid)

#guard choices.length == 256
#guard (choices.filter fun c => accepted (left c)).length == 6
#guard losses.length == 2
#guard losses.all fun c =>
  c.slot == .ghostReuse && c.param == .reuse && c.returned == .many &&
  c.consumer == .ghostReuse && (Conv.infer 12 .nil (right c)).isSome
#guard bothCompiled.length == 4
#guard rawDiff.length == 2
#guard rawDiff.all fun c => c.slot == .reuse && c.consumer == .reuse
#guard rawDiff.all fun c => observe (left c) == some rid && observe (right c) == some rid
#guard bothCompiled.all fun c =>
  if c.slot == .reuse then observe (left c) == some rid && observe (right c) == some rid
  else (Legacy.compile 12 .nil (left c)).bind (Conv.Code.run 8) == some rid &&
    (Legacy.compile 12 .nil (right c)).bind (Conv.Code.run 8) == some rid
#guard stacks.length == 63 && stacks.all stackOK

end Yuta.K2.Tests.Probes
