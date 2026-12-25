import Tests.Boundaries

/-! M0-H11, M0-H12 and M0-H14. The original probes now run against M0.35d.
    The experimental policy below has no authority to certify a yuta term. -/
namespace Tests.Contracts
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Boundaries

def many := arr live natTy natTy
def once := pi .linear live natTy natTy
def ident := lam live natTy (.var 0)

/-- The only proposed change to the call contract. -/
def provides (actual required : Usage) : Bool :=
  actual == required || required == .linear

theorem no_promotion {a : Usage} (h : provides a .unrestricted = true) :
    a = .unrestricted := by cases a <;> simp_all [provides]

theorem trans {a b c : Usage} (h : provides a b = true) (i : provides b c = true) :
    provides a c = true := by cases a <;> cases b <;> cases c <;> simp_all [provides]

-- M0-H11. Recheck only the lambda spine against an expected contract.
-- Source typing (including resource counts) and target formation are separate.
def lambdaFits : Expr → Expr → Expr → Bool
  | .lam b _ e, .pi k u a t, .pi j v d s =>
      b == u && u == v && a == d && provides k j && lambdaFits e t s
  | _, t, s => t == s

def tryLambda (e actual expected : Expr) :=
  result (check .run e actual) == none &&
  result (formation expected) == none && lambdaFits e actual expected

#guard tryLambda betaAfter (contract .unrestricted) (contract .linear)
#guard tryLambda splitAfter (contract .unrestricted) (contract .linear)
#guard !tryLambda betaBefore (contract .linear) (contract .unrestricted)
#guard !tryLambda splitBefore (contract .linear) (contract .unrestricted)

-- At a variable or application result there is no lambda at the leaf.
def varSource := lam live many (.var 0)
def varTarget := arr live many once
def factory := arr live natTy many
def appSource := lam live factory (lam live natTy (app (.var 1) (.var 0)))
def appTy (t : Expr) := arr live factory (arr live natTy t)
#guard result (check .run varSource (arr live many many)) == none
#guard result (check .run appSource (appTy many)) == none
#guard !tryLambda varSource (arr live many many) varTarget
#guard !tryLambda appSource (appTy many) (appTy once)

-- M0-H12. A candidate explicit restriction witness. Test both directions,
-- retaining the same argument contract, domain and dependent result.
def step : Expr → Expr → Bool
  | .pi k b a t, .pi j d x y =>
      provides k j && b == d && a == x && t == y
  | _, _ => false

-- A step retains both the signature and the input contract. It cannot
-- turn a non-reusable function type into a reusable one.
theorem step_policy {k j : Usage} {b d : Binder} {a t x y : Expr}
    (h : step (.pi k b a t) (.pi j d x y) = true) :
    b = d ∧ a = x ∧ t = y ∧ (j = .unrestricted → k = .unrestricted) := by
  simp [step] at h
  obtain ⟨⟨⟨hc, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, fun hj => no_promotion (hj ▸ hc)⟩

-- Deliberately separate evidence from executable wrappers. A certificate
-- at a leaf is checked on its inferred type even when the leaf is a variable.
inductive Evidence where
  | same
  | limit
  | under (next : Evidence)

def fits : Evidence → Expr → Expr → Expr → Bool
  | .same, _, a, b => a == b
  | .limit, _, a, b => step a b
  | .under next, .lam _ _ x, .pi k b a t, .pi j d u v =>
      k == j && b == d && a == u && fits next x t v
  | _, _, _, _ => false

def certifyCall (h : Evidence) (e actual expected : Expr) :=
  result (check .run e actual) == none &&
  result (formation expected) == none && fits h e actual expected

#guard certifyCall (.under .limit) betaAfter (contract .unrestricted) (contract .linear)
#guard certifyCall (.under .limit) varSource (arr live many many) varTarget
#guard certifyCall (.under (.under .limit)) appSource (appTy many) (appTy once)
#guard !certifyCall (.under .limit) betaBefore (contract .linear) (contract .unrestricted)
#guard !certifyCall .limit ident many (pi .linear lin natTy natTy)
#guard !certifyCall .limit ident many (pi .linear ghost natTy natTy)
#guard !certifyCall .limit ident many (pi .linear live natTy many)
#guard !certifyCall .limit ident many (pi .linear live many natTy)

-- Keep the consumer's expected type fixed and revalidate the evidence
-- at each endpoint. The original evidence cannot simply be reused.
#guard certifyCall .same betaBefore (contract .linear) (contract .linear)
#guard !certifyCall .same betaAfter (contract .unrestricted) (contract .linear)
#guard certifyCall (.under .limit) splitAfter (contract .unrestricted) (contract .linear)
#guard !step (arr lin many natTy) (arr lin once natTy)
#guard !step (arr lin once natTy) (arr lin many natTy)

-- An alternative representation using only existing Expr nodes:
-- (λ linear f. λ n. f n) e. The inner function captures f exactly once.
def delegateBody := lam live natTy (app (.var 1) (.var 0))
def limit (e : Expr) := app (lam lin many delegateBody) e
#guard result (check .run (limit ident) once) == none
#guard result (check .run (lam live many (limit (.var 0))) varTarget) == none
#guard result (check .run (lam live factory (lam live natTy
  (limit (app (.var 1) (.var 0))))) (appTy once)) == none
-- Reducing the wrapper removes its linear binder. The expected type now preserves the restriction.
def limitReduced := instantiate delegateBody ident
#guard result (check .run limitReduced once) == none
#guard result (check .run limitReduced many) == none
#guard certifyCall .limit limitReduced many once
#guard !certifyCall .same limitReduced many once

-- M0-H14. A dependent package. Its handler consumes a value of F(n).
def callback (f : Nat) (k : Usage) := pi k lin (atN f 0) natTy
def boxed (f : Nat) (k : Usage) := sigma live lin natTy (callback (f+1) k)
-- Under F, n and g : F(n) ⊸ Nat. Apply a checked one-shot adapter to g.
def adaptDep := app (lam lin (pi .unrestricted lin (atN 2 1) natTy)
  (lam lin (atN 3 2) (app (.var 1) (.var 0)))) (.var 0)
def boxedProducer (e : Expr) := wrap (lam live natTy
  (lam live (callback 1 .unrestricted) (pair (boxed 2 .linear) (.var 1) e)))
def boxedTy := wrapTy (arr live natTy
  (arr live (callback 1 .unrestricted) (boxed 2 .linear)))
#guard result (check .run (boxedProducer (.var 0)) boxedTy) == none
#guard result (check .run (boxedProducer adaptDep) boxedTy) == none
#guard result (formation (wrapTy (arr live (boxed 0 .linear) natTy))) == some .reuse

-- A higher-order client would call the supplied function twice. It is
-- unsound to weaken its input contract just because the callback fits once.
def callTwice := lam live many (lam live natTy
  (app (.var 1) (app (.var 1) (.var 0))))
def doubleTy := arr live many many
def unsafeTy := arr lin once many
#guard result (check .run callTwice doubleTy) == none
#guard result (formation unsafeTy) == none
#guard !certifyCall .limit callTwice doubleTy unsafeTy
#guard result (check .run (app callTwice (limit ident)) many) == some .mismatch

end Tests.Contracts
