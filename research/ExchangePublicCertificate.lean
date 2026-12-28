import research.PrinciplesRulesLeast

/-! Finite witnesses even for infinite carriers, with nondeterministic steps.
The supplied list must enumerate every outgoing edge of each tested state. -/
namespace Yuta.Foundation.Certificate
variable {X A O : Type} (view : X → O) (edges : X → List (A × X))

def sys : System X A O := ⟨view,fun x a z => (a,z) ∈ edges x⟩

variable [DecidableEq A]

def matchAll (r : X → X → Bool) (x y : X) : Bool :=
  (edges x).all fun p => (edges y).any fun q => decide (p.1 = q.1) && r p.2 q.2

theorem match_iff (r : X → X → Bool) (x y : X) :
    matchAll edges r x y = true ↔ Forward (sys view edges) (fun a b => r a b = true) x y := by
  simp only [matchAll,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h a z step
    obtain ⟨⟨b,w⟩,mem,e,u⟩ := h (a,z) step
    change a = b at e
    subst b
    exact ⟨w,mem,u⟩
  · rintro h ⟨a,z⟩ step
    obtain ⟨w,p,t⟩ := h a z step
    exact ⟨(a,w),p,rfl,t⟩

variable [DecidableEq X] [DecidableEq O]

def check (r : List (X × X)) : Bool :=
  r.all fun (x,y) => decide (view x = view y) &&
    matchAll edges (fun a b => decide ((a,b) ∈ r)) x y &&
    matchAll edges (fun a b => decide ((b,a) ∈ r)) y x

theorem exactCheck (r : List (X × X)) :
    check view edges r = true ↔ Stable (sys view edges) (fun a b => (a,b) ∈ r) := by
  simp only [check,List.all_eq_true,Prod.forall,Bool.and_eq_true,decide_eq_true_eq,
    match_iff view]
  constructor
  · intro h
    exact ⟨fun p => (h _ _ p).1.1,fun p => (h _ _ p).1.2,fun p => (h _ _ p).2⟩
  · intro h a b p
    exact ⟨⟨h.see p,h.go p⟩,h.back p⟩

theorem sound {r : List (X × X)} {x y} (ok : check view edges r = true) (p : (x,y) ∈ r) :
    Same (sys view edges) x y := ⟨_,(exactCheck view edges r).mp ok,p⟩

end Yuta.Foundation.Certificate
