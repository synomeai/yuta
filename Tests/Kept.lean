import Yuta.Surface.Search

/-! An answer of the search has what was written, apart from the holes. -/
namespace Tests.Kept
open Surface

private def read (s : String) : List Module := match parse "kept" s with | .ok ms => ms | .error _ => []
private def start := read "Spec A { data N { Z; S(N); } fn f(n: N): N { n } law l(n: N): f(n) == n; }
Proof ByA : A {  law l(n: N): f(n) == n { ?p } }"
private def against (s : String) : Bool := !start.isEmpty && kept start [] (read s)

#guard against "Spec A { data N { Z; S(N); } fn f(n: N): N { n } law l(n: N): f(n) == n; }
Proof ByA : A {  law l(n: N): f(n) == n { refl } }"
-- Another body, another claim, another type, and a declaration or a module too many or too few.
#guard !against "Spec A { data N { Z; S(N); } fn f(n: N): N { Z } law l(n: N): f(n) == n; }
Proof ByA : A {  law l(n: N): f(n) == n { refl } }"
#guard !against "Spec A { data N { Z; S(N); } fn f(n: N): N { n } law l(n: N): n == n; }
Proof ByA : A {  law l(n: N): n == n { refl } }"
#guard !against "Spec A { data N { Z; T(N); } fn f(n: N): N { n } law l(n: N): f(n) == n; }
Proof ByA : A {  law l(n: N): f(n) == n { refl } }"
#guard !against "Spec A { data N { Z; S(N); } fn f(n: N): N { n } }"
#guard !against "Spec A { data N { Z; S(N); } fn f(n: N): N { n } law l(n: N): f(n) == n; }
Proof ByA : A {  law l(n: N): f(n) == n { refl } } Spec B { }"
#guard !against ""

-- The search finds one, and it says so.
#guard match fillHoles start with | .ok (f::_,_) => kept start f.more f.program | _ => false

end Tests.Kept
