import Yuta.Kernel_ResourceConservation
import Yuta.Kernel_Weaving

namespace Yuta.Decision.CompositionTests
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory

/-- Global names replaced by terms, as linking does it. -/
def rename (globals : List (String × Expr)) : Expr → Expr := (place id globals).act

def trial : E Unit := do
  let bit := fam "B" []
  let z := intro "B" 0 []
  let o := intro "B" 1 []
  let d ← declareData {} "B" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let x := var 0
  let y := var 1
  let b : Binder := ⟨lin,bit⟩
  -- A : Type, v : A ⊢ v : A. First choose A, leaving v open, then supply v.
  let g : Ctx := [⟨lin,x⟩,.index (.univ 0)]
  Request.check ⟨g,y⟩ d x
  let first := up (plug [bit])
  let last := plug [z]
  Request.check ⟨[b],run first y⟩ d (run first x)
  let both := run last ∘ first
  Request.check ⟨[],run both y⟩ d (run both x)
  unless run both x == z && run both y == bit do throw "dependent supply"
  let wrong := plug [.univ 0,bit]
  let .error msg := Request.check ⟨[],run wrong y⟩ d (run wrong x) | throw "wrong type"
  unless msg.startsWith "type mismatch" do throw msg
  -- A free variable introduced under a lambda must stay free.
  let body := lam .many .index bit y
  unless run (plug [x]) body == body && run (plug [y]) body == lam .many .index bit (.var 2)
    do throw "variable capture"
  -- Check actual pair terms, not just the list of their providers.
  let ty := sigma lin lin bit bit
  let pair := pack ty x y
  Request.check ⟨[b,b],ty⟩ d pair
  Request.check ⟨[b],bit⟩ d x
  let bad := run (plug [x,x]) pair
  discard <| Request.measure ⟨[b],ty⟩ d bad true
  let .error "binder usage" := Request.check ⟨[b],ty⟩ d bad | throw "alias"
  -- All in-scope assignments for 0,1,2 external resources, restricted to scope.
  for n in [:3] do
    let ctx := List.replicate n b
    let choices := [z,o] ++ (List.range n).map var
    for a in choices do
      for c in choices do
        let term := run (plug [a,c]) pair
        discard <| Request.measure ⟨ctx,ty⟩ d term true
        let once := (List.range n).all fun i => [a,c].count (var i) == 1
        match classify (Request.check ⟨ctx,ty⟩ d term) with
        | .accepted _ => unless once do throw "accepted alias or drop"
        | .rejected e => unless !once && e == "binder usage" do throw e
        | .unknown e => throw e
  -- A global hole and a locally bound slot agree only after explicit abstraction here.
  let name := "Spec.value"
  let term := pack ty (.global name) z
  let linked := rename [(name,o)] term
  unless linked == pack ty o z && linked != run (plug [o]) term do throw "global rename"
  let abstracted := rename [(name,x)] term
  unless run (plug [o]) abstracted == linked do throw "local bridge"
  Request.check ⟨[],ty⟩ d linked
  -- The same naive abstraction under a binder captures the inserted variable.
  let under := lam .many .index bit (.global name)
  unless run (plug [o]) (rename [(name,x)] under) !=
    rename [(name,o)] under do throw "naive abstraction"
  unless run (plug [o]) (lam .many .index bit y) == rename [(name,o)] under
    do throw "depth-aware abstraction"

#eval show IO Unit from do
  IO.ofExcept trial
  IO.println "M1-K4: dependent DI, capture, 29 resource cases and global linking passed"
end Yuta.Decision.CompositionTests
