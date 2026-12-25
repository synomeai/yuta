import research.UK25.Projection

namespace B64C2
open UK2 UK25

-- Whatever value stands beside it, an erased proof never reaches the observation.
theorem preserve (d : Env) (n : Nat) (a t x proof : Expr) {v : View}
    (value : payload d n x = .ok v) :
    payload d (n+1) (.pack (.sigma (.pass .linear) (.pass .erased) a t) x proof) = .ok (.pair [v]) := by
  simp [payload,visible,YutaUsage.Mode.live,value,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms preserve
end B64C2
