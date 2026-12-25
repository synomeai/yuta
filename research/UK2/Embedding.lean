import research.UK2.Syntax
import YutaCore.Syntax
namespace UK2

-- The old kernel is used here only, to compare it with UK2.
def embed : YutaCore.Term n → Expr
  | .univ l => .univ l
  | .var i => .var i.val
  | .pi k b a t => .pi k b (embed a) (embed t)
  | .lam k b a t => .lam k b (embed a) (embed t)
  | .app f x => .app (embed f) (embed x)
  | .sigma b c a t => .sigma b c (embed a) (embed t)
  | .pack s x y => .pack (embed s) (embed x) (embed y)
  | .split x m t => .split (embed x) (embed m) (embed t)

-- No implicit wraparound on re-entry into the scoped syntax.
def restore (n : Nat) : Expr → Option (YutaCore.Term n)
  | .univ l => some (.univ l)
  | .var i => YutaCore.Term.var? n i
  | .pi k b a t => do return .pi k b (← restore n a) (← restore (n+1) t)
  | .lam k b a t => do return .lam k b (← restore n a) (← restore (n+1) t)
  | .app f x => do return .app (← restore n f) (← restore n x)
  | .sigma b c a t => do return .sigma b c (← restore n a) (← restore (n+1) t)
  | .pack s x y => do return .pack (← restore n s) (← restore n x) (← restore n y)
  | .split x m t => do return .split (← restore n x) (← restore (n+1) m) (← restore (n+2) t)
  | _ => none

theorem roundTrip (t : YutaCore.Term n) : restore n (embed t) = some t := by
  induction t <;> simp_all [embed,restore]

theorem faithful {s t : YutaCore.Term n} (h : embed s = embed t) : s = t := by
  have eq := congrArg (restore n) h
  simpa only [roundTrip, Option.some.injEq] using eq

#print axioms roundTrip
#print axioms faithful
end UK2
