import Tests.Link
import research.B61.Auto

namespace B61.Intro
open YutaCore YutaUsage YutaLink.Tests

-- Only introduction and the innermost assumption. Search is untrusted.
-- A successful result contains a real accepted kernel term and plan.
def candidate : {n : Nat} → Term n → Option (Term n)
  | _,.pi calls m a t => (candidate t).map (.lam calls m a)
  | 0,_ => none
  | _+1,_ => some (.var 0)

def solve (fuel : Nat) (a : Term 0) :
    YutaCheck.Result (Σ t : Term 0, {p // Accepted .nil t a p}) := do
  let some t := candidate a | throw .unknown
  return ⟨t,← YutaCheck.certify fuel .nil t a⟩

theorem typed {n a result} (_ : solve n a = .ok result) :
    HasType .nil result.1 a := result.2.property.typed

#guard candidate (law update : Term 0) == some witness
#guard (solve 12 (law update)).isOk
#guard (solve 12 (law wrapped)).isOk
#guard (solve 12 (law rebuild)).isOk
#guard !(solve 12 (law unchanged)).isOk
#guard !(solve 0 (law update)).isOk
-- Nonconvertible functions can implement the same law.
#guard !(YutaCheck.convert 12 (n := 0) update rebuild).isOk
-- Conversion alone permits reflexivity on an ill-budgeted term.
def bad : Term 0 := .lam .once lin (.univ 1) (.univ 0)
#guard (YutaCheck.convert 12 bad bad).isOk
#guard match YutaCheck.certify 12 .nil bad (.pi .once lin (.univ 1) (.univ 1)) with
  | .error (.rejected .binder) => true
  | _ => false

end B61.Intro
