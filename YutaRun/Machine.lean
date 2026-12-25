import YutaCore.UsageLaws
import YutaRun.Code

namespace YutaRun
open YutaCore YutaUsage

def emit : {n : Nat} → Plan n → Option Code
  | _, .missing => none
  | _, .var i => some (.slot i.val)
  | _, .lam b p => return .lam b.live (← emit p)
  | _, .app b f x => do
    let fn ← emit f
    if b.live then return .app fn (← emit x)
    return .app fn .absent
  | _, .pack b c a d => do
    let l ← if b.live then emit a else some .absent
    let r ← if c.live then emit d else some .absent
    return .pair l r
  | _, .split _ _ p t => return .split (← emit p) (← emit t)

end YutaRun
