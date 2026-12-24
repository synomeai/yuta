import YutaLang.Thread
import YutaLang.Resolve
import research.B62.Direct

namespace LocalStudy
open YutaLang YutaRun.Direct YutaRun.Direct.Elim YutaRun.Meaning
open YutaLang.Rows YutaLang.Thread

-- Only the checked VM fragment crosses the two front ends.
def extract (code : YutaRun.Code) : E YutaRun.Code := do
  let .pair (.lam false (.lam false (.lam false (.lam true (.lam true body))))) .absent := code
    | throw "unexpected ABI"
  unless body = B62.Direct.instruction do throw "not the canonical transition"
  return body

def fromSource (src : String) : E YutaRun.Code := do
  let pkg ← load 256 (← parse src) "Sequence"
  let out ← assemble 256 pkg ["Impl.Steps","Proof.Transfer"]
  let some code := YutaRun.emit out.plan | throw "missing projection"
  extract code

theorem identical {c v} (h : extract c = .ok v) (f : Rows.File) :
    Thread.compileWith f (fun _ => .ok v) = Thread.compile f := by
  unfold extract at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' first | split at h | contradiction
  all_goals
    simp_all [Thread.compile,B62.Direct.sameCode]

end LocalStudy

namespace LocalStudy
open YutaLang YutaLang.Thread YutaLang.Rows YutaRun.Direct
open B62.Direct

-- Compare the entire body before cutting the action with the specialized
-- state/reply update. The action may be any closure satisfying this one call.
theorem body (op s h t r : V) (tail : List V)
    (stepOK : YutaRun.eval 15 (h::s::op::.pair s h::tail) (.app (.slot 2) (.slot 1)) =
      .ok (.pair t r))
    (ht : t ≠ .absent) (hr : r ≠ .absent) (hh : h ≠ .absent) :
    YutaRun.eval 17 (op::.pair s h::tail) instruction =
      .ok (.pair t (.pair r h)) := by
  unfold instruction
  rw [YutaRun.eval]
  change YutaRun.eval 16 (h::s::op::.pair s h::tail) _ = _
  rw [YutaRun.eval, stepOK]
  cases t <;> cases r <;> cases h <;> first | contradiction | rfl

-- Test adapter only. External pages are checked against the destination
-- family. Reconstruct the history in the ordinary inductive encoding.
def event {k : Key} : Entry k → E (String × List V)
  | .handled "Busy" => .ok ("Retried",[])
  | .handled _ => .error "unexpected reaction"
  | .returned y => do
    let some name := [("Stored","Saved"),("Busy","Refused"),("Taken","Read"),
      ("Vacant","Miss")].lookup y.name | throw "unknown tag"
    return (name,y.args)

def logOf (k : Key) {src : Key} (events : List (Entry src)) : E (Seal k 255) := do
  let mut s : Seal k 255 ← enclose (← tagOf k "Nil") []
  for e in events.reverse do
    let (name,args) ← event e
    s ← enclose (← tagOf k name) (.child s :: args.map Piece.param)
  return s

def replay (d : Driver) (acc : Key) (source : String) : E String := do
  let (s,xs) ← input d source
  let (store,_) ← execute d s xs 65536
  let j ← tagOf acc "End"
  let [_,k] ← acc.fields j | throw "layout"
  let history ← logOf k store.entries
  let result ← groupAt (n := 255) acc j [.raw store.current,.checked k history]
  -- Full receiver audit kept deliberately as an independent check.
  let _ ← certify acc 256 result.val
  display 256 acc result.val

end LocalStudy
