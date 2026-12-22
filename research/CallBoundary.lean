import YutaLang.Rows

/-! Pre-B2.7 counterexamples. Deliberately bypass the proposed link
check, not the actual input parser or the two branch checkers. -/
namespace CallBoundary
open YutaLang YutaLang.Rows YutaRun.Direct.Elim

def signal := include_str "../Examples/B26/Signal.yuta"
def reordered := signal.replace "Stop; Wait; Go;" "Go; Wait; Stop;"
def other := ((signal.replace "Signal" "Color").replace "Stop" "Red").replace "Go" "Green"

def load (src : String) := (parseRows src).bind (compileFile 64)

def uncheckedLink (src : String) : YutaLang.E String := do
  let a ← load signal
  let b ← load src
  let l := a.layout
  let x ← lower [] l.names (YutaRun.Direct.width (l.root.decl::l.ds))
    (← expand l [] (.call "Stop" []))
  let pay := supply 64 l.root.decl l.ds
  let p ← produce 64 a.task pay.2 x
  let v ← pipeline p a.table 64
  -- v denotes Go in its original environment.
  let w ← run b.table 64 v
  render b.layout 64 b.layout.result w

#guard (uncheckedLink signal).toOption == some "Wait"
#guard (uncheckedLink other).toOption == some "Wait"
#guard (uncheckedLink reordered).toOption == some "Go"
#guard ((load reordered).bind fun c => execute 64 c "Go").toOption == some "Wait"

def mirror := include_str "../Examples/B26/Mirror.yuta"
def unchanged := mirror.replace "Join(right, mark, left)" "Join(left, mark, right)"
def sample := "Join(Text(A), B, Blank)"
def once (src : String) := (load src).bind fun c => execute 64 c sample
def twice (src : String) := (load src).bind fun c => (execute 64 c sample).bind (execute 64 c)
#guard (twice mirror).toOption == some sample && (twice unchanged).toOption == some sample
#guard (once mirror).toOption == some "Join(Blank, B, Text(A))"
#guard (once unchanged).toOption == some sample

end CallBoundary
