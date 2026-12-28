"""変更前の計測専用。元の分割と結合の間に時計を挟み、再読までを測る。
既存のビルドから、この作業場所のオブジェクトだけを使う。
"""
from pathlib import Path
import subprocess as sp
root = Path.cwd()
out = root / ".work/bench"
out.mkdir(parents=True, exist_ok=True)
def original(file):
    rev = "888b60e529289ba717503d2173fefcf1a02115b4"
    return sp.check_output(["git","show",f"{rev}:Yuta/Surface/{file}.lean"],text=True)

link = original("Link")
main = original("Main")
tail = link.split("let parts ← splitting all diagnose\n")[1].split("/-- The one builder")[0]
code = """namespace Surface
def downstream (all : List Module) (parts : List Part) : Steps (Except Refused Built) := do
""" + tail + """
def profile (ms : List Module) : IO (Err Built) := do
  let t ← IO.monoNanosNow
  let all := oneName ms
  let parts := splitParts all
  let u ← IO.monoNanosNow
  let b := parts.bind fun ps => ((downstream all ps).last.bind fun
    | .ok b => .ok b
    | .error _ => .error "refused")
  let v ← IO.monoNanosNow
  IO.eprintln s!"split {u-t} link {v-u}"
  return b
end Surface
"""
main = main.replace("private def usage", code + "\nprivate def usage")
main = main.replace("match made : build all with", "match ← (liftM (profile all) : Run (Err Built)) with")
main = main.replace("return some (release (← MonadExcept.ofExcept (finishBuild build all raw made))))", """let t ← IO.monoNanosNow
      let r := Reread.everything all raw
      IO.eprintln s!"read {(← IO.monoNanosNow)-t}"
      discard <| MonadExcept.ofExcept r
      return some raw)""").replace("Run (Option (CheckedWorld build all))","Run (Option Built)")
main = main.replace("use choice b","return 0").replace("  let source ← readAll files\n  withChecked", """  let t ← IO.monoNanosNow
  let source ← readAll files
  IO.eprintln s!"parse {(← IO.monoNanosNow)-t}"
  withChecked""")
main = main.replace("match ← go.run with","let t ← IO.monoNanosNow\n  let r ← go.run\n  IO.eprintln s!\"total {(← IO.monoNanosNow)-t}\"\n  match r with")
(out/"Base.lean").write_text(main)
rsp = Path(".lake/build/bin/yuta.rsp").read_text().splitlines()
objs = [str(root/".lake"/s.split("/.lake/")[1].strip('"')) for s in rsp[1:] if s.endswith('.o.export"')]
sp.run(["lake","env","lean","-c",out/"Base.c",out/"Base.lean"], check=True)
sp.run(["leanc","-O3","-o",out/"base",out/"Base.c",*objs], check=True)
