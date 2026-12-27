"""Run via the heavy-job wrapper from the repository root."""
from pathlib import Path
import re, subprocess, tempfile

src = Path("Tests/OneParser.lean").read_text()
start = src.index("  let mut programs :=")
end = src.index("end Tests.OneParser", start)
cases = [
    "Spec S@2 {}", "Library L@2 {}", "Impl I@2 : S {}", "Proof P@2 : S(I) {}",
    "Spec S { fn f@2: T; }", "Spec S { law a@2: L == L; }",
    "Spec S { data B@2 { L; } }", "Spec S { data B { L@2; } }",
    "Spec (I, P) : S@12 {}", "Library L { fn f@3: B { X } }",
]
# Keep the two parsers and their comparison intact. Check the unversioned
# spelling too, so an unrelated syntax error cannot count as a rejection.
loop = ""
for case in cases:
    plain = re.sub(r"@\d+", "", case)
    loop += f'  unless ← compare w names parser "control" "{plain}" do throw (IO.userError "control failed")\n'
    if "L@2;" in case:
        loop += f'  try\n    discard <| compare w names parser "version" "{case}"\n    throw (IO.userError "expected mismatch")\n  catch e =>\n    unless e.toString.contains "only Lean refuses" do throw e\n    IO.println e.toString\n'
        continue
    loop += f'  if ← compare w names parser "version" "{case}" then throw (IO.userError "accepted {case}")\n'
loop += f'  IO.println s!"{{by_}}: {len(cases)} pairs, constructor mismatch reproduced"\n\n'
with tempfile.TemporaryDirectory(dir=".work") as d:
    path = Path(d, "Versions.lean")
    path.write_text(src[:start] + loop + src[end:])
    subprocess.run(["lake", "env", "lean", "--run", path], check=True)
