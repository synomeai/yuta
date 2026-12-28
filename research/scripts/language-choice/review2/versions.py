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
    "Spec S { data B { L(x@2: T); } }", "Spec S { data B[A@2] { L; } }",
    "Spec S { data B(i@2: T) { L; } }", "Spec S { fn f[A@2](x: A): A; }",
    "Spec S { fn f(x@2): T; }", "Spec S { law a(x@2: B): x == x; }",
    "Spec S { fn f: (x@2: T) -> T; }", "Spec S { fn f: (x@2: T, T); }",
    "Library M { fn f { fn(x@2) { x } } }", "Library M { fn f { let L(x@2) = a; x } }",
    "Library M { fn f { match a as e@2 { L => a; } } }",
    "Library M { fn f { match a { L(x@2) => x; } } }",
    "Impl I : S@2 { data B { L@2; } }",
]
# Keep the two parsers and their comparison intact. Check the unversioned
# spelling too, so an unrelated syntax error cannot count as a rejection.
loop = ""
for case in cases:
    plain = re.sub(r"@\d+", "", case)
    loop += f'  unless ← compare w names parser "control" "{plain}" do throw (IO.userError "control failed")\n'
    loop += f'  if ← compare w names parser "version" "{case}" then throw (IO.userError "accepted {case}")\n'
for case in ["Library M { use S@2; fn f: B@2 { L@2 } }", "Proof P : S@2 { law a@2 { refl } }",
             "Library M { fn f { match a { L@2(x) => x; } } }"]:
    loop += f'  unless ← compare w names parser "reference" "{case}" do throw (IO.userError "refused {case}")\n'
loop += f'  IO.println s!"{{by_}}: {len(cases)} pairs, 3 versioned references accepted"\n\n'
Path(".work").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=".work") as d:
    path = Path(d, "Versions.lean")
    path.write_text(src[:start] + loop + src[end:])
    subprocess.run(["lake", "env", "lean", "--run", path], check=True)
