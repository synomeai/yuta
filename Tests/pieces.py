"""Every part owes all of its declarations, regardless of imports or file order."""
from pathlib import Path
import subprocess
import tempfile

YUTA = Path(__file__).resolve().parents[1] / ".lake/build/bin/yuta"
SPEC = "Spec Q { data B { L; H; } data T; fn f: B; fn g: B; law a: f == L; law b: f == L; }"
IMPL = "Impl I : Q { data T { X; } fn f { L } fn g { H } }"
PROOF = "Proof P : Q(I) { law a { refl } law b { a } }"


def check(files, *errors):
    result = subprocess.run([YUTA, *files], text=True, capture_output=True, timeout=30)
    out = result.stdout + result.stderr
    assert result.returncode == int(bool(errors)), out
    for error in errors:
        assert error in out, (error, out)


with tempfile.TemporaryDirectory() as tmp:
    def part(name, text):
        path = Path(tmp, name + ".yuta")
        path.write_text(text)
        return path

    q = part("Spec", SPEC)
    i = part("Impl", IMPL)
    p = part("Proof", PROOF)
    check([q, i, p])
    for use in ("", "use I; "):
        j = part("J", "Impl J : Q { " + use + "fn g { H } }")
        a = part("I", "Impl I : Q { data T { X; } fn f { L } }")
        for files in [[q, a, j, p], [p, j, a, q]]:
            check(files, "unfinished", "I.yuta:1:", "I: nothing fills Q.g", "J.yuta:1:",
                  "J: nothing fills Q.T", "J: nothing fills Q.f", "Spec.yuta:1:")
    for use in ("", "use P; "):
        b = part("R", "Proof R : Q(I) { " + use + "law b { a } }")
        a = part("P", "Proof P : Q(I) { law a { refl } }")
        for files in [[q, i, a, b], [b, a, i, q]]:
            check(files, "P.yuta:1:", "P: nothing fills Q.b", "R.yuta:1:", "R: nothing fills Q.a")
    check([q, i, part("Bad", PROOF.replace("law a", "fn f { L } law a"))], "only an Impl")
    check([q, i, part("Bare", PROOF.replace("Q(I)", "Q"))], "Proof P : Q(ImplName)")
    check([q, i, p, p], "module P appears twice")
print("Each Impl and each Proof fills its own holes.")
