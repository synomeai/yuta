"""Only predecessors contribute fillings, regardless of imports or file order."""
from pathlib import Path
import subprocess
import tempfile

YUTA = Path(__file__).resolve().parents[1] / ".lake/build/bin/yuta"
SPEC = "Spec Q { data B { L; H; } data T; fn f: B; fn g: B; law a: f == L; law b: f == L; }"
IMPL = "Impl I : Q { data T { X; } fn f { L } fn g { H } }"
PROOF = "Proof P : Q(I) { law a { refl } law b { a } }"


def check(files, *errors, opened=(), choices=None):
    result = subprocess.run([YUTA, *files], text=True, capture_output=True, timeout=30)
    out = result.stdout + result.stderr
    assert result.returncode == int(bool(errors)), out
    if not errors:
        expected = "checked" + (", open: " + ", ".join(opened) if opened else "")
        if choices:
            expected += f"\nQ can be {choices}; choose one in the Spec header"
        assert out.strip() == expected, (expected, out)
    for error in errors:
        assert error in out, (error, out)
    return out


with tempfile.TemporaryDirectory() as tmp:
    def part(name, text):
        path = Path(tmp, name + ".yuta")
        path.write_text(text)
        return path

    def selected(files, path, *missing):
        # A chosen prefix leaves exactly these holes, even with all siblings present.
        ref = part("Spec", SPEC.replace("Spec Q", f"Spec {path[-1]} : Q"))
        check([ref, *files], opened=missing)
        # An explicit unfinished step also reports each goal at its declaration.
        chain = ", ".join((*path, "?rest"))
        ref = part("Spec", SPEC.replace("Spec Q", f"Spec ({chain}) : Q"))
        out = check([ref, *files], "unfinished", f"?rest : Q({path[-1]})")
        holes = [line for line in out.splitlines() if "nothing fills " in line]
        assert all(line.startswith(f"{ref}:1:") for line in holes), out
        assert [line.split("nothing fills ")[1] for line in holes] == list(missing), out
        part("Spec", SPEC)

    all_holes = ("Q.T", "Q.f", "Q.g", "Q.a", "Q.b")
    q = part("Spec", SPEC)
    i = part("Impl", IMPL)
    p = part("Proof", PROOF)
    check([q, i, p])
    j = part("J", "Impl J : Q { fn g { H } }")
    a = part("I", "Impl I : Q { data T { X; } fn f { L } }")
    for files in [[q, a, j, p], [p, j, a, q]]:
        check(files, opened=all_holes, choices="(I, P) or J")
    selected([a, j, p], ("I",), "Q.g", "Q.a", "Q.b")
    selected([a, j, p], ("I", "P"), "Q.g")
    selected([a, j, p], ("J",), "Q.T", "Q.f", "Q.a", "Q.b")
    j.write_text("Impl J : Q { use I; fn g { H } }")
    for files in [[q, a, j, p], [p, j, a, q]]:
        check(files, "J.yuta:1:1: J imports an extension outside its path")
    j.write_text("Impl J : Q(P) { fn g { H } }")
    check([q, a, j, p])

    b = part("R", "Proof R : Q(I) { law b { a } }")
    a = part("P", "Proof P : Q(I) { law a { refl } }")
    for files in [[q, i, a, b], [b, a, i, q]]:
        check(files, opened=all_holes, choices="(I, P) or (I, R)")
    selected([i, a, b], ("I", "P"), "Q.b")
    selected([i, a, b], ("I", "R"), "Q.a")
    b.write_text("Proof R : Q(I) { use P; law b { a } }")
    for files in [[q, i, a, b], [b, a, i, q]]:
        check(files, "R.yuta:1:1: R imports an extension outside its path")
    b.write_text("Proof R : Q(P) { law b { a } }")
    check([q, i, a, b])

    check([q, i, part("Bad", PROOF.replace("law a", "fn f { L } law a"))], "Bad.yuta:1:", "two fillings of Q.f")
    check([q, i, part("Bare", PROOF.replace("Q(I)", "Q"))], "Bare.yuta:1:", "the two sides differ", "⊢ f == L")
    check([q, i, p, p], "module P appears twice")
print("Only the chosen path fills the Spec; sibling declarations stay separate.")
