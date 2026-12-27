"""E5 with the current grammar. Both orders of the two version arguments."""
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

bin_path = Path(__file__).resolve().parents[2] / ".lake/build/bin/yuta"


def check(*args):
    p = subprocess.run([bin_path, *args], text=True, capture_output=True, timeout=20)
    print(args[0], args[1].stem, args[args.index("--") + 1].stem, p.stdout.strip().splitlines()[0:1])
    assert p.returncode == 0 and p.stdout.startswith(
        "exchangeable" if args[0] == "--exchange" else "equivalent"
    ), (p.stdout, p.stderr)


with tempfile.TemporaryDirectory() as td:
    directory = Path(td)
    move = directory / "Move.yuta"
    move.write_text("Proof M : Exchange { law get_same { refl } }")
    versions = []
    for name, body in [
        ("Direct", "match e { refl => refl; }"),
        ("Forward", "let h: a == b = match e { refl => refl; }; rewrite h; refl"),
        ("Reverse", "let h: a == b = match e { refl => refl; }; rewrite <- h; refl"),
    ]:
        path = directory / (name + ".yuta")
        path.write_text("Spec P { data N { Z; S(N); } fn get: N; law unit: get == Z; "
                        "law cancel(a:N, b:N, e:S(a) == S(b)): a == b { " + body + " } }")
        impl = directory / (name + "Impl.yuta")
        value = "(Z, refl)".join(body.rsplit("refl", 1))
        impl.write_text("Impl I : P { fn helper(a:N, b:N, e:S(a) == S(b)): (N, a == b) { " +
                        value + " } fn get { let (x,h) = helper(Z,Z,refl); x } } "
                        "Proof R : P for I { law unit { refl } }")
        versions.append((path, impl))
    for (left, old), (right, new) in permutations(versions, 2):
        check("--compare", left, "--", right)
        check("--exchange", left, old, "--", right, new, "--", move)
