"""Run from the repository root after lake build yuta k101."""
import ast
import itertools
from pathlib import Path
import subprocess
import tempfile


def run(tool, *args, ok=True):
    result = subprocess.run(
        [Path(".lake/build/bin") / tool, *args], capture_output=True, text=True
    )
    if result.returncode != (0 if ok else 1):
        raise RuntimeError((args, result.stderr))
    return result.stdout


def expr(order):
    x, y, z = order
    return f"({x}, ({y}, {z}))"


def execute(src, args):
    a, (b, c) = ast.literal_eval(run("yuta", "run", src, *map(str, args)))
    return a, b, c


def test_cli():
    with tempfile.TemporaryDirectory() as directory:
        def put(name, data):
            path = Path(directory) / (name + ".yuta")
            path.write_text(data, encoding="utf-8")
            return path

        for command, src, args, expected in [
            ("impl", "Reference", "12", (2, 1)),
            ("proof", "Unproved", "12", (2, 1)),
            ("infer", "Reader", "12", (2, 1)),
            ("move", "Move", "123", (2, (3, 1))),
        ]:
            partial = Path("Examples/Completion") / (src + ".yuta")
            run("yuta", "check", partial, ok=False)
            out = put("out", run("k101", command, partial))
            run("yuta", "check", out)
            assert ast.literal_eval(run("yuta", "run", out, *args)) == expected

        for c, g in itertools.product(itertools.permutations("xyz"), repeat=2):
            client = put("client",
                "Impl C {fn f(A:Type,linear x:A,linear y:A,linear z:A){"
                + expr(c) + "}}")
            goal = put("goal",
                "Spec G {fn f(A:Type,linear a:A,linear b:A,linear c:A):(A,(A,A));"
                "fn law: Eq(f,fn(x,y,z){" + expr(g) + "});}")
            req = put("req", run("k101", "require", goal, client))
            provider = put("provider", run("k101", "impl", req))
            consumer = put("consumer", run("k101", "infer", client))
            target = put("target", run("k101", "impl", goal))
            args = (1, 2, 3)
            expected = tuple("xyz".index(i) + 1 for i in g)
            assert execute(target, args) == expected
            assert execute(consumer, execute(provider, args)) == expected


if __name__ == "__main__":
    test_cli()
    print("K10.1a–d and 36 K10.1e compositions passed")
