"""Compare two certified readers and exercise malformed source and host inputs."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def test_cli():
    sample = Path("Examples/Buffer/Sample.yuta").read_text()
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "Sample.yuta"

        def check(source, *args, error=None):
            file.write_text(source)
            cmd, *rest = args
            p = run([".lake/build/bin/k105", cmd, file, *rest], text=True, capture_output=True)
            assert p.returncode == (1 if error else 0), (args, source, p)
            if error:
                assert not p.stdout and error in p.stderr, (error, p)
            return p.stdout.strip()

        count = 0
        for n in range(1, 6):
            xs = [10 * n + x for x in range(n)]
            for i in range(n):
                for j in range(n):
                    src = (sample.replace("acquire(3)", f"acquire({n})")
                           .replace("a, 0", f"a, {i}").replace("b, 2", f"b, {j}"))
                    for reader in ["indexed", "sequential"]:
                        out = check(src, "run", reader, "--", *map(str, xs))
                        assert out == f"read={xs[i]},{xs[j]} released=42 next-generation=6"
                        count += 1
        assert check(sample, "check", "indexed") == "length=3 pending=buffer"
        for bad, err in [
            (sample.replace("acquire(3)", "acquire(0)"), "index out of bounds"),
            (sample.replace("b, 2", "b, 3"), "index out of bounds"),
            (sample.replace("return(a, b)", "return(a, a)"), "invalid linear return"),
            (sample.replace("return(a, b)", "return(b, a)"), "invalid linear return"),
            (sample.replace("return(a, b)", "return(a)"), "both readers required"),
            (sample.replace("release(restored)", "release(buf)"), "wrong or stale"),
            (sample.replace("read(a", "read(buf"), "expected current reader"),
            (sample.replace("as (a, b)", "as (a, a)"), "aliased binding"),
            (sample.replace("return(a, b)", "return(a, z)"), "unknown loan"),
            (sample.replace("as restored", "as buf"), "fresh owner"),
        ]:
            check(bad, "check", "indexed", error=err)
        for values in [[], ["1", "2"], ["1", "2", "3", "4"]]:
            check(sample, "run", "indexed", "--", *values, error="length mismatch")
        check(sample, "check", error="missing reader")
        check(sample, "check", "indexed", "sequential", error="ambiguous readers")
        check(sample, "check", "other", error="unknown reader")
        print(f"{count} buffer executions and 16 rejections passed")


if __name__ == "__main__":
    test_cli()
