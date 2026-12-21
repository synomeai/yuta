"""Run from the repository root after lake build k103 f12."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def invoke(tool, *args, ok=True):
    result = run([Path(".lake/build/bin") / tool, *args],
                 capture_output=True, text=True)
    assert result.returncode == (0 if ok else 1), (args, result)
    return result.stdout if ok else result.stderr


def test_cli():
    providers = ["forward", "reverse"]
    replies = ["ok", "reject", "lost"]
    for name, a, b, x, y in product(["Once", "Retry"], providers, providers, replies, replies):
        src = Path("Examples/Retry") / (name + ".yuta")
        expected = invoke("k103", "run", src, a, b, x, y)
        assert invoke("f12", src, a, b, x, y, "grant") == expected

    retry = Path("Examples/Retry/Retry.yuta")
    assert "missing host grant" in invoke(
        "f12", retry, "forward", "reverse", "ok", "ok", "empty", ok=False)
    assert "refused write" in invoke(
        "f12", retry, "forward", "broken", "ok", "ok", "grant", ok=False)
    with TemporaryDirectory() as directory:
        stale = Path(directory) / "Stale.yuta"
        stale.write_text(retry.read_text().replace("submit(next)", "submit(ticket)"))
        assert "stale" in invoke(
            "f12", stale, "forward", "reverse", "ok", "ok", "grant", ok=False)


if __name__ == "__main__":
    test_cli()
    print("72 compiled/reference pairs and 3 rejections passed")
