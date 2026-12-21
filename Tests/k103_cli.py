"""Run from the repository root after lake build k102 k103."""
from itertools import product
from pathlib import Path
from subprocess import run


def command(tool, *args, ok=True):
    result = run([Path(".lake/build/bin") / tool, *args],
                 capture_output=True, text=True)
    assert result.returncode == (0 if ok else 1), (args, result)
    return result.stdout.splitlines() if ok else result.stderr


def test_cli():
    providers = ["forward", "reverse"]
    replies = ["ok", "reject", "lost"]
    for name, a, b, x, y in product(["Once", "Retry"], providers, providers, replies, replies):
        src = Path("Examples/Retry") / (name + ".yuta")
        mode = "same" if a == b else "move"
        receipt = command("k102", "run", src, mode, x, y)
        actual = command("k103", "run", src, a, b, x, y)
        expected = [(2, 40), (3, 50)]
        if x != "reject" or (name == "Retry" and y != "reject"):
            expected.append((17, 600))
        assert actual == receipt + [f"saved={expected}"], (name, a, b, x, y, actual)

    src = Path("Examples/Retry/Retry.yuta")
    for first, second in [("broken", "reverse"), ("forward", "broken")]:
        # Refuse even a proposal whose sampled execution never reaches refusal.
        for args in [("check", src, first, second), ("run", src, first, second, "ok", "ok")]:
            assert "refused write changes existing records" in command("k103", *args, ok=False)


if __name__ == "__main__":
    test_cli()
    print("72 storage scenarios and 4 admission failures passed")
