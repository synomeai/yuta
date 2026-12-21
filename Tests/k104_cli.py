"""Run after lake build k103 k104. Compare the entire report with K10.3."""
from itertools import product
from pathlib import Path
from subprocess import run


def command(tool, *args, error=None):
    p = run([Path(".lake/build/bin") / tool, *args], text=True, capture_output=True)
    assert p.returncode == (1 if error else 0), (args, p)
    if error:
        assert error in p.stderr and not p.stdout, (args, p)
    return p.stdout.strip()


def test_cli():
    root = Path("Examples/Retry")
    retry = root / "Retry.yuta"
    stores = ["forward", "reverse"]
    replies = ["ok", "reject", "lost"]
    cases = comparisons = 0
    for name, a, b in product(["Once", "Retry"], stores, stores):
        src = root / (name + ".yuta")
        moving = name == "Retry" and a != b
        modes = [["auto", "copy"]]
        if moving:
            modes.append(["manual", "copy", f"{a}:{b}:copy", "copy"])
            if a == "forward":
                modes += [["manual", "direct", "forward:reverse:direct", "copy", "direct"],
                          ["auto", "direct"]]
        expected = f"transfer={a}:{b}:copy candidates=1" if moving else "stay candidates=0"
        assert command("k104", "check", src, a, b, *modes[0]) == expected + " pending=grant"
        assert command("k104", "acquire", src, a, b, *modes[0]) == "pending=reply"
        for x, y in product(replies, repeat=2):
            args = ["run", src, a, b, x, y]
            before = command("k103", *args)
            for mode in modes:
                assert command("k104", *args, *mode) == before, (args, mode)
                comparisons += 1
            cases += 1

    def check(*opts):
        return command("k104", "check", retry, *stores, *opts)

    assert check() == check("auto", "copy", "copy") == check("auto", "copy")
    assert check("auto", "unsigned", "copy").startswith("transfer=forward:reverse:copy candidates=2")
    failures = [
        ("auto", "no applicable rule"),
        ("auto raw", "invalid transfer"),
        ("auto unsigned", "missing preservation proof"),
        ("auto copy direct", "ambiguous transfers"),
        ("auto direct copy", "ambiguous transfers"),
        ("manual copy reverse:forward:copy copy", "evidence target mismatch"),
        ("manual direct forward:reverse:copy direct", "evidence target mismatch"),
        ("manual raw forward:reverse:raw raw", "invalid transfer"),
        ("manual copy forward:reverse:copy direct", "rule not enabled"),
        ("auto unknown", "unknown rule"),
    ]
    for args, error in failures:
        # Even a successful first write must not hide a bad fallback.
        command("k104", "run", retry, *stores, "ok", "ok", *args.split(), error=error)
    for a, b in [("broken", "reverse"), ("forward", "broken")]:
        command("k104", "check", retry, a, b, "auto", "copy", error="refused write")
    command("k104", "check", retry, *reversed(stores), "auto", "direct", error="no applicable")
    command("k104", "check", root / "Once.yuta", *stores, "manual", "copy",
            "forward:reverse:copy", "copy", error="unused transfer")
    print(f"{cases} baseline scenarios, {comparisons} comparisons, {len(failures)+4} rejections passed")


if __name__ == "__main__":
    test_cli()
