"""Run from the repository root after lake build k102."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def invoke(src, mode, first, second, ok=True):
    result = run([".lake/build/bin/k102", "run", src, mode, first, second],
                 capture_output=True, text=True)
    assert result.returncode == (0 if ok else 1), (src, mode, result)
    return result.stdout.splitlines()


def test_cli():
    cases = {"reject": "refused", "ok": "accepted", "lost": "unknown (ack lost)"}
    for name, mode, first, second in product(["Once", "Retry"], ["same", "move"], cases, cases):
        src = Path("Examples/Retry") / (name + ".yuta")
        replies = [first]
        if first == "reject" and name == "Retry":
            replies.append(second)
        epoch = 7 + len(replies)
        refused = replies[-1] == "reject"
        expected = []
        for i, reply in enumerate(replies):
            dest = "green" if mode == "move" and i == 1 else "blue"
            expected.append(f"{dest} request=17 content=600 {cases[reply]}")
        ticket = f"returned(address=42, epoch={epoch})" if refused else "none"
        expected.extend([f"ticket={ticket}", f"host audit: epoch={epoch} writes={int(not refused)}"])
        assert invoke(src, mode, first, second) == expected
    retry = Path("Examples/Retry/Retry.yuta")
    assert not invoke(retry, "drop", "reject", "ok", ok=False)
    with TemporaryDirectory() as directory:
        stale = Path(directory) / "Stale.yuta"
        stale.write_text(retry.read_text().replace("submit(next)", "submit(ticket)"))
        assert not invoke(stale, "same", "ok", "ok", ok=False)


if __name__ == "__main__":
    test_cli()
    print("36 retry scenarios and 2 rejections passed")
