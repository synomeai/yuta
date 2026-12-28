"""Run from the repository root. One bounded yuta process at a time."""
import ctypes
import os
from pathlib import Path
import subprocess
import sys
import time

examples = Path("Examples/Notes")
wrong = Path("research/scripts/world-requests/wrong")
protocol = examples / "Protocol.yuta"
spec = examples / "Spec.yuta"
counterexamples = wrong / "Counterexamples.yuta"
all_files = sorted(examples.glob("*.yuta"))
work = Path(".work").resolve()
work.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS="2", TMPDIR=str(work))

if sys.platform == "darwin":
    proc = ctypes.CDLL("/usr/lib/libproc.dylib")
    info = (ctypes.c_uint64 * 12)()

    def rss(pid):
        # PROC_PIDTASKINFO, second field is pti_resident_size.
        n = proc.proc_pidinfo(pid, 4, 0, info, ctypes.sizeof(info))
        return info[1] if n == ctypes.sizeof(info) else 0
else:
    def rss(pid):
        try:
            return int(Path(f"/proc/{pid}/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
        except FileNotFoundError:
            return 0


def check(args, expected, exit_code=0):
    start = time.monotonic()
    with subprocess.Popen([".lake/build/bin/yuta", *args], env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
        while True:
            try:
                output, _ = p.communicate(timeout=0.04)
                break
            except subprocess.TimeoutExpired:
                if time.monotonic() - start > 60 or rss(p.pid) > 2**30:
                    p.kill()
                    raise SystemExit("Exceeded 60 s or 1 GiB RSS")
    if p.returncode != exit_code or any(s not in output for s in expected):
        raise SystemExit(f"Unexpected result ({p.returncode}) for {args}\n{output}")
    print(output.strip())


check([f for f in all_files if f.stem not in ("Proof", "Impl")],
      ["checked, open: Notes.serve, Notes.conversation"])
check(all_files, ["checked"])
check([protocol, counterexamples], ["checked"])


def turn(expected, *events):
    h = "Start"
    for event in events:
        h = f"More({h}, {event})"
    check(["run", *all_files, "--", "serve", h], [expected])


login = ("Login(Ann, A(End))",)
retry = (*login, "Login(Ann, B(End))")
signed = (*login, "Hear(1, OK(Ann))")
request = (*signed, "Read(Ann)")
again = (*request, "Login(Ann, B(End))", "Hear(3, OK(Ann))", "Read(Ann)")
turn("Say(Denied)", *login, "Hear(1, Failed)", "Read(Ann)")
turn("Say(Denied)", *signed, "Read(Bob)")
turn("Say(Denied)", *request, "Hear(2, Note(Bob, B(End)))")
turn("Say(Page(Ann, B(End)))", *request, "Hear(2, Note(Ann, B(End)))")
turn("Quiet(Checking(Ann))", *retry, "Hear(1, OK(Ann))")
turn("Quiet(Loading(Ann))", *again, "Hear(2, Note(Ann, A(End)))")
turn("Say(Welcome(Ann))", *retry, "Hear(1, Failed)", "Hear(2, OK(Ann))")
turn("Say(Page(Ann, B(End)))", *again, "Hear(2, Failed)", "Hear(1, OK(Ann))",
     "Hear(2, Note(Ann, A(End)))", "Hear(4, Note(Ann, B(End)))")
turn("Ask(3, Load(Ann))", *request, "Hear(2, Note(Ann, End))", "Read(Ann)")
turn("Say(Denied)", *login, "Hear(1, OK(Bob))")
turn("Say(Denied)", *request, "Hear(2, OK(Ann))")
turn("Say(Denied)", "Hear(0, OK(Ann))", "Read(Ann)")

for name, actual, required in [
    ("Early", "Ask(2, Load(Ann))", "Say(Denied)"),
    ("Cross", "Ask(2, Load(Bob))", "Say(Denied)"),
    ("Leak", "Say(Page(Ann, B(End)))", "Say(Denied)"),
    ("Silent", "Say(Denied)", "Say(Page(Ann, B(End)))"),
    ("LateOK", "Say(Welcome(Ann))", "Quiet(Checking(Ann))"),
    ("LateNote", "Say(Page(Ann, A(End)))", "Quiet(Loading(Ann))"),
]:
    check([protocol, spec, counterexamples, wrong / f"{name}.yuta"],
          [f"⊢ {actual} == {required}", "the law necessary is false", "1 wrong, 0 waiting"], 1)
# The old predictions are negative examples with numbered replies. The
# implementation that takes extra time still satisfies the whole contract.
review = wrong.parent / "review"
slow = [protocol, spec, examples / "Safety.yuta", examples / "Consequences.yuta",
        examples / "Run.yuta", review / "Slow.yuta"]
check(slow, ["checked"])
check([*slow, review / "Review.yuta"], [
    "the law indistinguishable is false", "the law samePageInput is false",
    "⊢ Say(Denied) == Ask(3, Load(Ann))", "⊢ Quiet(Loading(Ann)) == Say(Page(Ann, w))",
    "⊢ allow(v, u, Ask(S(count(h)), Load(u))) == Say(Denied)",
    "⊢ Quiet(Guest) == Say(Denied)", "⊢ Say(Welcome(Ann)) == Say(Denied)",
    "7 wrong, 0 waiting"], 1)
print("Notes checks passed")
