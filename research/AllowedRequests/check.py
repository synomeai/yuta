"""Run from the repository root. One bounded yuta process at a time."""
import ctypes
import os
from pathlib import Path
import subprocess
import sys
import time

examples = Path("Examples/Notes")
wrong = Path("research/AllowedRequests/wrong")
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


check([protocol, spec, examples / "Safety.yuta", examples / "Consequences.yuta"],
      ["checked, open: Notes.serve, Notes.conversation"])
check(all_files, ["checked"])
check([protocol, counterexamples], ["checked"])
for answer, target, owner, result in [
    ("OK(Ann)", "Ann", "Ann", "Say(Page(Ann, B(End)))"),
    ("OK(Ann)", "Ann", "Bob", "Say(Denied)"),
    ("OK(Ann)", "Bob", "Bob", "Say(Denied)"),
    ("OK(Bob)", "Bob", "Bob", "Say(Denied)"),
    ("Failed", "Ann", "Ann", "Say(Denied)"),
]:
    welcome = "Say(Welcome(Ann))" if answer == "OK(Ann)" else "Say(Denied)"
    load = "Ask(Load(Ann))" if answer == "OK(Ann)" and target == "Ann" else "Say(Denied)"
    check(["run", *all_files, "--", "demo", "Ann", "A(End)", answer, target, f"Note({owner}, B(End))"],
          [f"(Ask(Check(Ann, A(End))), ({welcome}, ({load}, {result})))"])

# A second read is allowed. A pending read cannot survive a fresh login.
def serve(*events):
    history = "Start"
    for event in events:
        history = f"More({history}, {event})"
    return ["run", *all_files, "--", "serve", history]


prefix = ("Login(Bob, End)", "Hear(OK(Bob))", "Read(Bob)")
check(serve(*prefix, "Hear(Note(Bob, End))", "Read(Bob)"), ["Ask(Load(Bob))"])
check(serve(*prefix, "Login(Ann, End)", "Hear(Note(Bob, A(End)))"), ["Say(Denied)"])
check(serve("Hear(OK(Bob))", "Read(Bob)"), ["Say(Denied)"])

for name, actual, required in [
    ("Early", "Ask(Load(Ann))", "Say(Denied)"),
    ("Cross", "Ask(Load(Bob))", "Say(Denied)"),
    ("Leak", "Say(Page(Ann, B(End)))", "Say(Denied)"),
    ("Silent", "Say(Denied)", "Say(Page(Ann, B(End)))"),
]:
    check([protocol, spec, counterexamples, wrong / f"{name}.yuta"],
          [f"⊢ {actual} == {required}", "the law necessary is false", "1 wrong, 0 waiting"], 1)
print("Notes checks passed")
