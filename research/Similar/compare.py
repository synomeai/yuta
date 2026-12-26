"""Run the same sources through local yuta binaries, sequentially on macOS."""
import ctypes
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
usage = ctypes.CDLL(None, use_errno=True).proc_pid_rusage


def run(binary, files, output=None):
    start = time.monotonic()
    peak = 0
    reason = ""
    # rusage_info_v0 on Darwin, including resident size and physical footprint.
    buf = (ctypes.c_uint64 * 32)()
    with tempfile.TemporaryFile() as log:
        with subprocess.Popen([binary, *files], stdout=log, stderr=log) as child:
            while child.poll() is None:
                if usage(child.pid, 0, buf):
                    if child.poll() is not None:
                        break
                    child.kill()
                    raise OSError(ctypes.get_errno(), "proc_pid_rusage")
                peak = max(peak, buf[7], buf[8])
                if peak >= 512 * 1024**2 or time.monotonic() - start > (180 if output else 10):
                    reason = "memory" if peak >= 512 * 1024**2 else "timeout"
                    child.kill()
                    break
                time.sleep(.002)
        log.seek(0)
        if output:
            Path(output).write_bytes(log.read())
            return reason or child.returncode, peak
        msg = log.read(300).decode(errors="replace").strip()
        return reason or ("ok" if child.returncode == 0 and msg == "checked" else f"error {child.returncode} {msg}"), peak


def alias_chain(length, n, power=24):
    src = """Library Main {
    data T { Leaf; Node(T, T); }
    fn dup(x: T): T { Node(x, x) }
    fn a0(k: T -> T): T -> T { k }
"""
    for i in range(1, length):
        src += f"    fn a{i}(k: T -> T): T -> T {{ a{i-1}(k) }}\n"
    left = "dup(" * power + "x" + ")" * power
    right = "h(" * n + "x" + ")" * n
    return src + f"""    fn test(k: T -> T, x: T): T {{
        let (h, b) = (a{length-1}(k), Leaf);
        Node({left}, {right})
    }}
}}
"""


def sources():
    for i, line in enumerate((HERE / "cases").read_text().splitlines(), 1):
        yield f"word{i}", [HERE / "Word.yuta"], "Library Main { use Word; " + line + " }"

    for length, n in [(1, 198), (1, 199), (10, 36), (10, 37)]:
        yield f"alias{length}-{n}", [], alias_chain(length, n)
    yield "nested", [], """Library Main {
      data B { T; F; }
      fn f(x: B): (B, B) { (x, x) }
      fn g(x: B): (B, B) { (x, x) }
      fn test(x: B): B { let (a, b) = f(x); match a {
        T => match g(b) { (T, _) => F; (F, _) => T; };
        F => match f(b) { (_, T) => T; (_, F) => F; };
      } }
    }"""


def main(*binaries):
    if not binaries:
        sys.exit("usage: compare.py YUTA [YUTA ...]")
    failed = False
    with tempfile.TemporaryDirectory() as d:
        main = Path(d) / "Main.yuta"
        for name, libs, text in sources():
            main.write_text(text)
            results = [run(binary, [*libs, main]) for binary in binaries]
            print(name, *results, flush=True)
            failed |= results[-1][0] != "ok"
    if failed:
        sys.exit("the last binary did not check every program")


if __name__ == "__main__":
    main(*sys.argv[1:])
