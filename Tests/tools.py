"""The tools of Examples/Tool against the tools of the system, on real files.

With `wasm`, the compiled tools (needs `lake build yuta yuta-wasm` and node), also on
larger inputs. They move what is left after every round."""
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
HOST = ROOT / ".lake/build/bin/host"
FIRST = ["Tool/Talk", "Tool/Steps"]
WC = FIRST + ["Count/Count", "Tool/Decimal", "Tool/Wc"]
GREP = FIRST + ["Tool/Grep"]
COPY = ["Copy/Wanted", "Outside/Careful", "Copy/Copy", "Copy/Safe"]


WASM = "wasm" in sys.argv[1:]
TMP = tempfile.TemporaryDirectory()
OUT = pathlib.Path(TMP.name)


def compiled(files):
    out = OUT / files[-1].replace("/", "-")
    if not out.with_suffix(".wasm").exists():
        subprocess.run([ROOT / ".lake/build/bin/yuta-wasm", out, *(ROOT / f"Examples/{f}.yuta" for f in files)], check=True)
    return out


def ours(files, arg, data, chunk=65536, room=0):
    if WASM:
        cmd = [ROOT / "Tests/Host/tool.sh", compiled(files), "--chunk", str(chunk), arg]
    else:
        cmd = [HOST, *(ROOT / f"Examples/{f}.yuta" for f in files), "--", arg]
    # By default, move on every round.
    p = subprocess.run(cmd, input=data, capture_output=True, env={**os.environ, "YUTA_ROOM": str(room)})
    assert not p.stderr, p.stderr.decode()
    return p.returncode, p.stdout


# GNU wc skips a word without a printable character, BSD wc counts it.
PLAIN = bytes(b if b in b" \t\n\v\f\r" else ord("x") for b in range(256))


def wc(data):
    p = subprocess.run(["wc", "-lwc"], input=data.translate(PLAIN), capture_output=True, check=True,
                       env={"LC_ALL": "C", "PATH": "/usr/bin:/bin"})
    return b" ".join(p.stdout.split()) + b"\n"


def grep(arg, data):
    p = subprocess.run(["grep", "-aF", "-e", arg], input=data, capture_output=True, env={"LC_ALL": "C", "PATH": "/usr/bin:/bin"})
    return p.returncode, p.stdout


def check_copy():
    # The new Careful and its proof, with Tool supplied by the outside.
    source, target = OUT / "input", OUT / "output"
    part = OUT / "output.yuta-part"
    data = bytes(range(256))
    source.write_bytes(data)
    target.write_bytes(b"old")
    cmd = [ROOT / "Tests/Host/tool.sh", compiled(COPY), "--chunk", "7", "--from", source, "--to", target]
    env = {**os.environ, "YUTA_ROOM": "0"}
    subprocess.run(cmd, env=env, check=True)
    assert target.read_bytes() == data and not part.exists()
    # Do not remove someone else's file. A failed Commit must discard our own.
    part.write_bytes(b"theirs")
    p = subprocess.run(cmd, env=env, capture_output=True)
    assert p.returncode == 3 and part.read_bytes() == b"theirs" and target.read_bytes() == data
    part.unlink()
    target.unlink()
    target.mkdir()
    p = subprocess.run(cmd, env=env, capture_output=True)
    assert p.returncode == 1 and target.is_dir() and not part.exists(), p


def check_build():
    yuta = ROOT / ".lake/build/bin/yuta"

    def invoke(*args, data=b"", **env):
        return subprocess.run(args, cwd=OUT, input=data, capture_output=True,
                              env={**os.environ, **env}, timeout=90)

    def build(name, files, *function):
        out = OUT / name
        cmd = [yuta, "build", *(ROOT / f"Examples/{f}.yuta" for f in files), "--", out]
        p = invoke(*cmd, *(["--", *function] if function else []))
        assert p.returncode == 0 and not p.stdout, p
        assert len(p.stderr.splitlines()) == 1 and b"experimental" in p.stderr, p
        assert os.access(out, os.X_OK) and not any(OUT.glob(name + ".*"))
        return out

    def answer(cmd, data, code, text, **env):
        p = invoke(*cmd, data=data, **env)
        assert (p.returncode, p.stdout, p.stderr) == (code, text, b""), p

    wc_exe = build("wc", WC)
    answer([wc_exe], b"one two\n", 0, b"1 2 8\n")
    grep_exe = build("grep", GREP)
    answer([grep_exe, "--chunk", "2", "b"], b"ab\nxab", 0, b"ab\nxab\n", YUTA_ROOM="0")
    answer([grep_exe, "c"], b"ab\nxab", 1, b"")
    # Move only the executable. The original compiler and source tree need not be on PATH.
    flip = build("flip", ["Word/Word"], "Word.flipByte").rename(OUT / "new name")
    answer([flip, "5"], b"", 0, b"250\n")
    answer([flip, "-"], b"0\n\n255\n", 0, b"255\n0\n")
    p = invoke(flip, "256")
    assert p.returncode == 3 and not p.stdout and b"0 to 255" in p.stderr, p
    upgrade = build("upgrade", ["Format/Spec", "Format/Direct"], "upgrade")
    xs = "Cons(V1, Cons(Data, Nil))"
    p = invoke(yuta, "run", ROOT / "Examples/Format/Spec.yuta", ROOT / "Examples/Format/Direct.yuta",
               "--", "upgrade", xs)
    assert p.returncode == 0 and p.stdout == b"Ok(Cons(V2, Cons(Data, Nil)))\n", p
    answer([upgrade, xs], b"", 0, p.stdout)
    p = invoke(wc_exe, PATH=str(OUT))
    assert p.returncode == 3 and not p.stdout and len(p.stderr.splitlines()) == 1 and b"node" in p.stderr, p

    # Limit V8 to two pages. A large read needs more space in the host,
    # and storing the unfinished line in grep needs more space inside Wasm.
    node = OUT / "node"
    node.write_text('#!/bin/sh\nexec "$REAL_NODE" --wasm-max-mem-pages=2 "$@"\n')
    node.chmod(0o700)
    for cmd, size in [([wc_exe], 200000), ([grep_exe, "b"], 40000)]:
        p = invoke(*cmd, data=b"a" * size, PATH=str(OUT), REAL_NODE=shutil.which("node"))
        assert p.returncode == 3 and not p.stdout and p.stderr.endswith(b": linear memory exhausted\n"), p

    source = OUT / "source.yuta"
    bad = OUT / "refused"

    def refuses(file, name, why):
        p = invoke(yuta, "build", file, "--", bad, "--", name)
        assert p.returncode == 1 and why in p.stdout + p.stderr and not bad.exists(), p

    refuses(ROOT / "Tests/Host/Unfinished.yuta", "g", b"?rest")
    source.write_text("""Library L {
      data B { A; B; }
      fn id(x: B): B { x }
      law same(x: B): id(x) == x { ?why }
    }""")
    refuses(source, "id", b"?why")
    source.write_text(source.read_text().replace("Library", "Spec").replace(" { ?why }", ";"))
    p = invoke(yuta, source)
    assert p.returncode == 0 and p.stdout == b"checked, open: L.same\n", p
    refuses(source, "id", b"nothing fills L.same")
    source.write_text("""Library L {
      data B { A; B; }
      fn give: B -> B { fn(x) { x } }
      fn apply(f: B -> B, x: B): B { f(x) }
    }""")
    for f in ["give", "apply"]:
        refuses(source, f, f"L.{f}: cannot compile to WebAssembly".encode())
    refuses(source, "absent", b"unknown function absent")
    p = invoke(yuta, "build", source, "--", bad, "--", "apply", "A")
    assert p.returncode == 2 and not bad.exists(), p
    print("yuta build: tools, functions, refusals and runtime errors passed")


inputs = [b"", b"ab\nxab", b"\n\n", b" \t a\x0bb\x0c\r\n", bytes(range(256)) * 3,
          (ROOT / "README.md").read_bytes(), (ROOT / "docs/hypotheses.md").read_bytes()[:140000]]
if WASM:
    check_build()
    check_copy()
    # Don't rely on wc or grep having non-tail recursion. Exercise the
    # same Tool loop with a non-tail call on every byte of a read.
    deep = ["../Tests/Host/Rows", "../Tests/Host/DeepTool"]
    line = b"x" * 9_999_994 + b"needle"
    assert ours(WC, "", line) == (0, wc(line))
    assert ours(GREP, "needle", line, room=1 << 26) == grep("needle", line)
    assert ours(deep, "", line) == (0, line.translate(bytes(reversed(range(256)))))
    print("wc, grep and non-tail flips: 10000000 bytes in one line passed")
    rng = random.Random(7)
    for i in range(40):
        data = bytes(rng.choices(b"abc \n", k=rng.randrange(200)))
        assert ours(GREP, "ab", data, chunk=1+i%7) == grep("ab", data)
    # Many reads, so that lines go over the end of one.
    text = b"".join(p.read_bytes() for p in sorted((ROOT / "docs").rglob("*.md")))
    rng = random.Random(1)
    inputs += [text, text[:65536], text[:65537], b"x" * 200000 + b"\nb"]
    inputs += [bytes(rng.choices(b"ab \n\t\xe8\xa8\xbc", k=rng.randrange(200))) for _ in range(40)]
bad = 0
for data in inputs:
    want = f"{data.count(10)} {len(data.split())} {len(data)}\n".encode()
    assert wc(data) == want, (len(data), wc(data), want)
    got = ours(WC, "", data)
    if got != (0, want):
        bad += 1
        print("wc", len(data), got, want)
    for arg in ["", "b", "証明", "UK-H4", "zzzz"]:
        if ours(GREP, arg, data) != grep(arg, data):
            bad += 1
            print("grep", arg, len(data))
print(f"tools: {len(inputs)} inputs, {bad} differ")
sys.exit(bad > 0)
