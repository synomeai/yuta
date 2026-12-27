"""The loop outside (Tests/Host). A tool that copies files, on real files and with
something going wrong at every step, against the model; histories that break a
changed tool; and tools that do not fit the loop. `Tests/tools.py` runs the others."""
import itertools, os, pathlib, random, shutil, subprocess, sys, tempfile, time
root = pathlib.Path(__file__).resolve().parent.parent
bins = root / ".lake/build/bin"
E = root / "Examples"
own = [E / f for f in ("Word/Word.yuta", "Word/Bytes.yuta", "Outside/System.yuta", "Outside/Tool.yuta", "Outside/World.yuta")]
copy = [E / f for f in ("Copy/Wanted.yuta", "Outside/Careful.yuta", "Copy/Copy.yuta", "Copy/Safe.yuta")]

def host(*args, **more):
    p = subprocess.run([bins / "host", *map(str, args)], capture_output=True, **more)
    return p.returncode, p.stdout, p.stderr.decode().strip()

def text():
    want = "".join(f"== {p.relative_to(root)}\n{p.read_text()}" for p in own)
    assert host("--text")[1].decode() == want, "the loop has an old text: build it again"

def real():
    rnd, n = random.Random(1), 0
    with tempfile.TemporaryDirectory() as d:
        src, dst = pathlib.Path(d) / "src", pathlib.Path(d) / "dst"
        for size, chunk in [(0, 16), (1, 16), (16, 16), (40, 16), (300, 64)]:
            data = rnd.randbytes(size)
            steps = 2 * -(-size // chunk) + 2      # the reads and writes, the end, the commit
            cases = [()] + [("--fault", k, i) for k in ("fail", "half", "lost-done", "lost-not", "stuck") for i in range(steps)]
            for case in cases:
                machine = ["--proved"] if n % 2 else []
                src.write_bytes(data); dst.write_bytes(b"old")
                code, out, err = host(*machine, "--model", *case, "--chunk", chunk, "--from", src, "--to", dst, *copy)
                got = dst.read_bytes()
                if "stuck" in case:
                    # `World` has no answer for this, so there is no number of the tool.
                    n += 1
                    if (code, got) != (3, b"old") or "cannot be removed" not in err: sys.exit(f"WRONG {size} {case}: {code} {err}")
                    continue
                ok = "agrees" in err and len(os.listdir(d)) == 2
                ok &= code in (0, 1, 2) and [got == data, got == b"old", got in (data, b"old")][code]
                ok &= bool(case) or code == 0
                n += 1
                if not ok: sys.exit(f"WRONG {size} {chunk} {machine} {case}: {code} {err}")
        # onto itself, a missing directory, and a part left by somebody else
        src.write_bytes(b"same")
        assert host("--from", src, "--to", src, *copy)[0] == 0 and src.read_bytes() == b"same"
        assert host("--from", src, "--to", f"{d}/no/dst", *copy)[0] == 3
        part = pathlib.Path(f"{dst}.yuta-part"); part.write_bytes(b"theirs"); before = dst.read_bytes()
        assert host("--from", src, "--to", dst, *copy)[0] == 3 and dst.read_bytes() == before
        assert part.read_bytes() == b"theirs"
        locked(d)
        # The same tool on a stream.
        assert host(*copy, input=b"a\nb") == (0, b"a\nb", "")
    print(f"real files: {n} runs, model and files agree")

def locked(d):
    """The directory is closed while the tool runs: nothing can be put in place there, or removed."""
    place = pathlib.Path(d) / "locked"; place.mkdir(mode=0o777); place.chmod(0o777)
    dst = place / "dst"; dst.write_bytes(b"old")
    # Nobody stops the superuser, so the tool is somebody else then.
    other = {"user": 65534, "group": 65534, "extra_groups": []} if os.geteuid() == 0 else {}
    run, files = bins / "host", copy
    if other:
        # What they run has to be where they may read.
        pathlib.Path(d).chmod(0o755)
        run, *files = [pathlib.Path(shutil.copy(f, d)) for f in (run, *copy)]
        run.chmod(0o755)
        for f in files: f.chmod(0o644)
    p = subprocess.Popen([run, "--to", dst, *files], stdin=subprocess.PIPE, stderr=subprocess.PIPE, **other)
    p.stdin.write(b"new"); p.stdin.flush()
    part = place / "dst.yuta-part"
    for _ in range(600):
        if part.exists() and part.read_bytes() == b"new" or p.poll() is not None: break
        time.sleep(0.05)
    place.chmod(0o555)
    err = p.communicate()[1].decode()
    place.chmod(0o777)
    assert p.returncode == 3 and "cannot be removed" in err and dst.read_bytes() == b"old" and part.read_bytes() == b"new", (p.returncode, err)

def fits():
    """What a tool brings does not change what the loop passes."""
    tool = "Impl T : Tool { data State { S; } fn start(arg) { S } fn turn(s) { Stop(%s) } fn next(s, a) { S } }\n"
    twisted = "data Bit { 1; 0; } data Byte { B(Bit, Bit, Bit, Bit, Bit, Bit, Bit, Bit) = 0; } "
    cases = {
        "a number": (tool % "5", 5, ""),
        "its own Bit": ("Library Other { " + twisted + "}\n" + tool % "5", 5, ""),
        "its own Bit in the tool": (tool.replace("{ data", "{ " + twisted + "data", 1) % "5", 5, ""),
        "another System": ("Library System { data Turn { Stop; } }\n" + tool % "5", 3, "System appears twice"),
        "no tool": ("Library Main { }\n", 3, "nothing fills Tool.State"),
        "unfinished": (tool % "?n", 3, "unfinished"),
    }
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d) / "T.yuta"
        for name, (source, code, why) in cases.items():
            p.write_text(source)
            for machine in ([], ["--proved"]):
                got = host(*machine, p, input=b"")
                assert got[0] == code and why in got[2], (name, got)
    print(f"tools that fit or not: {len(cases)}, as expected")

def histories(changes, depth=4):
    """The first history after which the changed tool breaks its promise."""
    old = "More(0, End)"
    text = copy[2].read_text().split("  // `g` is how")[0] + "}\n"
    for a, b in changes:
        assert a in text; text = text.replace(a, b)
    # `Careful` without what is to be proved
    spec = copy[1].read_text().split("  // The target is as before")[0] + """
  data Now { Now(Turn, Files); }
  fn now(cs: Choices): Now { match run(begin(End, %s), cs) { At(s, f) => Now(turn(s), f); } }
}
""" % old
    choices = ["Works", "Hands(More(255, End))", "Breaks(End)", "Quiet(1)", "Quiet(0)"]
    with tempfile.TemporaryDirectory() as d:
        c, s = pathlib.Path(d) / "C.yuta", pathlib.Path(d) / "S.yuta"
        c.write_text(text); s.write_text(spec)
        for n in range(depth + 1):
            hs = list(itertools.product(choices, repeat=n))
            def nest(h):
                r = "Now"
                for x in h: r = f"Then({r}, {x})"
                return r
            p = subprocess.run([bins / "yuta", "run", *(p for p in own if p.name != "Tool.yuta"), copy[0], s, c, "--", "Careful.now", "-"], input="\n".join(map(nest, hs)), capture_output=True, text=True)
            assert p.returncode == 0, p.stderr
            for h, out in zip(hs, p.stdout.strip().split("\n")):
                state, rest = out.removeprefix("Now(").split(", Files(", 1)
                parts, level, cur = [], 0, ""
                for ch in rest.removesuffix("))"):
                    if ch == "," and level == 0: parts.append(cur.strip()); cur = ""; continue
                    level += (ch == "(") - (ch == ")"); cur += ch
                read, whole, temp, target, went = parts + [cur.strip()]
                new = target == read and whole == "1"
                ok = target == old or new
                if state == "Stop(0)": ok &= new and temp == "End"
                if state == "Stop(1)": ok &= target == old and temp == "End" and went != "Well"
                if state == "Stop(2)": ok &= went == "Unheard"
                if not ok: return h, out
    return None

changed = {
    "as written": [],
    "commit after a failed write": [("Done => Reading; _ => Dropping", "Done => Reading; _ => Closing")],
    "commit after a failed read": [("Eof => Closing; _ => Dropping", "_ => Closing")],
    "no answer means it failed": [("_ => Ended(2)", "_ => Ended(1)")],
    "no answer means it was done": [("_ => Ended(2)", "_ => Ended(0)")],
    "ask again after no answer": [("_ => Ended(2)", "_ => Closing")],
    "no output although nothing failed": [("Eof => Closing", "Eof => Dropping")],
    "leave our own file": [("Dropping => Ask(Discard)", "Dropping => Stop(1)")],
    "forget what was read": [("Got(b) => Writing(b)", "Got(b) => Reading")],
}
if __name__ == "__main__":
    text()
    fits()
    real()
    for name, c in changed.items():
        r = histories(c)
        print(f"{name}: " + ("nothing found" if r is None else f"broken by {' '.join(x.split('(More')[0] for x in r[0])}  ->  {r[1]}"))
        assert (r is None) == (name == "as written")
