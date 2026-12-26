"""UK-H41. Runs the checked copying tool on real files, breaks it on purpose at
every step, and looks for a history that breaks a changed tool."""
import itertools, os, pathlib, random, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parent.parent
bins = root / ".lake/build/bin"
D = root / "Examples/One/Copy"
files = [str(D / f) for f in ("World.yuta", "Copy.yuta", "Safe.yuta", "Make.yuta")]

def host(src, dst, chunk, *fault):
    p = subprocess.run([bins / "copy-host", *files, "--", src, dst, str(chunk), *map(str, fault)], capture_output=True, text=True)
    return p.returncode, (p.stdout + p.stderr).strip()

def real():
    rnd, n = random.Random(1), 0
    with tempfile.TemporaryDirectory() as d:
        src, dst = f"{d}/src", f"{d}/dst"
        for size, chunk in [(0, 16), (1, 16), (16, 16), (40, 16), (300, 64)]:
            data = rnd.randbytes(size)
            steps = 2 * -(-size // chunk) + 2      # the reads and writes, the end, the commit
            cases = [()] + [(k, i) for k in ("fail", "half", "lost-done", "lost-not") for i in range(steps)]
            for case in cases:
                pathlib.Path(src).write_bytes(data)
                pathlib.Path(dst).write_bytes(b"old")
                code, out = host(src, dst, chunk, *case)
                got, word = pathlib.Path(dst).read_bytes(), out.split(",")[0]
                ok = code == 0 and "agrees" in out and os.listdir(d).__len__() == 2
                ok &= {"Copied": got == data, "Kept": got == b"old", "Unsure": got in (data, b"old")}[word]
                ok &= bool(case) or word == "Copied"
                n += 1
                if not ok: sys.exit(f"WRONG {size} {chunk} {case}: {out}")
        # onto itself, a missing directory, and a part left by somebody else
        pathlib.Path(src).write_bytes(b"same")
        assert host(src, src, 2)[0] == 0 and pathlib.Path(src).read_bytes() == b"same"
        pathlib.Path(dst + ".yuta-part").write_bytes(b"theirs"); before = pathlib.Path(dst).read_bytes()
        assert host(src, dst, 2)[0] == 1 and pathlib.Path(dst).read_bytes() == before
        assert pathlib.Path(dst + ".yuta-part").read_bytes() == b"theirs"
    print(f"real files: {n} runs, model and files agree")

def histories(changes, depth=4):
    """The first history after which the changed tool breaks its promise."""
    O, I = "B(O, O, O, O, O, O, O, O)", "B(I, I, I, I, I, I, I, I)"
    old = f"More({O}, End)"
    text = (D / "Copy.yuta").read_text()
    for a, b in changes:
        assert a in text; text = text.replace(a, b)
    # `Safe` minus its proofs
    safe = (D / "Safe.yuta").read_text().split("  law assoc")[0] + "}\n"
    choices = ["Works", f"Hands(More({I}, End))", "Breaks(End)", "Quiet(I)", "Quiet(O)"]
    with tempfile.TemporaryDirectory() as d:
        c, s = pathlib.Path(d) / "C.yuta", pathlib.Path(d) / "S.yuta"
        c.write_text(text); s.write_text(safe)
        for n in range(depth + 1):
            hs = list(itertools.product(choices, repeat=n))
            def nest(h):
                r = "Now"
                for x in h: r = f"Then({r}, {x})"
                return r
            first = subprocess.run([bins / "yuta", files[0], c, s, "--run", "Copy.start"], capture_output=True, text=True).stdout.strip()
            lines = "\n".join(f"At({first}, Files(End, O, End, {old}))\t{nest(h)}" for h in hs)
            p = subprocess.run([bins / "yuta", files[0], c, s, "--run", "Safe.run", "-"], input=lines, capture_output=True, text=True)
            assert p.returncode == 0, p.stderr
            for h, out in zip(hs, p.stdout.strip().split("\n")):
                state, rest = out.removeprefix("At(").split(", Files(", 1)
                parts, level, cur = [], 0, ""
                for ch in rest.removesuffix("))"):
                    if ch == "," and level == 0: parts.append(cur.strip()); cur = ""; continue
                    level += (ch == "(") - (ch == ")"); cur += ch
                read, whole, temp, target = parts + [cur.strip()]
                new = target == read and whole == "I"
                ok = target == old or new
                if state == "Ended(Copied)": ok &= new
                if state == "Ended(Kept)": ok &= target == old
                if not ok: return h, out
    return None

changed = {
    "as written": [],
    "commit after a failed write": [("Done => Reading; _ => Dropping", "Done => Reading; _ => Closing")],
    "commit after a failed read": [("Eof => Closing; _ => Dropping", "_ => Closing")],
    "no answer means it failed": [("_ => Ended(Unsure)", "_ => Ended(Kept)")],
    "no answer means it was done": [("_ => Ended(Unsure)", "_ => Ended(Copied)")],
    "ask again after no answer": [("_ => Ended(Unsure)", "_ => Closing")],
    "forget what was read": [("Got(b) => Writing(b)", "Got(b) => Reading")],
}
if __name__ == "__main__":
    real()
    for name, c in changed.items():
        r = histories(c)
        print(f"{name}: " + ("nothing found" if r is None else f"broken by {' '.join(x.split('(More')[0] for x in r[0])}  ->  {r[1]}"))
        assert (r is None) == (name == "as written")
