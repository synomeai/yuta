"""Random functions that hold several rows at once, some written in place, with what they
have to give: together.py SEED DIRECTORY writes Random.yuta and random.json."""
import json
import pathlib
import random
import sys

r = random.Random(int(sys.argv[1]))
out = pathlib.Path(sys.argv[2])


def program(rows, bytes_, depth, fresh):
    """What to do with rows that are used once and bytes that are used freely."""
    if depth == 0:
        rows = r.sample(rows, len(rows))
        return ("end", rows)
    kind = r.choice("open open open push push push put up swap".split())
    a = r.choice(rows)
    others = [x for x in rows if x != a]
    new = f"r{fresh}"
    if kind == "open":
        x = f"x{fresh}"
        return ("open", a, x, new, program(others, bytes_, 0, fresh + 1), program(others + [new], bytes_ + [x], depth - 1, fresh + 1))
    if kind == "push":
        return ("let", new, ("push", r.choice(bytes_ + [str(r.randrange(256))]), a), program(others + [new], bytes_, depth - 1, fresh + 1))
    if kind == "put":
        return ("let", new, ("put", a, r.randrange(4), r.choice(bytes_ + ["7"])), program(others + [new], bytes_, depth - 1, fresh + 1))
    if kind == "up":
        return ("let", new, ("up", a, r.randrange(4)), program(others + [new], bytes_, depth - 1, fresh + 1))
    # A new row of one byte, right before what was made last.
    return ("let", new, ("push", r.choice(bytes_ + ["9"]), None), program(rows + [new], bytes_, depth - 1, fresh + 1))


def text(p, to):
    """A row is used once, so a name for it is put where it is used."""
    row = lambda a: to.get(a, a)
    if p[0] == "end":
        t = "Stop"
        for a in p[1]:
            t = f"join({row(a)}, {t})"
        return t
    if p[0] == "open":
        _, a, x, q, stop, more = p
        return f"match {row(a)} {{ Stop => {text(stop, to)}; Then({x}, {q}) => {text(more, to)}; }}"
    _, new, (kind, *xs), rest = p
    if kind == "push":
        made = f"Then({xs[0]}, {'Stop' if xs[1] is None else row(xs[1])})"
    elif kind == "put":
        made = f"put({row(xs[0])}, {xs[1]}, {xs[2]})"
    else:
        made = f"up({row(xs[0])}, {xs[1]})"
    return text(rest, {**to, new: made})


def run(p, env):
    val = lambda x: env[x] if x in env else int(x)
    if p[0] == "end":
        t = []
        for a in p[1]:
            t = env[a] + t
        return t
    if p[0] == "open":
        _, a, x, q, stop, more = p
        return run(stop, env) if not env[a] else run(more, {**env, x: env[a][0], q: env[a][1:]})
    _, new, (kind, *xs), rest = p
    if kind == "push":
        row = [val(xs[0])] + ([] if xs[1] is None else env[xs[1]])
    else:
        # put and up of Row.yuta change the place i, and every 2^64 places after it.
        row = list(env[xs[0]])
        if xs[1] < len(row):
            row[xs[1]] = val(xs[2]) if kind == "put" else (row[xs[1]] + 1) % 256
    return run(rest, {**env, new: row})


names, code, calls = ["a", "b", "c"], [], []
for k in range(12):
    p = program(names, ["x"], 7, 0)
    code.append(f"  fn f{k}(a: Row, b: Row, c: Row, x: Byte): Row {{ {text(p, {})} }}")
    code.append(f"  fn g{k}(a: Bytes, b: Bytes, c: Bytes, x: Byte): Bytes {{ done(f{k}(fill(a, Stop), fill(b, Stop), fill(c, Stop), x), End) }}")
    for _ in range(100):
        rows = [[r.randrange(256) for _ in range(r.choice([0, 1, 1, 1, 2, 3, 40]))] for _ in names]
        x = r.randrange(256)
        calls.append([f"Random.f{k}", rows, x, run(p, {**dict(zip(names, rows)), "x": x})])
        back = run(p, {**dict(zip(names, [a[::-1] for a in rows])), "x": x})
        calls.append([f"Random.g{k}", rows, x, back[::-1]])
(out / "Random.yuta").write_text("""Library Random {
  use Word; use Bytes; use Row;
  fn join(a: Row, b: Row): Row { match a { Stop => b; Then(x, q) => Then(x, join(q, b)); } }
""" + "\n".join(code) + "\n}\n")
(out / "random.json").write_text(json.dumps(calls))
