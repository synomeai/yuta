"""Recheck window proposals as files alongside the unmodified Spec."""
import itertools
import random
import re
from pathlib import Path

from search import HERE, yuta
from window_variants import window_status


def examples():
    for name in ("Settings", "Policy"):
        spec = HERE / name / "Spec.yuta"
        code, out = yuta("fill", spec)
        assert code == 0 and out.startswith(window_status("checked solution") + "\n"), out
        assert yuta(spec, "$0", texts=[out]) == (0, "checked"), out
        if name == "Settings":
            assert "State(Got, Got, Got, Got, Got, Got)" in out
            assert out.count("  law ") == 9 and "not decided" not in out
        else:
            assert out.count("not decided by the laws") == 1
            assert ("when free(s) == Both, step(s, Take) may be (Got0, {free(t) == Only1}) [First] "
                    "or (Got1, {free(t) == Only0}) [Second], chose (Got0, {free(t) == Only1}) [First]") in out, out
            assert "State(Free)" in out and "=> First;" in out


def window_specs():
    from window_variants import checked_output

    specs = Path(__file__).with_name("WindowSpecs")
    for path in sorted(specs.glob("*.yuta")):
        kind, out = checked_output(path.read_text())
        assert kind == ("Never" if path.stem == "Flip" else "filled"), path
        notes = [line for line in out.splitlines() if line.startswith("// not decided by the laws:")]
        assert len(notes) <= 12, path
        for note in notes:
            assert not re.search(r"\b(W\d+|refl)\b", note), (path, note)
            options, chosen = note.rsplit(", chose ", 1)
            assert options.endswith(" or " + chosen) or " may be " + chosen + " or " in options, note
        if path.stem == "Login":
            assert len(notes) == 12 and "// remaining undecided choices: 34" in out
            assert "status(s) == Out" in notes[0] and "status(wrong(s)) == Out" in notes[0]
            assert notes[0].endswith(
                "wrong(s) may be {status(wrong(wrong(wrong(t)))) == Out} or "
                "{status(wrong(wrong(wrong(t)))) == In}, chose {status(wrong(wrong(wrong(t)))) == Out}")
        if path.stem == "Lift":
            assert len(notes) == 12 and "// remaining undecided choices: 12" in out
            assert any("press(OpenIt, s) may be Done or Refused, chose Done" in line for line in notes)
            assert any("press(Up, s) may be ({door(t) == Shut}, Done) or ({door(t) == Open}, Done), "
                       "chose ({door(t) == Shut}, Done)" in line for line in notes)


def choice_details():
    from window_variants import checked_output

    cycle = """Spec Cycle {
      data Bit { L; H; } data X;
      fn new: X; fn next(s: X): X; fn get(s: X): Bit;
      law starts: get(new) == L;
      law changes: get(next(new)) == H;
      law repeats(s: X): get(next(next(next(next(next(next(s))))))) == get(s);
    }"""
    kind, out = checked_output(cycle)
    changed = "get(next(next(t)))"
    assert kind == "filled" and (
        f"new may be {{{changed} == L}} or {{{changed} == H}}, chose {{{changed} == L}}") in out, out

    # The selected constructor has fields. Neither its arguments nor the
    # equality proof paired with it should appear as part of its name.
    kind, out = checked_output("""Spec Branch {
      data Bit { L; H; } data X;
      fn new: X; fn go(s: X): X; fn get(s: X): Bit;
      data Allowed(before: Bit, after: Bit) {
        Low(b: Bit): Allowed(b, L);
        High(b: Bit): Allowed(b, H);
      }
      law choose(s: X): (Allowed(get(s),get(go(s))), get(s) == get(s));
    }""")
    assert kind == "filled" and (
        "when get(s) == L, go(s) may be {get(t) == L} [Low] or {get(t) == H} [High], "
        "chose {get(t) == L} [Low]") in out, out


def roots():
    # Equal immediate answers, distinct answers after the same transition.
    spec = """Spec Roots {
      data Bit { L; H; } data X;
      fn new: X; fn other: X; fn go(s: X): X; fn get(s: X): Bit;
      law first: get(new) == L;
      law second: get(other) == L;
      law a: get(go(new)) == L;
      law b: get(go(other)) == H;
    }"""
    code, out = yuta("fill", "$0", texts=[spec])
    assert code == 0 and out.startswith(window_status("checked solution") + "\n"), out
    assert yuta("$0", "$1", texts=[spec, out]) == (0, "checked")
    mixed = spec[:-1] + "law same(s: X): get(s) == get(new); }"
    code, out = yuta("fill", "$0", texts=[mixed])
    assert code == 1 and "law no: Never" in out and window_status("checked proof of Never") in out.splitlines(), out
    code, msg = yuta("$0", "$1", texts=[mixed, out[out.index("Spec Refutation"):]])
    assert code == 0 and msg.startswith("checked, open:"), msg


def boundaries():
    # Ground visible arguments in both the premise and the transition.
    spec = """Spec Key {
      data B { L; H; } data K { A; C; } data X;
      fn new: X; fn a(s: X, k: K): X; fn get(s: X, k: K): B;
      law start(k: K): get(new,k) == L;
      law sets(s: X, k: K, h: get(s,k) == L): get(a(s,k),k) == H;
    }"""
    code, out = yuta("fill", "$0", texts=[spec])
    assert code == 0 and out.startswith(window_status("checked solution") + "\n") and "not decided" in out
    assert yuta("$0", "$1", texts=[spec, out]) == (0, "checked")
    nested = """Spec Maybe {
      data Bit { L; H; } data Got { None; Is(Bit); } data X;
      fn new: X; fn next(s: X): X; fn get(s: X): Got;
      law first: get(new) == Is(L);
      law later(s: X, v: Bit, h: get(s) == Is(v)): get(next(s)) == None;
    }"""
    code, out = yuta("fill", "$0", texts=[nested])
    assert code == 0 and out.startswith(window_status("checked solution") + "\n") and "X(Got)" in out, out
    assert yuta("$0", "$1", texts=[nested, out]) == (0, "checked")
    huge = source([(True, None, "abababab", "L")])
    code, out = yuta("fill", "$0", texts=[huge])
    assert code == 0 and yuta("$0", "$1", texts=[huge, out]) == (0, "checked"), out
    varied = source([(True, None, "abababab", "L"), (True, None, "", "H")])
    code, out = yuta("fill", "$0", texts=[varied])
    assert code == 0 and yuta("$0", "$1", texts=[varied, out]) == (0, "checked"), out
    limited = source([(True, None, "abababab", v) for v in "LH"])
    code, out = yuta("fill", "$0", texts=[limited])
    assert code == 1 and out.strip() == window_status("work limit reached, no conclusion") and "contradiction:" not in out, out
    hidden = source([])[:-1] + "law reset(s: X): a(s) == new; }"
    _, out = yuta("fill", "$0", texts=[hidden])
    assert "outside window class" in out and "reset equates hidden states" in out, out


def structured():
    from window_variants import outcome

    assert outcome("""Spec Joint {
     data B { L; H; }
     data X;
     fn new: X;
     fn a(s: X): X;
     fn b(s: X): X;
     fn see(s: X): B;
     data Flipped(x: B, y: B) { Up: Flipped(L,H); Down: Flipped(H,L); }
     data Different(x: B, y: B) { Good(x: B, y: B, p: Flipped(x,y)): Different(x,y); }
     law initial: see(new) == L;
     law opposite(s: X): Different(see(a(s)), see(b(s)));
     law require(s: X): see(b(s)) == L;
    }""") == "filled"
    assert outcome("""Spec Pair {
     data Bit { O; I; }
     data X;
     data Out { Done(X, Bit, X); }
     fn initial: X;
     fn get(s: X): Bit;
     fn pair(s: X): Out;
     fn fst(s: X): X { match pair(s) { Done(a, b, c) => a; } }
     fn snd(s: X): X { match pair(s) { Done(a, b, c) => c; } }
     fn answer(s: X): Bit { match pair(s) { Done(a, b, c) => b; } }
     law z: get(initial) == O;
     law one(s: X): get(fst(s)) == O;
     law two(s: X): get(snd(s)) == I;
     law b(s: X): answer(s) == get(s);
    }""") == "filled"
    assert outcome("""Spec Index {
     data B { L; H; } data X;
     fn new: X;
     fn get(k: B, s: X): B;
     fn add(k: B, s: X): X;
     law init: get(H,new) == L;
     law x(s: X): get(get(H,s), add(get(L,s),s)) == H;
    }""") == "filled"
    assert outcome("""Spec Test {
     data Bit { L; H; } data X;
     fn new: X;
     fn get(s: X): Bit;
     fn step(s: X): (Bit,X);
     fn reply(s: X): Bit { let (b,t) = step(s); b }
     fn next(s: X): X { let (b,t) = step(s); t }
     law zero(s: X): reply(s) == L;
     law one(s: X): get(next(s)) == H;
     law same(s: X): reply(s) == get(next(s));
    }""") == "Never"
    open_spec = """Spec Open {
      data B { L; H; } data X; fn see(s: X): B;
      law bad(s: X): L == H;
    }"""
    code, out = yuta("fill", "$0", texts=[open_spec])
    assert code == 1 and out.strip() == window_status(
        "no nonempty model found for bad, no closed starting state for a refutation, no conclusion"), out


def brute(rules):
    # Enumerate actual labelled machines. Any start can be renamed to 0.
    for n in range(1, 4):
        states = range(n)
        tables = list(itertools.product(states, repeat=n))
        for bits in itertools.product("LH", repeat=n):
            for a, b in itertools.product(tables, repeat=2):
                def observe(path, s):
                    if path in ("L", "H"):
                        return path
                    for op in path:
                        s = (a if op == "a" else b)[s]
                    return bits[s]

                if all((premise and observe(premise[0], s) != premise[1])
                       or observe(left, s) == observe(right, s)
                       for closed, premise, left, right in rules
                       for s in ([0] if closed else states)):
                    return True
    return False


def source(rules):
    text = """Spec Small {
      data Bit { L; H; } data X;
      fn new: X; fn a(s: X): X; fn b(s: X): X; fn get(s: X): Bit;
    """
    for j, (closed, premise, left, right) in enumerate(rules):
        def obs(path):
            if path in ("L", "H"):
                return path
            x = "new" if closed else "s"
            for op in path:
                x = f"{op}({x})"
            return f"get({x})"

        args = [] if closed else ["s: X"]
        if premise:
            args.append(f"h: {obs(premise[0])} == {premise[1]}")
        params = "(" + ", ".join(args) + ")" if args else ""
        text += f"law r{j}{params}: {obs(left)} == {obs(right)};\n"
    return text + "}"


def random_rules(seed):
    rng = random.Random(seed)
    # Every nonempty open path drops its first transition. All remaining
    # suffixes belong to the chosen chain, of length at most three.
    chain = "".join(rng.choices("ab", k=seed % 4))
    suffixes = [chain[k:] for k in range(len(chain) + 1)]
    paths = [""] + [op + w for op in "ab" for w in suffixes]
    rules = [(True, None, rng.choice(suffixes), rng.choice("LH")),
             (False, ("", rng.choice("LH")), "a" + chain, rng.choice("LH"))]
    for _ in range(rng.randrange(1, 6)):
        closed = rng.randrange(4) == 0
        pool = suffixes if closed else paths
        cond = (rng.choice(pool), rng.choice("LH")) if rng.randrange(2) else None
        rules.append((closed, cond, rng.choice(pool), rng.choice(pool + ["L", "H"])))
    return rules


def random_case(seed):
    rules = random_rules(seed)
    spec = source(rules)
    possible = brute(rules)
    code, out = yuta("fill", "$0", texts=[spec])
    status = "checked solution" if code == 0 else "checked proof of Never"
    assert window_status(status) in out.splitlines() and "limit reached" not in out, (seed, spec, out)
    if code == 0:
        assert "Impl " in out and "Proof " in out, (seed, out)
        assert yuta("$0", "$1", texts=[spec, out]) == (0, "checked"), (seed, out)
        # A checked solution can require more than three states.
        return "model" if possible else "larger"
    assert not possible and code == 1 and "law no: Never" in out, (seed, spec, out)
    checked, msg = yuta("$0", "$1", texts=[spec, out[out.index("Spec Refutation"):]])
    assert checked == 0 and msg.startswith("checked, open:"), (seed, msg)
    return "Never"


if __name__ == "__main__":
    examples()
    roots()
    boundaries()
    results = [random_case(seed) for seed in range(40)]
    from window_variants import small, variant, outcome
    small()
    window_specs()
    choice_details()
    structured()
    for seed in (results.index("Never"), results.index("model")):
        flags = ["rename", "swap", "relation", "args", "duplicate", "shuffle"]
        text = variant("Random", source(random_rules(seed)), flags, seed)
        assert outcome(text) == ("Never" if results[seed] == "Never" else "filled")
    assert "model" in results and "Never" in results
    print("Settings, Policy,", {r: results.count(r) for r in sorted(set(results))})
