"""Inputs of real size: a lexer and a bracket checker written in yuta read whole .yuta files,
and the kernel follows the same computations inside laws."""
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"
CHARS = [9, 10, *range(32, 127)]
KINDS = {**{ord(c): "Blank" for c in "\t\n "},
         **{ord(c): "Open" for c in "([{"}, **{ord(c): "Close" for c in ")]}"},
         **{c: "Letter" for c in CHARS if chr(c).isalnum() or chr(c) in "_'"}}


def program(laws=""):
    if laws.startswith("law "):
        laws = "} Proof ByLong : Long { " + laws
    kinds = " ".join(f"C{c} => {KINDS.get(c, 'Mark')};" for c in CHARS)
    return """Spec Long {
  data Char { %s }
  data Text { End; Put(Char, Text); }
  data Kind { Blank; Letter; Open; Close; Mark; }
  data Token { Word(Text); Sign(Char); }
  data Tokens { Done; More(Token, Tokens); }
  data Depth { Flat; In(Depth); }
  data Answer { Yes; No; }

  fn kind(c: Char): Kind { match c { %s } }
  fn turn(w: Text, a: Text): Text { match w { End => a; Put(c, r) => turn(r, Put(c, a)); } }
  // `w` holds the letters of the word being read, last one first.
  fn flush(w: Text, r: Tokens): Tokens {
    match w { End => r; Put(c, s) => More(Word(turn(w, End)), r); }
  }
  fn lex(t: Text, w: Text): Tokens {
    match t {
      End => flush(w, Done);
      Put(c, r) => match kind(c) {
        Blank => flush(w, lex(r, End));
        Letter => lex(r, Put(c, w));
        _ => flush(w, More(Sign(c), lex(r, End)));
      };
    }
  }
  // What to do next depends on the accumulator. Computing this before the
  // accumulator is known doubles the work at every character.
  fn nested(t: Text, d: Depth): Answer {
    match t {
      End => match d { Flat => Yes; In(e) => No; };
      Put(c, r) => match d {
        Flat => match kind(c) { Open => nested(r, In(Flat)); Close => No; _ => nested(r, Flat); };
        In(e) => match kind(c) { Open => nested(r, In(d)); Close => nested(r, e); _ => nested(r, d); };
      };
    }
  }
%s
}
""" % (" ".join(f"C{c};" for c in CHARS), kinds, laws)


def text(s):
    return "".join(f"Put(C{ord(c)}, " for c in s) + "End" + ")" * len(s)


def tokens(s):
    found = re.findall(r"[A-Za-z0-9_']+|\S", s)
    word = re.compile(r"[A-Za-z0-9_']+")
    return "".join(f"More({f'Word({text(t)})' if word.fullmatch(t) else f'Sign(C{ord(t)})'}, " for t in found) \
        + "Done" + ")" * len(found)


def run(path, function, *inputs):
    start = time.time()
    p = subprocess.run([BIN, "run", path, "--", function, "-"], input="\t".join(inputs) + "\n",
                       capture_output=True, text=True, timeout=60)
    assert p.returncode == 0, (function, p.stderr[:300])
    return p.stdout.strip(), time.time() - start


sources = [ROOT / "Examples" / n for n in ("Frame/Spec.yuta", "Laws.yuta", "Bounded/Proof.yuta")]
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Long.yuta"
    path.write_text(program())
    for source in sources:
        s = "".join(c for c in source.read_text() if ord(c) in CHARS)
        out, lexing = run(path, "lex", text(s), "End")
        assert out == tokens(s), source
        assert run(path, "nested", text(s), "Flat")[0] == "Yes"
        assert run(path, "nested", text(s + "{"), "Flat")[0] == "No"
        print(f"{source.name}: {len(s)} characters, lexed in {lexing:.2f} s")
    deep = "(" * 3000 + ")" * 3000
    out, spent = run(path, "nested", text(deep), "Flat")
    assert out == "Yes"
    print(f"brackets 3000 deep: {spent:.2f} s")
    # Checked by the kernel alone: a law that computes on 1000 characters, a computation that
    # branches on its stack at every character, and a constant 2000 characters long.
    s = (ROOT / "Examples/Laws.yuta").read_text()[:1000]
    laws = (f"law read: lex({text(s)}, End) == {tokens(s)} {{ refl }}",
            f"law closed: nested({text('([a]b)' * 150)}, Flat) == Yes {{ refl }}",
            f"fn long: Text {{ {text('ab' * 1000)} }}")
    for law in laws:
        path.write_text(program(law))
        start = time.time()
        p = subprocess.run([BIN, path], capture_output=True, text=True, timeout=60)
        assert p.returncode == 0 and p.stdout == "checked\n", (law[:60], p.stderr[:300])
        print(f"{law.split(':')[0]}: {time.time() - start:.2f} s")
    path.write_text(program(laws[1].replace("== Yes", "== No")))
    p = subprocess.run([BIN, path], capture_output=True, text=True, timeout=60)
    assert p.returncode != 0 and len(p.stderr) < 10000, "a false law was accepted"
print("long inputs: passed")
