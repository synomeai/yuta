"""Concrete yuta clients of an exchange. Run from the repository root."""
import tempfile
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
work = ROOT / ".work"
work.mkdir(exist_ok=True)
tempfile.tempdir = str(work)
sys.path.insert(0, str(ROOT / "Tests"))
from search import EXCHANGEABLE, refused, yuta

old = """Spec P {
  data Bit { Off; On; }
  data Key { A; B; }
  data Tree { End; Put(Key, Tree); }
  type X;
  fn start: X;
  fn id[T](once x: T): T;
  fn answer(k: Tree -> Bit, x: X): Bit;
}
Impl I : P {
  type X { Old; }
  fn start { Old }
  fn id[T](x) { x }
  fn answer(k, x) { match x { Old => k(Put(A, End)); } }
}
"""
new = old.replace("Old", "New").replace("A; B;", "C; B; A;")
client = """Library Client {
  use P;
  fn view(t: Tree): Bit {
    match t { End => On; Put(a, _) => match a { A => Off; _ => On; }; }
  }
  fn job(x: X): Bit { answer(view, id[X](x)) }
  fn check: Bit { job(start) }
}
"""
move = """Impl M : Exchange {
  use I; use I@2;
  data SameX(a: X, b: X@2) { All(index a: X, index b: X@2): SameX(a, b); }
  fn moveX(s) { match s { Old => New; } }
}
Proof R : Exchange(M) {
  use I; use I@2;
  law movedX(s) { All(s, moveX(s)) }
  law start_same { All(Old, New) }
  law id_same[T, U, W](p, q, x) { (x, refl, refl) }
  law answer_same(k, l, h, x, y, r) {
    match x { Old => match y { New =>
      h(Put(A, End), Put(A, End), Put(A, A, End, End, A, End));
    }; }
  }
}
Library Live {
  use Exchange; use Client; use Client@2;
  fn both: (Bit, Bit) { (job(start), job@2(moveX(start))) }
}
"""

way = ("exchange", "$0", "--", "$1")

# Extending Key under Tree breaks an exhaustive match with just A and B.
for version in (old, new):
    assert yuta("run", "$0", "--", "check", texts=[version + client]) == (0, "Off")
exact = client.replace("_ => On;", "B => On;")
assert yuta("$0", texts=[old + exact]) == (0, "checked")
refused("no case for C", "$0", texts=[new + exact])

# Run the same callback and id[X] on both sides, with and without moving.
both = [old + client, new + client, move]
code, out = yuta(*way, "--", "$2", texts=both)
assert code == 0 and out.startswith(EXCHANGEABLE), out
code, out = yuta(*way, "--", "$2", "--", "both", texts=both)
assert code == 0 and out.splitlines()[0] == "(Off, Off)", out
bad = new.replace("k(Put(A", "k(Put(C")
assert yuta("run", "$0", "--", "check", texts=[bad + client]) == (0, "On")
refused("l(Put(C, End))", *way, "--", "$2", texts=[old + client, bad + client, move])
print("nested match: Off on both sides; missing case and changed callback argument refused")

# An indexed hole only reaches a run-time argument via a Library record.
store = (ROOT / "research/scripts/exchange-relation/probes/Store.yuta").read_text()
wrap = """Library Extra { use Store;
  data Box { Wrap(Holds(start)); }
  fn keep(b: Box): Box { b }
}
"""
code, out = yuta(*way, texts=[store, store])
assert code == 1 and "law keeps_Holds(" in out and "fn moveHolds(" not in out, out
code, out = yuta(*way, texts=[store + wrap, store + wrap])
assert code == 1 and "fn moveHolds(" in out and "law keeps_Holds(" not in out, out
print("Library field: Holds changes from predicate to state")

# The library can change an answer through a transitive use of a number.
lib = """Library L {
  data Digit { Low = 0; High = 1; }
  data Pair { Two(Digit, Digit) = 0; }
  data Lamp { Off; On; }
  fn read(d: Pair): Lamp { match d { Two(Low, _) => Off; _ => On; } }
  fn say: Lamp { read(2) }
}
"""
lib2 = lib.replace("High = 1;", "High = 1; More = 2;")
for part, answer in [(lib, "On"), (lib2, "Off")]:
    assert yuta("run", "$0", "--", "say", texts=[part]) == (0, answer)
simple = "Spec S { data Bit { A; B; } fn f: Bit; } Impl I : S { fn f { A } }"
proof = "Proof M : Exchange { law f_same { refl } }"
code, out = yuta(*way, "--", "$2", texts=[lib + simple, lib2 + simple, proof])
assert code == 0 and out.startswith(EXCHANGEABLE), out
assert "not compared" in out and out.endswith("L.Digit, L.Pair, L.read, L.say"), out
uses = simple.replace("data Bit", "use L; fn speak: Lamp { say } data Bit")
refused("Digit has numbers", *way, texts=[lib + uses, lib2 + uses])
print("Library numeral: On vs Off reported as not compared; refused when used by Spec")
