"""Cross-module checks for the ecosystem proposal. Run after lake build yuta."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "Examples/One"
YUTA = ROOT / ".lake/build/bin/yuta"


def run(files, *args, want=None, failure=None):
    cmd = [YUTA, *files, *(["--run", *args] if args else [])]
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=120)
    out = (p.stdout + p.stderr).strip()
    if failure is None:
        if p.returncode != 0 or out != want:
            raise AssertionError((cmd, p.returncode, out, want))
    elif p.returncode != 1 or failure not in out:
        raise AssertionError((cmd, p.returncode, out, failure))


def edit(text, old, new):
    if text.count(old) != 1:
        raise AssertionError(f"Fixture changed at {old!r}")
    return text.replace(old, new)


def composition(tmp):
    files = [EXAMPLES / "Data" / f"{name}.yuta" for name in ("List", "Spine")]
    client = tmp / "Mix.yuta"
    src = """Library Mix {
  use Sequences;
  use Spine;
  fn pipe(xs: List[Bit]): Tree[Bit] { fromList(mark(xs)) }
}
"""
    client.write_text(src)
    run(files, want="checked")
    run([*files, client], failure="pipe uses List, which is declared in Sequences and in Spine")
    bit = "  data Bit { Off; On; }"
    seq = "  data List[A] { Nil; Cons(A, List[A]); }"
    shared = tmp / "Data.yuta"
    shared.write_text(f"Library Data {{\n{bit}\n{seq}\n}}\n")
    for f in files:
        text = edit(edit(f.read_text(), bit, "  use Data;"), seq, "")
        (tmp / f.name).write_text(text)
    client.write_text(edit(src, "  use Spine;", "  use Spine;\n  use Data;"))
    run([shared, *(tmp / f.name for f in files), client], "pipe", "Cons(Off, Nil)",
        want="Node(Empty, On, Node(Empty, Off, Empty))")
    print("List + Spine: private copies rejected, shared declarations compose")


def policy(tmp):
    origin = EXAMPLES / "Policy"
    client = tmp / "Client.yuta"
    client.write_text("""Library Client {
  use Policy;
  fn first: Reply { reply(start, Take) }
}
""")
    for fixed in (False, True):
        spec = tmp / "Spec.yuta"
        spec.write_text(edit((origin / spec.name).read_text(), "  data State;",
                             "  data State;\n  fn start: State;\n  law initial: free(start) == Both;"
                             + ("\n  law pick: reply(start, Take) == Got0;" if fixed else "")))
        for name, start, reply in (("High", "S0", "Got1"), ("Low", "S3", "Got0")):
            impl = tmp / f"{name}.yuta"
            text = edit((origin / impl.name).read_text(), "  fn free(s)",
                        f"  fn start {{ {start} }}\n  fn free(s)")
            impl.write_text(edit(text, "  law allowed(s, o)", "  law initial { refl }\n"
                                 + ("  law pick { refl }\n" if fixed else "")
                                 + "  law allowed(s, o)"))
            run([spec, client, impl], "first", want=reply,
                failure="the two sides differ" if fixed and name == "High" else None)
    print("Policy: both satisfy the open choice, only Low satisfies the fixed choice")


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        composition(Path(d))
        policy(Path(d))
