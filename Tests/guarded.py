"""Regression checks against the compiled A4 reader, checker and linker."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "Examples/A5"
SPEC = (EXAMPLES / "Buffer.yuta").read_text()
IMPL = (EXAMPLES / "Write.yuta").read_text()
PROOF = EXAMPLES / "Guarantees.yuta"


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def check(label, expected, *, spec=SPEC, impl=IMPL, linked=False):
    with TemporaryDirectory() as folder:
        src = Path(folder) / "Buffer.yuta"
        body = Path(folder) / "Write.yuta"
        src.write_text(spec)
        body.write_text(impl)
        cmd = [ROOT / ".lake/build/bin/yuta4", "Guarded"]
        if linked:
            cmd.extend(["Impl.Write", "Proof.Guarantees"])
        cmd.extend(["--", src])
        if linked:
            cmd.extend([body, PROOF])
        result = run(cmd, text=True, capture_output=True, timeout=60)
        message = result.stdout + result.stderr
        success = expected in ("accepted", "open Spec")
        if result.returncode != (0 if success else 1) or expected not in message:
            raise AssertionError(f"{label}: expected {expected}, got {message}")
        print(f"{label}: {expected}")


def probe(label, expected, body):
    # Exercise consuming positions independently of the erased outcomes law.
    spec = replace_once(SPEC, "  fn reuse edit", "  fn " + body + ";\n  fn reuse edit")
    check(label, expected, spec=spec)


def main():
    check("response, refusal and retry", "accepted", linked=True)
    check("silent success", "mismatch", linked=True,
          impl=replace_once(IMPL, "pack(Cells,U0,right)", "pack(Cells,left,right)"))
    check("write on refusal", "mismatch", linked=True,
          impl=replace_once(IMPL, "pack(State(Own(w,k,g)), t, old)",
                            "split(old, s: State(Own(w,k,g)), a,b, "
                            "pack(State(Own(w,k,g)),t,pack(Cells,U0,b)))"))
    # Replacing the original ticket with an index-only reference is illegal.
    check("no authority", "binder", linked=True, spec=replace_once(
        SPEC, "reply: Reply, erase ticket:", "reply: Reply, index ticket:"))
    base = ("tryWrite(index Own: Authority, index w: U1, index k: U1, index g: U1, "
            "index other: U1, linear step: Step(Own(w,k,g)), erase t: Own(W,K,G), "
            "linear data: Cells): State(Own(w,k,g)) = step(t,data)")
    for name, indices in [("matching", "w,k,g"), ("world", "other,k,g"),
                          ("key", "w,other,g"), ("generation", "w,k,other")]:
        probe(name, "open Spec" if name == "matching" else "mismatch",
              replace_once(base, "W,K,G", indices))
    probe("duplicate ticket", "binder",
          "dup(index C: U0, erase t: C): sig erase erase a: C. C = "
          "pack(sig erase erase a: C. C,t,t)")
    probe("leak ticket", "binder", "leak(index C: U0, erase t: C): C = t")
    probe("abandon ticket", "binder",
          "lose(index C: U0, linear s: State(C)): Cells = split(s,whole: Cells,t,x,x)")
    probe("replay closure", "capture",
          "cache(index C: U0, erase t: C): pi many linear x: Cells. State(C) = "
          "lam many linear x: Cells. pack(State(C),t,x)")
    probe("wrong recovery", "mismatch",
          "recover(index A: U0, index B: U0, linear s: State(A)): State(B) = "
          "split(s,whole: State(B),t,x,pack(State(B),t,x))")
    retry = ("again(index C: U0, linear first: Step(C), linear next: Step(C), "
             "erase original: C, linear x: Cells): State(C) = "
             "split(first(original,x),whole: State(C),returned,y,next(returned,y))")
    probe("use returned ticket", "open Spec", retry)
    probe("reuse original", "binder", replace_once(retry, "next(returned,y)", "next(original,y)"))
    # A deliberately non-injective family shows what the host must guarantee.
    probe("collapsed generations", "open Spec",
          "weak(index A: U0, index w: U1, index k: U1, index g: U1): U0 = pi linear x: A. A; "
          "fn cross(index A: U0, index w: U1, index k: U1, index g: U1, index other: U1, "
          "erase t: weak(A,w,k,g), linear x: Cells): State(weak(A,w,k,other)) = "
          "pack(State(weak(A,w,k,other)),t,x)")


if __name__ == "__main__":
    main()
