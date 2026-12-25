"""B4.3b experiment. Trusted policy/interface, untrusted candidate; no repair in the checker."""
from collections import deque
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "Examples/B43B"
VM = ROOT / ".lake/build/bin/yuta-old"
GEN = VM.with_name("yuta-gen")
PUBLIC = ("Both", "Only0", "Only1", "Neither")
OPS = ("Take", "Release0", "Release1")
REPLIES = ("Got0", "Got1", "Busy", "Invalid", "Released")


def run(*args):
    proc = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=60)
    if proc.returncode:
        raise ValueError(proc.stderr.strip() or proc.stdout.strip() or str(proc.returncode))
    return proc.stdout.strip()


def load_policy(work):
    # The candidate never supplies this file or a different initial public state.
    spec, ref = work/"Spec.yuta", work/"oracle"
    spec.write_bytes((EX/"Spec.yuta").read_bytes())
    run(GEN, spec, ref)
    table = {}
    for s, a in product(PUBLIC, OPS):
        text = run(VM, "verify", spec, ref/"Impl.yuta", ref/"Proof.yuta", "allowed", f"{a}({s})")
        tag, *args = re.findall(r'\w+', text)
        if (tag, len(args)) not in {("One", 2), ("Either", 4)}:
            raise ValueError("unsupported choice")
        choices = list(zip(args[::2], args[1::2]))
        if any(o not in REPLIES or t not in PUBLIC for o,t in choices):
            raise ValueError("invalid reference result")
        if len(dict(choices)) != len(choices):
            raise ValueError("a reply must determine the successor")
        table[s,a] = dict(choices)
    return table


def implementation(path, work):
    # A snapshot avoids mixing revisions across successive CLI calls.
    src = work/"Candidate.yuta"
    src.write_bytes(path.read_bytes())
    run(VM, "check", src)
    table = {}
    def step(c, a):
        if (c,a) not in table:
            result = run(VM, "run", src, "step", f"{a}({c})")
            match = re.fullmatch(r'(\w+)\((\w+)\)', result)
            if not match or match[1] not in REPLIES:
                raise ValueError("expected Reply(State)")
            table[c,a] = match.groups()
        return table[c,a]
    return step


def explore(policy, step, start, limit=64):
    # BFS over pairs. One private state may correspond to several public ones.
    todo = deque([("Both",start,[])])
    seen = {("Both",start)}
    while todo:
        s,c,trace = todo.popleft()
        for a in OPS:
            o,d = step(c,a)
            allowed = policy[s,a]
            if o not in allowed:
                return dict(status="counterexample", prefix=trace, public=s, private=c,
                            operation=a, observed=o, successor=d, allowed=allowed)
            t = allowed[o]
            if (t,d) not in seen:
                if len(seen) >= limit:
                    return dict(status="unknown", reason="pair budget", checkedPairs=len(seen))
                seen.add((t,d))
                todo.append((t,d,trace+[dict(public=s,private=c,operation=a,observed=o,successor=d)]))
    return dict(status="simulation", pairs=sorted(seen))


def certify(policy, step, start, pairs, work):
    """Recheck extracted finite tables and their witness using Lean's kernel."""
    states = sorted({c for _,c in pairs})
    def matrix(xs, ys, cell):
        def arr(items):
            return "#[" + ",".join(items) + "]"
        return arr(arr(cell(x,y) for y in ys) for x in xs)
    def edge(o,t,domain):
        return f"({REPLIES.index(o)},{domain.index(t)})"
    rules = matrix(PUBLIC, OPS, lambda s,a: "[" + ",".join(
        edge(o,t,PUBLIC) for o,t in policy[s,a].items()) + "]")
    machine = matrix(states, OPS, lambda c,a: edge(*step(c,a),states))
    witness = matrix(PUBLIC, states, lambda s,c: "true" if (s,c) in pairs else "false")
    src = work/"Check.lean"
    src.write_text(f"""import research.PolicyRefinement
open PolicyRefinement
abbrev S := Fin {len(PUBLIC)}
abbrev C := Fin {len(states)}
abbrev O := Fin {len(REPLIES)}
abbrev A := Fin {len(OPS)}
def allowed : Array (Array (List (O × S))) := {rules}
def transitions : Array (Array (O × C)) := {machine}
def rel : Array (Array Bool) := {witness}
def p : Policy S A O := fun s a o t => (o,t) ∈ allowed[s.val]![a.val]!
def f : Machine C A O := fun c a => transitions[c.val]![a.val]!
def r (s : S) (c : C) := rel[s.val]![c.val]! = true
theorem steps : ∀ s c, r s c → ∀ a, ∃ t, p s a (f c a).1 t ∧ r t (f c a).2 := by
  unfold p r f
  decide
theorem checked : Sim (graph f) p Eq Eq (fun c s => r s c) := by
  rintro c s k a _ rfl o d (step : f c a = _)
  obtain ⟨t,x,y⟩ := steps s c k a
  rw [step] at x y
  exact ⟨o,t,x,rfl,y⟩
example : Incl (graph f) {states.index(start)} p 0 :=
  checked.included (by unfold r; decide)
""")
    run("lake", "env", "lean", src)


def repair_options(policy, step, start, failure, states, limit):
    """Only search one substituted transition on the failing path.
    Recheck the whole reachable product, even when a prefix now changes.
    The caller supplies the candidate state alphabet, not the acceptance rule.
    """
    if len(states)>16 or any(not re.fullmatch(r'\w+', c) for c in states):
        raise ValueError("expected up to 16 state names")
    seen = set()
    hints = []
    for record in failure["prefix"]+[failure]:
        s,c,a = (record[k] for k in ("public","private","operation"))
        if (c,a) in seen:
            continue
        seen.add((c,a))
        choices, pending = [], []
        for o,t in product(policy[s,a],dict.fromkeys(states)):
            if (o,t)==step(c,a):
                continue
            def edited(x,b):
                return (o,t) if (x,b)==(c,a) else step(x,b)
            edge = {"reply":o,"nextPrivate":t}
            try:
                verdict = explore(policy,edited,start,limit)
            except (ValueError,OSError,subprocess.TimeoutExpired):
                pending.append(edge)
                continue
            if verdict["status"]=="simulation":
                choices.append(edge)
            elif verdict["status"]=="unknown":
                pending.append(edge)
        hints.append(dict(private=c, operation=a, proposals=choices, pending=pending))
    return hints


def evaluate(policy, path, start, work, limit=64, states=()):
    if not re.fullmatch(r'\w+', start):
        raise ValueError("invalid start")
    step = implementation(path,work)
    result = explore(policy,step,start,limit)
    if result["status"] == "simulation":
        certify(policy,step,start,result["pairs"],work)
        result["status"] = "certified-table"
    elif states and result["status"]=="counterexample":
        result["repairScope"] = "one transition on trace, supplied states only; recheck source"
        result["hints"] = repair_options(policy,step,start,result,states,limit)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("candidate",type=Path)
    parser.add_argument("start")
    parser.add_argument("--states",nargs="+",default=[],help="candidate states for one-edit hints")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        try:
            result = evaluate(load_policy(Path(d)),args.candidate,args.start,Path(d),states=args.states)
        except (OSError, ValueError, subprocess.TimeoutExpired) as e:
            result = dict(status="unknown",reason=str(e))
        print(json.dumps(result, ensure_ascii=False))
        raise SystemExit({"certified-table":0, "counterexample":1, "unknown":3}[result["status"]])
