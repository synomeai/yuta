"""Derive accumulators and proof obligations from sums of subsequence counts."""
import sys
import subprocess
from pathlib import Path

TARGET = Path("research/PlannedStream.lean")
EVENTS = "abc"
TASKS = {"Cross": ("aa", "ab", "ba", "bc"),
         "Dual": ("aa", "ba", "ab", "cb"),
         "Repeat": ("aab",), "Mixed": ("a", "aa", "aa")}


def derive(ps):
    # Each new expression is strictly shorter along its parent edge.
    regs = [ps]
    parents = {}
    rows = {a: [] for a in EVENTS}
    for i, reg in enumerate(regs):
        for a in EVENTS:
            d = tuple(w[:-1] for w in reg if w.endswith(a))
            if any(d):
                if d not in regs:
                    parents[len(regs)] = (i, a)
                    regs.append(d)
                add = f"s.v{regs.index(d)}"
            else:
                add = str(len(d))
            rows[a].append(f"s.v{i}" + (f" + {add}" if add != "0" else ""))
    return regs, parents, rows


def arr(items):
    return "[" + ", ".join(items) + "]"


def word(w):
    return arr("Event." + a for a in w)


def spec(ps):
    return arr(map(word, ps))


def record(items):
    return "⟨" + ", ".join(items) + "⟩"


def state(name, fields):
    return [f"namespace {name}", "structure State where",
            *(f"  v{i} : Nat" for i in range(len(fields))),
            "def view (p : List Event) : State := " + record(fields)]


def close_branch(row):
    # Replace numeric increments by the corresponding empty-word scores.
    constants = {v.split(" + ")[-1] for v in row}
    proof = "  · "
    for n in sorted(constants):
        if n.isdigit():
            empty = arr(["[]"] * int(n))
            proof += f"rw [← show score {empty} p = {n} by simp [score, hits]]; "
    return proof + "rfl"


def compact(name, regs, rows):
    # Factor a two-term coordinate through two already available counters.
    for i, r in enumerate(regs):
        if i and len(r) == 2 and all((w,) in regs for w in r):
            break
    else:
        return len(regs), []
    keep = [j for j in range(len(regs)) if j != i]
    lines = ["namespace " + name, "structure Small where",
             *(f"  v{j} : Nat" for j in keep)]
    total = " + ".join(f"s.v{regs.index((w,))}" for w in r)
    lines += ["def pack (s : State) : Small := " + record(f"s.v{j}" for j in keep),
              "def restore (s : Small) : State := " + record(
                  total if j == i else f"s.v{j}" for j in range(len(regs))),
              "theorem recover (p : List Event) : restore (pack (view p)) = view p := by",
              "  simp [restore, pack, view, score]",
              "def smallUpdate (s : Small) : Event → Small"]
    for x, row in rows.items():
        fields = [row[j].replace(f" + s.v{i}", f" + ({total})") for j in keep]
        lines.append(f"  | .{x} => " + record(fields))
    lines += ["def sm : Machine Event Small := ⟨pack m.init, smallUpdate, Small.v0⟩",
              "theorem compactStep (p : List Event) (x : Event) :",
              "    sm.update (pack (view p)) x = pack (view (p++[x])) := by",
              "  have e : ∀ s, sm.update s x = pack (m.update (restore s) x) := by",
              "    intro s; cases x <;> rfl",
              "  rw [e, recover, step]",
              "theorem compactScan (xs : List Event) :",
              "    xs.foldl sm.update sm.init = pack (view xs) := by",
              "  have h := certify sm (fun p => pack (view p)) compactStep [] xs",
              "  rw [List.nil_append] at h; exact h",
              "end " + name, ""]
    return len(keep), lines


def stream(name, goal, right):
    ps = tuple(w[::-1] if right else w for w in goal)
    regs, parents, rows = derive(ps)
    lines = state(name, [f"score {spec(r)} p" for r in regs])
    init = record(str(r.count("")) for r in regs)
    lines += ["def update (s : State) : Event → State",
              *(f"  | .{a} => {record(row)}" for a, row in rows.items()),
              f"def m : Machine Event State := ⟨{init}, update, State.v0⟩",
              "theorem step (p : List Event) (x : Event) : m.update (view p) x = view (p++[x]) := by",
              "  cases x <;> simp only [m, update, view, delta]",
              *(close_branch(row) for row in rows.values()),
              f"theorem exactView (p q : List Event) : view p = view q ↔ Future {spec(ps)} p q := by",
              "  constructor",
              "  · intro h t; exact congrArg State.v0 (congruent m view step h t)",
              "  · intro h0"]
    for j, (i, a) in parents.items():
        lines.append(f"    have h{j} : Future {spec(regs[j])} p q := forced _ h{i} Event.{a}")
    rules = ", ".join(f"now _ h{i}" for i in range(len(regs)))
    lines += [f"    simp only [view, {rules}]",
              f"theorem scan (xs : List Event) : (xs.foldl m.update m.init).v0 = score {spec(ps)} xs := by",
              "  have h := certify m view step [] xs",
              "  rw [List.nil_append] at h",
              "  exact congrArg State.v0 h"]
    if right:
        lines += ["theorem result (xs : List Event) :",
                  f"    (xs.foldr (fun x s => m.update s x) m.init).v0 = score {spec(goal)} xs := by",
                  f"  rw [rightFold m, scan]; exact mirror {spec(goal)} xs"]
    return lines + ["end " + name, ""]


def chunks(name, ps):
    # Close the requested words under both sides of every cut.
    words = sorted({w[i:j] for w in ps for i in range(len(w))
                    for j in range(i+1, len(w)+1)})

    def ref(s, w):
        return f"{s}.v{words.index(w)}" if w else "1"

    def split(w):
        terms = [ref("l", w[:i]) + " * " + ref("r", w[i:]) for i in range(len(w)+1)]
        return " + (".join(terms) + ")" * (len(terms)-1)

    lines = state(name, [f"hits {word(w)} p" for w in words])
    lines += ["def merge (l r : State) : State := " + record(map(split, words)),
              "theorem law (p q : List Event) : merge (view p) (view q) = view (p++q) := by",
              "  simp only [merge, view, SymbolicStream.append, cuts, hits]",
              "def out (s : State) := " + " + (".join(ref("s", w) for w in ps) + ")"*(len(ps)-1),
              f"theorem result (t : Tree Event) : out (reduce view merge t) = score {spec(ps)} (flat t) := by",
              "  rw [treeCorrect view merge law]; simp [out, view, score]",
              "end " + name, ""]
    return len(words), lines


def generate():
    lines = ["import research.SymbolicStream", "-- Generated by Tests/b32i_stream.py",
             "namespace StreamPlans", "open SymbolicStream",
             "inductive Event where | a | b | c deriving DecidableEq", "",
             "example : score [[Event.a, .b]] [] = score [[Event.a, .b]] [.a] ∧",
             "    ¬ Future [[Event.a, .b]] [] [.a] := by",
             "  refine ⟨rfl, fun h => ?_⟩",
             "  have e := h [.b]; revert e; decide", ""]
    for name, ps in TASKS.items():
        assert all(set(w) <= set(EVENTS) for w in ps)
        sizes = {}
        for side, rev in [("Left", False), ("Right", True)]:
            regs, _, rows = derive(tuple(w[::-1] if rev else w for w in ps))
            sizes[side] = len(regs)
            lines += stream(name + side, ps, rev)
            width, reduced = compact(name + side, regs, rows)
            if reduced:
                print(name, side, "recomputed width", width, file=sys.stderr)
                lines += reduced
        sizes["Tree"], code = chunks(name + "Tree", ps)
        lines += code
        best = min(sizes, key=sizes.get)
        print(name, sizes, "selected", best, file=sys.stderr)
        lines.append(f"abbrev {name}State := {name}{best}.State")
        assert best != "Tree"  # current fixtures, no required parallelism
        fn = "foldl m.update" if best == "Left" else "foldr (fun x s => m.update s x)"
        proof = "scan" if best == "Left" else "result"
        lines += [f"open {name}{best} in",
                  f"def run{name} (xs : List Event) := (xs.{fn} m.init).v0",
                  f"theorem ok{name} (xs : List Event) : run{name} xs = score {spec(ps)} xs := {name}{best}.{proof} xs", ""]
    return "\n".join(lines + ["end StreamPlans", ""])


if __name__ == "__main__":
    code = generate()
    if sys.argv[1:] == ["--emit"]:
        print(code, end="")
    else:
        assert TARGET.read_text() == code
        assert len(derive(("a"*64,))[0]) == 64
        lean = ["lake", "env", "lean", "-DwarningAsError=true"]
        subprocess.run(lean + [TARGET], check=True)
        for old, new in [("s.v0 + s.v1", "s.v0"),
                         ("s.v1 + s.v2", "s.v1 + (s.v2 + 1)"),
                         ("l.v0 * r.v3", "0 * r.v3"),
                         ("s.v2 + s.v3", "s.v2 + s.v2")]:
            assert old in code
            run = subprocess.run(lean + ["--stdin"], text=True, capture_output=True,
                                 input=code.replace(old, new, 1))
            assert run.returncode and "error:" in run.stdout, run.stdout
            print("rejected", old, "→", new)
