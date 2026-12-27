"""Write YutaSets.yuta: for the grammar of yuta, what each name
can begin with and have after it, and the way to choose. The proof in the same
file checks the table, so nothing here has to be trusted."""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
source = re.sub(r"//.*", "", (HERE / "Yuta.yuta").read_text())


def listed(kind):
    body = re.search(rf"data {kind} \{{(.*?)\}}", source, re.S).group(1)
    return re.findall(r"\w+", body)


KINDS, NAMES = listed("Kind"), listed("Name")


def symbols(*xs):
    return list(xs)


scope = {"None_": [], "Eat": lambda k: ("eat", k), "Read": lambda x: ("read", x), "NoWay": [],
         "Then": lambda a, r: [a, *r], "Way": lambda p, r: [p, *r], "only": lambda p: [p], "or_": lambda p, q: [p, q],
         "may": lambda p: [[], p],
         "list_": lambda c, i, m: [[("eat", c)], [i, ("read", m)]],
         "more": lambda c, s, a: [[("eat", c)], [("eat", s), ("read", a)]],
         **{n: symbols for n in ("one", "two", "three", "four", "five", "six")}}
names = {f"n_{n}": n for n in NAMES} | {f"k_{k}": k for k in KINDS}

body = source[source.index("fn ways(x) {"):]
WAYS = {}
for name, text in re.findall(r"^      (\w+) =>\s*(.*?);\n(?=\s*\w+ =>|\s*\n|    \})", body, re.S | re.M):
    text = re.sub(r"Eat\((\w+)\)", r"Eat(k_\1)", text)
    text = re.sub(r"Read\((\w+)\)", r"Read(n_\1)", text)
    text = re.sub(r"\blist\((\w+), (.*), (\w+)\)", r"list_(k_\1, \2, n_\3)", text)
    text = re.sub(r"\bmore\((\w+), (\w+), (\w+)\)", r"more(k_\1, k_\2, n_\3)", text)
    text = re.sub(r"\bNone\b", "None_", re.sub(r"\bor\(", "or_(", text))
    WAYS[name] = eval(text, scope | names)
assert set(WAYS) == set(NAMES), set(NAMES) ^ set(WAYS)

NAMED = {"Big", "Small", "Number", "BigFrom", "SmallFrom", "Own"}
WORDS = NAMED | {"Under", "Data", "Fn", "Law", "Use", "Match", "As", "Let", "Rewrite", "Role", "Filler", "For", "Usage"}
FITS = {"Plain": {"Big", "Small", "Own"}, "Variable": {"Small", "Under"}, "Made": {"Big", "BigFrom", "Number"},
        "Called": NAMED, "Word": WORDS, "Stop": set()}


def fits(k):
    return FITS.get(k, {k})


empty = set()
begins = {n: set() for n in NAMES}
after = {n: set() for n in NAMES}
after["File"] = {"Stop"}


def opens(p):
    out = set()
    for s, v in p:
        if s == "eat":
            return out | fits(v)
        out |= begins[v]
        if v not in empty:
            return out
    return out


def all_empty(p):
    return all(s == "read" and v in empty for s, v in p)


def state():
    return len(empty), sum(map(len, begins.values())), sum(map(len, after.values()))


before = None
while before != state():
    before = state()
    for x, ways in WAYS.items():
        for p in ways:
            begins[x] |= opens(p)
            if all_empty(p):
                empty.add(x)
            for i, (s, v) in enumerate(p):
                if s == "read":
                    after[v] |= opens(p[i + 1:]) | (after[x] if all_empty(p[i + 1:]) else set())

pick = {}
for x, ways in WAYS.items():
    for i, p in enumerate(ways):
        for k in opens(p) | (after[x] if all_empty(p) else set()):
            assert pick.setdefault((x, k), i) == i, f"{x}: {k} fits two ways"


def weights(spare):
    """How often each name can be read before a token pays for it, if there is a bound."""
    weight = {n: 0 for n in NAMES}
    for _ in range(len(NAMES) + 1):
        old = dict(weight)
        for x, ways in WAYS.items():
            weight[x] = max(0, *(1 + sum(1 + weight[v] if s == "read" else -spare for s, v in p) for p in ways))
        if weight == old:
            return weight
    return None


SPARE = next(n for n in range(100) if weights(n))
weight = weights(SPARE)


def nat(n):
    return "Suc(" * n + "Zero" + ")" * n


def cases(var, rows, rest):
    """Rows with the same answer are written once, as a function."""
    inner = " ".join(f"{k} => {v};" for k, v in rows)
    return f"match {var} {{ {inner} _ => {rest}; }}" if rows else rest


sets = {}


def named(ks):
    if not ks:
        return "No"
    key = tuple(k for k in KINDS if k in ks)
    return sets.setdefault(key, f"set{len(sets)}") + "(k)"


def by_name(f):
    return "\n".join(f"      {n} => {f(n)};" for n in NAMES)


begins_text = by_name(lambda n: named(begins[n]))
after_text = by_name(lambda n: named(after[n]))
pick_text = by_name(lambda n: cases("k", [(k, nat(pick[n, k])) for k in KINDS if pick.get((n, k), 0)], "Zero"))
sets_text = "\n".join(
    f"  fn {f}(k: Kind): Answer {{ match k {{ {' '.join(k + ' => Yes;' for k in ks)} _ => No; }} }}" for ks, f in sets.items())
top = max(weight.values())
chain = "\n".join(f"  fn w{i}: Nat {{ {'Zero' if i == 0 else f'Suc(w{i-1})'} }}" for i in range(max(SPARE, top, len(KINDS)) + 1))


def listing(kind, items):
    out = "Last"
    for x in reversed(items):
        out = f"{kind}({x}, {out})"
    return out


def lines(text, width=110):
    out, row = [], ""
    for part in re.split(r"(?<=, )", text):
        if len(row) + len(part) > width:
            out.append(row.rstrip())
            row = ""
        row += part
    return ("\n    ").join([*out, row])


(HERE / "YutaSets.yuta").write_text(f"""// One token decides how to go on in the grammar of yuta. The table is written by
// sets.py; the proof below tries every name, way and kind.
Impl YutaSets : Sets {{
  use Yuta;
  fn end {{ Stop }}
{sets_text}
  fn empty(x) {{ {cases("x", [(n, "Yes") for n in NAMES if n in empty], "No")} }}
  fn begins(x, k) {{
    match x {{
{begins_text}
    }}
  }}
  fn after(x, k) {{
    match x {{
{after_text}
    }}
  }}
  fn pick(x, k) {{
    match x {{
{pick_text}
    }}
  }}
{chain}
  fn weight(x) {{
    match x {{
{by_name(lambda n: f"w{weight[n]}")}
    }}
  }}
  fn spare {{ w{SPARE} }}
  fn kinds {{
    {lines(listing("Kind", KINDS))}
  }}
  fn number(k) {{
    match k {{
{chr(10).join(f"      {k} => w{i};" for i, k in enumerate(KINDS))}
    }}
  }}
}}

Proof YutaFine : Sets for YutaSets {{
  use Yuta;
  law last {{ refl }}
  law listed(k) {{ match k {{ {" ".join(f"{k} => refl;" for k in KINDS)} }} }}
  // Every name, with each of its ways and every kind, is tried here.
  law table(x) {{
    match x {{
{by_name(lambda n: "refl")}
    }}
  }}
}}
""")
print(f"{len(NAMES)} names, {len(KINDS)} kinds, {len(sets)} sets, weights up to {top}, {SPARE} spare")
