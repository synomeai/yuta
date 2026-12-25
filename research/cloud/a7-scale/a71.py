"""A7.1-5. Python 3.10+, no dependencies. Finite Store fragment only."""
from dataclasses import dataclass, replace
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import subprocess
import re

V = tuple("vlr")
PERMS = tuple(permutations(V))
ALL = tuple(product(PERMS, repeat=2))
ID, SWAP = V, tuple("lvr")
EMPTY = (None,) * 3
OPEN = (EMPTY, EMPTY)
# Observation (selector, tuple of source variables at spare,left,right).
STRONG = ((0, SWAP), (1, ID))
WEAK = STRONG[:1]
RIGHT = ((0, tuple("rlv")), (1, ID))

def check(condition, reason="invariant failed"):
    if not condition:
        raise AssertionError(reason)

@dataclass(frozen=True)
class Real:
    impl: tuple
    obligations: tuple
    witness: str = "h"

def replay(r):
    # Independent forward evaluation of the two branches on distinct symbols.
    return (r.witness == "h" and r.impl in ALL and
            all(b in (0,1) and r.impl[b] == expected for b, expected in r.obligations))

def baseline(goals):
    for i in ALL:
        r = Real(i, goals)
        if replay(r):
            yield r

@dataclass(frozen=True)
class Branch:
    live: tuple = EMPTY
    ticket: str | None = None
    captures: tuple = ()

    def residual(self):
        if len(self.live) != 3 or self.ticket not in (None, "t") or self.captures:
            raise ValueError("ill-formed erased slot or captured input")
        available = list(V)
        for x in self.live:
            if x is not None:
                available.remove(x)  # rejects repeated, erased, or out-of-scope names
        return tuple(available), (() if self.ticket else ("t",))

    def completions(self):
        left, erased = self.residual()
        # The erased slot has exactly one legal completion.
        full = replace(self, ticket=erased[0] if erased else self.ticket)
        for rest in permutations(left):
            it = iter(rest)
            result = replace(full, live=tuple(next(it) if x is None else x for x in self.live))
            check(result.residual() == ((), ()))
            yield result.live

def require(pattern, demand):
    if len(demand) != 3:
        raise ValueError("wrong arity")
    out = []
    for x,y in zip(pattern,demand):
        if x is not None and y is not None and x != y:
            raise ValueError("inconsistent constraints")
        out.append(x if x is not None else y)
    return tuple(out)

def solve(goals, partial=OPEN, *, verify=replay):
    """Inverse h-conversion rule. A neutral selector is outside this rule."""
    if len(partial) != 2:
        raise ValueError("two branches required")
    patterns = list(partial)
    for b,want in goals:
        if b not in (0,1):
            raise NotImplementedError("unknown selector: defer to general search")
        try:
            patterns[b] = require(patterns[b], want)
        except ValueError:
            return
    try:
        branches = [tuple(Branch(p).completions()) for p in patterns]
    except ValueError:
        return
    for i in product(*branches):
        r = Real(i, goals)
        check(verify(r), "invalid inferred proof")
        yield r

# A7.4. A rule rearranges the result, keeping the ticket and selector fixed.
def permute(p, xs):
    if p not in PERMS:
        raise ValueError("not a linear rule")
    return tuple(xs[V.index(k)] for k in p)

def inverse(p):
    return tuple(V[p.index(k)] for k in V)

def lower(goals, rules):
    for p in reversed(rules):
        if p not in PERMS:
            raise ValueError("invalid step")
        goals = tuple((b,permute(inverse(p),want)) for b,want in goals)
    return goals

def lift(src, goals, rules):
    check(replay(src) and src.obligations == lower(goals, rules))
    i = src.impl
    for p in rules:
        i = tuple(permute(p, branch) for branch in i)
    out = Real(i, goals)
    check(replay(out))
    return out

def related(src, dst, rules):
    # Includes unobserved branches. Weak correctness alone is insufficient.
    return replay(src) and replay(dst) and lift(src, dst.obligations, rules) == dst

def fit(p,x):
    return all(a is None or a == b for a,b in zip(p,x))

def rejects(f):
    try:
        f()
    except (ValueError,NotImplementedError):
        return
    raise AssertionError("unexpected acceptance")

def compare(g):
    # Count whole assignments before proof filtering (independent of success).
    seen = []
    def checked(r):
        seen.append(r.impl)
        return replay(r)
    return tuple(solve(g, verify=checked)),len(seen)

def tests():
    for name,g in [('strong', STRONG), ('weak',WEAK), ('right',RIGHT),
                   ('conflict', WEAK+((0,ID),)), ('open',())]:
        a = tuple(baseline(g))
        b,checked = compare(g)
        check(a == b)
        print(name, "forward=36 inverse=%d solutions=%d" % (checked,len(a)))
    weak = list(solve(WEAK))
    check(weak[2].impl[1] == SWAP and not replay(replace(weak[2],obligations=STRONG)))
    check(not replay(replace(weak[0],impl=(ID,ID))))
    check(not replay(replace(weak[0],witness="other")))
    check(len(list(solve(WEAK+WEAK))) == 6)
    rejects(lambda:list(solve(((None,ID),))))
    for bad in [Branch(('t','l','r')),Branch(ticket='v'),Branch(captures=('t',)),
                Branch(captures=('l',)), Branch(('v','v',None))]:
        rejects(bad.residual)
    # All partial assignments including illegal duplicate uses; independent oracle.
    pats = tuple(product((None,)+V, repeat=3))
    for g in (STRONG,WEAK,()):
        ref = tuple(baseline(g))
        for p,q in product(pats, repeat=2):
            expect = {r for r in ref if fit(p,r.impl[0]) and fit(q,r.impl[1])}
            check(set(solve(g,(p,q))) == expect)
    print("partial pairs", len(pats)**2 * 3)
    demands = ((),) + tuple((x,) for x in product(V,repeat=3))
    for u,w in product(demands,repeat=2):
        g = tuple((j,x) for j,d in enumerate((u,w)) for x in d)
        check(list(baseline(g)) == list(solve(g)))
    print("contracts",len(demands)**2)
    # Pruning for the h rule is unsound for a different proof library.
    # Add a second assumption furnishing a distinct result at Granted.
    second = ((0,ID),)
    union = {x.impl for g in (WEAK,second) for x in solve(g)}
    check(len(union) == 12 and len(union - {x.impl for x in solve(WEAK)}) == 6)
    # A changed, unobserved branch need not invalidate a reusable proof term.
    check(replay(replace(weak[0],impl=weak[2].impl)))
    for p,q in product(PERMS,repeat=2):
        rules = (p,q)
        for g in (STRONG, WEAK, ()):
            sub = lower(g,rules)
            outs = set()
            for src in solve(sub):
                dst = lift(src,g,rules)
                check(lift(lift(src,lower(g,(q,)),(p,)),g,(q,)) == dst)
                outs.add(dst)
            check(outs == set(baseline(g)))
    print("two-step chains",36,"instances",36*(1+6+36))
    check(not related(weak[0],weak[2],(ID,)))
    rejects(lambda:lower((),(tuple("vvr"),ID)))
    print("negative checks passed")

SPEC = """Spec Store {
  fn Cells(index A: U0): U0 = sig linear linear left: A. A;
  fn Receipt(index A: U0): U0 = sig linear linear spare: A. Cells(A);
  fn State(index A: U0, index C: U0): U0 = sig erase linear ticket: C. Receipt(A);
  fn Step(index A: U0, index C: U0): U0 =
    pi many erase ticket: C. pi linear value: A. pi linear input: Cells(A). State(A,C);
  fn Branch(index R: U0): U2 = pi many index unit: U1. R;
  fn Reply : U2 = pi index R: U0. pi reuse yes: Branch(R). pi reuse no: Branch(R). R;
  fn Granted(index R: U0, reuse yes: Branch(R), reuse no: Branch(R)): R = yes(U0);
  fn Denied(index R: U0, reuse yes: Branch(R), reuse no: Branch(R)): R = no(U0);

  fn reuse edit(many index A: U0, index C: U0, linear reply: Reply, erase ticket: C,
                linear value: A, linear input: Cells(A)): State(A,C);

  fn erase outcomes(index A: U0, index C: U0, index t: C, index v: A, index l: A, index r: A,
                    index P: pi index ok: State(A,C). """
def pack(xs):
    a,b,c = xs
    return f"pack(State(A,C),t,pack(Receipt(A),{a},pack(Cells(A),{b},{c})))"

def spec(g):
    check(tuple(b for b,_ in g) in ((0,),(0,1)))
    sig = "pi index no: State(A,C). " if len(g)==2 else ""
    args = ",\n                                ".join(pack(x) for _,x in g)
    calls = ",".join(f"edit(A,C,{s},t,v,pack(Cells(A),l,r))" for s in ("Granted","Denied")[:len(g)])
    return SPEC+sig+"U0,\n                    linear h: P("+args+")):\n    P("+calls+");\n}\n"

def sources(r):
    check(replay(r))
    handlers = ",\n".join("""      lam many index unit: U1.
        lam many erase t: C. lam linear v: A. lam linear old: Cells(A).
          split(old, whole: State(A,C), l, r,
            """+pack(xs)+")" for xs in r.impl)
    impl = """Impl Write : Spec.Store {
  fn edit(A,C,reply,ticket,value,input) {
    reply(Step(A,C),
"""+handlers+""",
      ticket,value,input)
  }
}
"""
    proof = """Proof Guarantees : Spec.Store for Impl.Write {
  fn outcomes(A,C,t,v,l,r,P,h) { h }
}
"""
    return {"Buffer.yuta":spec(r.obligations),"Write.yuta":impl,"Guarantees.yuta":proof}

def compact(s):
    return " ".join(re.findall(r'\w+|[^\s\w]',s))

def parse_store(s):
    """Recognize exactly two closed Store schemas modulo whitespace and edit's name.
    Match the h argument in the premise, never the literal test answers.
    """
    text = compact(s)
    m = re.search(r'fn reuse ([a-zA-Z_]\w*) \(',text)
    if not m:
        raise ValueError("missing operation")
    name = m[1]
    if name != 'edit' and name in re.findall(r'\w+',spec(STRONG)):
        raise ValueError("possible shadowing")
    for count in (1,2):
        holes = tuple((b,tuple(f"slot{b}{j}" for j in range(3))) for b in range(count))
        pattern = re.escape(compact(spec(holes).replace('edit(',name+'(')))
        pattern = re.sub(r'slot[01][012]',r'([vlr])',pattern)
        matched = re.fullmatch(pattern,text)
        if matched:
            return name, tuple((b,matched.groups()[3*b:3*b+3]) for b in range(count))
    raise ValueError("outside Store h-conversion fragment; defer to general search")

def generate(path,dest):
    raw = path.read_text(encoding="utf8")
    name, g = parse_store(raw)
    dest.mkdir(parents=True,exist_ok=False)
    count = 0
    for count,r in enumerate(solve(g),1):
        case = dest/str(count)
        case.mkdir()
        files = sources(r)
        files['Buffer.yuta'] = raw
        files['Write.yuta'] = files['Write.yuta'].replace('edit(',name+'(')
        for fn,s in files.items():
            (case/fn).write_text(s,encoding="utf8")
    print("Store candidates:",count)

def input_tests():
    for x,y in product(product(V,repeat=3),repeat=2):
        g = ((0,x),(1,y))
        name, goal = parse_store(spec(g).replace('edit(','transfer('))
        check(name == 'transfer' and g == goal)
        check(list(solve(goal)) == list(baseline(g)))
    rejects(lambda:parse_store(spec(STRONG).replace('erase ticket','linear ticket')))
    rejects(lambda:parse_store(spec(STRONG).replace('Denied,t','Granted,t')))
    rejects(lambda:parse_store(spec(STRONG).replace('Cells(A),v,r','Cells(A),t,r')))
    print("Store input variants 729")

def emit(root):
    for label,g in [('strong',STRONG),('weak',WEAK),('right',RIGHT)]:
        for n,r in enumerate(solve(g),1):
            d = root/label/str(n)
            d.mkdir(parents=True,exist_ok=False)
            for name,s in sources(r).items():
                (d/name).write_text(s,encoding="utf8")

def native(repo):
    """Optional independent validation against an already built yuta-next."""
    def run(tool,*args):
        result = subprocess.run([repo/'.lake/build/bin'/tool,*args],cwd=repo,
                                check=True,text=True,stdout=subprocess.PIPE)
        return result.stdout
    def tokens(s):
        return re.findall(r'\w+|[^\s\w]',s)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        emit(root)
        for label,fixture,g in [('strong','A6/Buffer',STRONG),('weak','A7/Weak',WEAK),
                                ('right',None,RIGHT)]:
            d = root/label
            s = repo/'Examples'/(fixture+'.yuta') if fixture else d/'1/Buffer.yuta'
            check(tokens(s.read_text()) == tokens(spec(g)), "spec fixture differs")
            out = root/(label+'-a7')
            run('yuta7','--probe-store',s,out)
            ours = sorted(d.iterdir())
            check(len([p for p in out.iterdir() if p.is_dir() and p.name.isdigit()]) == len(ours))
            for case in ours:
                for fn in ['Write.yuta','Guarantees.yuta']:
                    check(tokens((case/fn).read_text()) == tokens((out/case.name/fn).read_text()),
                          f"A7 source differs: {label}/{case.name}/{fn}")
                ok = run('yuta4','Store','Impl.Write','Proof.Guarantees','--',s,
                         case/'Write.yuta',case/'Guarantees.yuta')
                check('accepted Spec.Store' in ok, ok)
        print('native A7 differential and A4 verification passed')

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument('--emit',type=Path)
    parser.add_argument('--repo',type=Path)
    parser.add_argument('--spec',type=Path,help='Store file, requires --emit NEW_DIRECTORY')
    args = parser.parse_args()
    if args.spec and not args.emit:
        parser.error('--spec requires --emit')
    input_tests()
    tests()
    if args.spec:
        generate(args.spec,args.emit)
    elif args.emit:
        emit(args.emit)
    if args.repo:
        native(args.repo.resolve())
