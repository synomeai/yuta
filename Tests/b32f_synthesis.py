"""Infer state and helper candidates from residuals, then replay with Lean."""
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'research/FoundState.lean'


def words(alphabet, n):
    return [w for k in range(n+1) for w in product(alphabet, repeat=k)]


def log(*args):
    print(*args, file=sys.stderr)


def signature(ask, inputs, qs):
    # Equality of all answers, not equality of the input representation.
    return {x:tuple(ask(x,q) for q in qs) for x in inputs}


def partition(values):
    ids = {}
    return tuple(ids.setdefault(v,len(ids)) for v in values)


def costs(ask, dim, bound, n):
    # Test a saturated monotone threshold profile before fitting updates.
    # k=0 distinguishes zero from a positive cost.
    rows = {}
    for w in words((0,1),n):
        row = []
        for j in range(dim):
            col = [ask(w,j,k) for k in range(n*bound+1)]
            if not any(col) or col != sorted(col):
                return None
            row.append(col.index(True))
        rows[w] = tuple(row)
    if rows[()] != (0,)*dim:
        return None
    weights = [rows[(x,)] for x in (0,1)]
    if any(max(row)>bound for row in weights):
        return None
    if not all(tuple(sum(weights[x][j] for x in w) for j in range(dim))==v
               for w,v in rows.items()):
        return None
    return weights


def carrier(fit):
    # Shared rule for all numerical probes, including redundant columns:
    # recover a primitive direction when their two singleton vectors
    # are proportional, otherwise keep two independent coordinates.
    from math import gcd
    if fit is None:
        return None
    u,v = fit
    nonzero = next(((a,b) for a,b in zip(u,v) if a or b),None)
    if nonzero is None:
        return 'Unit'
    a,b = nonzero
    g = gcd(a,b)
    if all(a*y == b*x for x,y in zip(u,v)):
        return ('Nat',a//g,b//g)
    return 'Nat × Nat'


def nat_expr(pair):
    a,b = pair
    return str(a) if a==b else f'(if x then {b} else {a})'


def threshold(name,ask,public):
    fit = costs(ask,1,3,5)
    assert carrier(fit)[0]=='Nat'
    weight = nat_expr([x[0] for x in fit])
    log(name,fit)
    return f"""
def {name} : List Bool → Nat
  | [] => 0
  | x::xs => {name} xs + {weight}

theorem {name}Spec (xs : List Bool) (k : Nat) :
    {name} xs ≤ k ↔ {public} := by
  have eq : {name} xs = {public.split(' ≤')[0]} := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [{name},ih] <;> omega
  rw [eq]

theorem {name}Exact : Exact (fun xs k => {public}) {name} := by
  intro x y
  simpa only [{name}Spec] using (thresholds {name} x y)
""".replace('x::xs => '+name,('_::xs => ' if fit[0]==fit[1] else 'x::xs => ')+name)


def infer_counts():
    # Two probes, one for each independent budget. A scalar additive
    # encoding collapses two pure histories of different colours.
    ask = lambda w,j,k: w.count(j)<=k
    fit = costs(ask,2,3,4)
    assert carrier(fit)=='Nat × Nat'
    assert carrier(costs(lambda w,j,k: (j+1)*len(w)<=k,2,3,4))==('Nat',1,1)
    assert carrier(costs(lambda w,j,k: True,2,3,4))=='Unit'
    assert all(len(set(a*i+b*j for i,j in product(range(4), repeat=2)))<16
               for a,b in product(range(4), repeat=2))
    log('budget pair',fit)
    a,b = [nat_expr(row) for row in zip(*fit)]
    return f"""
def budgets : List Bool → Nat × Nat
  | [] => (0,0)
  | x::xs => let (l,r) := budgets xs; (l + {a}, r + {b})

theorem budgetLaw (xs : List Bool) :
    budgets xs = (xs.count false,xs.count true) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [budgets,ih]

theorem budgetExact : Exact
    (fun (xs : List Bool) (q : Bool × Nat) => xs.count q.1 ≤ q.2) budgets := by
  intro x y
  rw [budgetLaw,budgetLaw,Prod.mk.injEq]
  constructor
  · rintro ⟨l,r⟩ ⟨b,k⟩; cases b <;> simp [l,r]
  · intro h
    exact ⟨(thresholds (List.count false) x y).mpr (fun k => h (false,k)),
      (thresholds (List.count true) x y).mpr (fun k => h (true,k))⟩
"""


def infer_path():
    # Probe the unique accepting continuation. Do not tell the learner
    # which inputs share a constructor or which end grows.
    alphabet = (0,1,2)
    qs = words((0,1),4)
    inputs = words(alphabet,4)
    sig = signature(lambda w,q: tuple(int(x==2) for x in w[::-1])==q, inputs, qs)
    assert all(sum(row)==1 for row in sig.values())
    key = {w:qs[row.index(True)] for w,row in sig.items()}
    labels = partition(sig[(i,)] for i in alphabet)
    widths = [len(set(sig[x] for x in inputs if len(x)==k)) for k in range(5)]
    assert key[()] == ()
    choices = []
    for front in (False,True):
        if all(key[w] == ((labels[w[-1]],)+key[w[:-1]] if front else
                          key[w[:-1]]+(labels[w[-1]],)) for w in inputs if w):
            choices.append(front)
    assert choices == [True]
    log('path classes, constructor tags, prepend',widths,labels,choices)
    tags = sorted(set(labels))
    # Emit one recursive constructor per retained class. Lean checks
    # the recovered representation against the source, not the samples.
    decl = ''.join(f'  | c{i} (rest : History)\n' for i in tags)
    enc = ''.join(f'  | .s{i},s => .c{j} s\n' for i,j in enumerate(labels))
    dec = ''.join(f'  | .c{i} s => {str(bool(i)).lower()} :: decode s\n' for i in tags)
    return f"""
inductive Token where | s0 | s1 | s2
inductive History where
  | stop
{decl}
def push : Token → History → History
{enc}
def decode : History → List Bool
  | .stop => []
{dec}
def colour : Token → Bool
  | .s2 => true
  | _ => false

def compact (xs : List Token) := xs.foldl (fun s x => push x s) History.stop

theorem historyLaw (xs : List Token) (s : History) :
    decode (xs.foldl (fun t x => push x t) s) = (xs.map colour).reverse ++ decode s := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih]; cases x <;> simp [colour,push,decode]

theorem decodeInj : Function.Injective decode := by
  intro a b e
  induction a generalizing b <;> cases b <;> simp [decode] at * <;> grind

theorem historyExact : Exact (fun xs q => (xs.map colour).reverse = q) compact := by
  intro x y
  rw [← decodeInj.eq_iff]
  simp only [compact,historyLaw,decode,List.append_nil]
  exact kernel (fun xs => (xs.map colour).reverse) id (fun _ => ⟨_,rfl⟩) x y
"""


def indices():
    # A finite profile cannot establish an inductive law.
    late = lambda w,j,k: len(w)+int(len(w)>5)<=k
    assert costs(late,1,3,5)==[(1,),(1,)]
    assert costs(late,1,3,6) is None
    assert costs(lambda w,j,k: k%2==0,1,3,3) is None
    return ('import research.Residual\n\n-- Generated by Tests/b32f_synthesis.py\n'
        'namespace FoundState\nopen Residual\n'
        +threshold('depth',lambda w,j,k: not w[k:], 'xs.length ≤ k')
        +threshold('credit',lambda w,j,k: w.count(0)+3*w.count(1)<=k,
                   'xs.count false + 3 * xs.count true ≤ k')
        +infer_counts()+infer_path())

def common(outputs):
    out = []
    for xs in zip(*outputs):
        if len(set(xs)) != 1:
            break
        out.append(xs[0])
    return tuple(out)


def online(goal):
    # Strip only irrevocable output. The residual after prefix w is a
    # function of every possible suffix. Unit state is attempted first.
    tails = words((0,1),3)
    prefixes = words((0,1),5)
    residual = {}
    emits = {}
    for w in prefixes:
        outputs = [goal(w+s) for s in tails]
        emits[w] = common(outputs)
        residual[w] = tuple(v[len(emits[w]):] for v in outputs)
    if len(set(residual.values())) == 1 and all(emits[w]==w for w in prefixes):
        return 'emit',None
    if any(emits.values()):
        return 'unresolved',None
    # Empty suffix yields a candidate carrier without assuming it suffices.
    state = {w:r[0] for w,r in residual.items()}
    if len(set(state.values())) != len(set(residual.values())) or state[()] != ():
        return 'unresolved',None
    # Infer a local update and a continuation expression independently.
    for front in (True,False):
        if not all(state[w] == ((w[-1],)+state[w[:-1]] if front else
                              state[w[:-1]]+(w[-1],)) for w in prefixes if w):
            continue
        for first in (True,False):
            if all(tuple((state[w]+goal(t) if first else goal(t)+state[w])
                         for t in tails)==r for w,r in residual.items()):
                return 'carry',(front,first)
    return 'unresolved',None


def helper(goal):
    # Parent: H(goal(t),x) = goal(x::t). Stop on contradictory examples.
    rows = {}
    for t,x in product(words((0,1),5),(0,1)):
        k = (goal(t),x)
        if rows.setdefault(k,goal((x,)+t)) != goal((x,)+t):
            return 'inconsistent',None
    if all((x,)+ys==out for (ys,x),out in rows.items()):
        return 'cons',None
    # Try a structurally recursive operation on the opaque child result.
    # Infer which variable goes to the head and which is forwarded.
    if not all(rows[(),x]==(x,) for x in (0,1)):
        return 'unresolved',None
    for forward_head in (False,True):
        if all(out==((ys[0],)+rows.get((ys[1:],x),()) if forward_head else
                     (x,)+rows.get((ys[1:],ys[0]),()))
               for (ys,x),out in rows.items() if ys):
            return 'helper',forward_head
    return 'unresolved',None


def learn_table(goal):
    # Grow the observer tuple when a parent cannot be computed from a child.
    rows = words((0,1),5)
    probes = [()]
    def view(w):
        return tuple(goal(p+w) for p in probes)
    while True:
        by = {}
        fail = None
        for w in rows:
            other = by.setdefault(view(w),w)
            for x in (0,1):
                for p in probes:
                    ctx = p+(x,)
                    if goal(ctx+w)!=goal(ctx+other):
                        fail = ctx
                        break
                if fail is not None:
                    break
            if fail is not None:
                break
        if fail is None:
            break
        probes.append(fail)
    ids = list(by)
    table = {(x,i):ids.index(view((x,)+w)) for i,w in enumerate(by.values()) for x in (0,1)}
    log('probe contexts, states',probes,len(ids))
    return ids,table,probes,list(by.values())


def machine():
    ids,table,probes,reps = learn_table(lambda w:w[1:2])
    assert len(ids)==7 and len(probes)==2
    assert len(learn_table(lambda w:w[:1])[0])==3
    assert len(learn_table(lambda w:w[2:3])[0])==15
    # In the second-position example, evaluating the extra probe on a
    # child gives its first element, independently of the prepended bit.
    witnesses = '\n'.join('  · exact ⟨['+','.join(str(bool(x)).lower() for x in w)+'],rfl⟩' for w in reps)
    con = ' | '.join('q'+str(i) for i in range(len(ids)))
    cases = ''.join(f'  | {str(bool(x)).lower()}, .q{i} => .q{j}\n'
                    for (x,i),j in table.items())
    def result(t):
        return 'none' if not t else 'some '+str(bool(t[0])).lower()
    read = ''.join(f'  | .q{i} => ({result(a)}, {result(b)})\n'
                   for i,(a,b) in enumerate(ids))
    return f"""
inductive Summary where
  | {con}

def step : Bool → Summary → Summary
{cases}
def view : Summary → Option Bool × Option Bool
{read}
def scan (xs : List Bool) := xs.foldr step Summary.q0

theorem scanLaw (xs : List Bool) :
    view (scan xs) = (xs[1]?, xs[0]?) := by
  have law (x : Bool) (s : Summary) :
      view (step x s) = ((view s).2, some x) := by
    cases s <;> cases x <;> rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change view (step x (scan xs)) = _
    rw [law,ih]; rfl

theorem unique : Function.Injective view := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem forced {{S : Type}} (z : S) (next : Bool → S → S) (read : S → Option Bool)
    (ok : ∀ xs : List Bool, read (xs.foldr next z) = xs[1]?)
    (xs ys : List Bool) (eq : xs.foldr next z = ys.foldr next z) :
    scan xs = scan ys := by
  have one : xs[1]? = ys[1]? := by rw [← ok,← ok,eq]
  have two : xs[0]? = ys[0]? := by
    change (false::xs)[1]? = (false::ys)[1]?
    rw [← ok,← ok,List.foldr_cons,List.foldr_cons,eq]
  apply unique
  rw [scanLaw,scanLaw,one,two]

theorem reachable : Function.Surjective scan := by
  intro s
  cases s
{witnesses}

theorem noOutputOnly :
    ¬ ∃ op : Bool → Option Bool → Option Bool,
      ∀ (x : Bool) (xs : List Bool), op x xs[1]? = (x::xs)[1]? := by
  rintro ⟨op,h⟩
  have eq : op false none = none := h false []
  have bad : op false none = some true := h false [true]
  rw [eq] at bad; contradiction

"""


def component():
    ids,table,_,_ = learn_table(lambda w:w[1:2])
    bits = ['Low','High']
    labels = ['Q'+str(i) for i in range(len(ids))]
    target = ['Empty' if not a else bits[a[0]]+'Out' for a,_ in ids]
    src = ['Spec Summary {','  inductive Bit { Low; High; }',
           '  inductive State { '+'; '.join(labels)+'; }',
           '  inductive Input { Add(Bit, State); }',
           '  inductive Answer { Empty; LowOut; HighOut; }',
           '  fn reuse step(linear p: Input): State;',
           '  fn reuse finish(linear s: State): Answer;']
    tests = []
    for (x,i),j in table.items():
        arg = f'Add({bits[x]}, {labels[i]})'
        src.append(f'  law row{i}{x} : step({arg}) = {labels[j]};')
        tests.append(('step',arg,labels[j]))
    for i,y in enumerate(target):
        src.append(f'  law out{i} : finish({labels[i]}) = {y};')
        tests.append(('finish',labels[i],y))
    return '\n'.join(src+['}','']),tests


def verify_component():
    spec,tests = component()
    folder = ROOT/'Examples/B32/Inferred'
    binary = ROOT/'.lake/build/bin'
    assert spec==(folder/'Spec.yuta').read_text()
    with TemporaryDirectory() as tmp:
        generated = Path(tmp)/'generated'
        subprocess.run([binary/'yuta-gen',folder/'Spec.yuta',generated],check=True)
        for name in ['Impl.yuta','Proof.yuta']:
            assert (folder/name).read_bytes()==(generated/name).read_bytes()
        cmd = [binary/'yuta-old','verify',folder/'Spec.yuta',generated/'Impl.yuta',generated/'Proof.yuta']
        for fn,arg,expected in tests:
            actual = subprocess.check_output([*cmd,fn,arg],text=True).strip()
            assert actual==expected,(fn,arg,expected,actual)
        bad = (generated/'Impl.yuta').read_text().replace('Add(Low, Q0) => Q1','Add(Low, Q0) => Q2')
        (generated/'Impl.yuta').write_text(bad)
        failed = subprocess.run(cmd,capture_output=True,text=True)
        assert failed.returncode==1,failed
        log('checked',len(tests),'cases; changed provider rejected:',failed.stderr.strip())


def synthesize():
    ident = lambda w:w
    rev = lambda w:w[::-1]
    # Losing the tail length makes 'second symbol' impossible from
    # (child's answer, head) alone. Do not invent a helper in that case.
    second = lambda w:w[1:2]
    assert helper(second)==('inconsistent',None)
    assert online(second)==('unresolved',None)
    assert online(ident)==('emit',None) and helper(ident)==('cons',None)
    mode,update = online(rev)
    kind,forward = helper(rev)
    assert mode=='carry' and kind=='helper'
    log('copy: emit / cons; reverse:',mode,update,kind,forward)
    front,first = update
    step = 'x::acc' if front else 'acc ++ [x]'
    rhs = 'acc ++ xs.reverse' if first else 'xs.reverse ++ acc'
    op = 'y :: extend ys x' if forward else 'x :: extend ys y'
    return f"""
-- Incremental output: copy immediately. Reverse: introduce a carrier.
theorem copy {{A : Type}} : Realizes (immediate (A := A)) id := immediateCopy

def worker {{A : Type}} : List A → List A → List A
  | [],acc => acc
  | x::xs,acc => worker xs ({step})

theorem workerLaw {{A : Type}} (xs acc : List A) :
    worker xs acc = {rhs} := by
  induction xs generalizing acc with
  | nil => simp [worker]
  | cons x xs ih => simp [worker,ih,List.append_assoc]

-- Each transfer preserves the multiset of live resource identities.
theorem move {{A : Type}} (x : A) (xs acc : List A) :
    ((x::xs) ++ acc).Perm (xs ++ (x::acc)) := by
  exact List.perm_middle.symm

theorem inventory {{A : Type}} (xs acc : List A) :
    (worker xs acc).Perm (xs ++ acc) := by
  rw [workerLaw]
  exact (List.reverse_perm xs).append_right _

theorem fromEmpty {{A : Type}} (xs : List A) : worker xs [] = xs.reverse := by
  simp [workerLaw]

-- Alternative when the parent only receives a recursive child result.
def extend {{A : Type}} : List A → A → List A
  | [],x => [x]
  | y::ys,x => {op}

theorem extendLaw {{A : Type}} : Extends (extend (A := A)) := by
  rw [helperIff]
  intro ys x
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [extend,ih]

theorem replaceProvider {{A : Type}} (xs : List A) :
    client extend xs = client (fun ys x => ys ++ [x]) xs := by
  rw [correct _ extendLaw,correct _ ((helperIff _).mpr (fun _ _ => rfl))]

theorem exchange {{A : Type}} (xs : List A) : client extend xs = worker xs [] := by
  rw [correct _ extendLaw,fromEmpty]

theorem eraseAfterExchange {{A B : Type}} (erase : A → B) (xs : List A) :
    (client extend xs).map erase = worker (xs.map erase) [] := by
  rw [eraseCommutes extendLaw extendLaw,exchange]

end FoundState
"""


if __name__ == '__main__':
    text = indices()+machine()+synthesize()
    if sys.argv[1:] == ['--component']:
        print(component()[0],end='')
    elif sys.argv[1:] == ['--emit']:
        print(text,end='')
    else:
        verify_component()
        assert OUT.read_text() == text
        def check(src):
            return subprocess.run(['lake','env','lean','-DwarningAsError=true','--stdin'],
                                  input=src,text=True,cwd=ROOT,capture_output=True)
        valid = check(text)
        assert valid.returncode==0,valid.stdout
        # Proof-driven falsification, including a fit that passed every
        # inference sample but breaks just beyond the observed horizon.
        for old,new in [('xs.length ≤ k','xs.length + (if xs.length > 5 then 1 else 0) ≤ k'),
                        ('y :: extend ys x','x :: extend ys y'),
                        ('.s1,s => .c0 s','.s1,s => .c1 s')]:
            assert old in text
            result = check(text.replace(old,new))
            assert result.returncode and 'error:' in result.stdout, result.stdout
            assert 'unknown identifier' not in result.stdout.lower()
            log('rejected',old,result.stdout.splitlines()[0])
