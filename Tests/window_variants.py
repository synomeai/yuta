"""Metamorphic tests. Transform source, then check each printed certificate separately."""
import random
import re
from search import HERE, yuta


LAMP = """Spec Lamp {
  data Bulb { Dark; Lit; }
  data Heat { Cold; Warm; }
  data Lamp;
  fn new: Lamp;
  fn push(s: Lamp): Lamp;
  fn bulb(s: Lamp): Bulb;
  fn heat(s: Lamp): Heat;
  fn other(b: Bulb): Bulb { match b { Dark => Lit; Lit => Dark; } }
  law first: bulb(new) == Dark;
  law flipped(s: Lamp): bulb(push(s)) == other(bulb(s));
  law cold(s: Lamp, h: bulb(s) == Dark): heat(s) == Cold;
  law warm(s: Lamp, h: bulb(s) == Lit): heat(s) == Warm;
}"""


def reorder(text, name, order):
    """Apply the same permutation at a binder and at every nested call."""
    pat = re.compile(r'\b' + name + r'\(')
    m = pat.search(text)
    if not m:
        return text
    left = m.end()
    args = []
    depth = 0
    for i in range(left, len(text)):
        c = text[i]
        if c in ',)' and not depth:
            args.append(reorder(text[left:i].strip(), name, order))
            left = i + 1
            if c == ')':
                return text[:m.end()] + ', '.join(args[k] for k in order) + ')' + reorder(text[left:], name, order)
        depth += (c in '({') - (c in ')}')
    raise AssertionError(text)


def equality(text, ty):
    # Use an indexed family to express the very same diagonal.
    pat = r'(law \w+(?:\([^;]*?\))?: )([^;]*?) == ([^;]+);'
    def change(m):
        if ty == 'Bulb' and 'heat(' in m[0]:
            return m[0]
        return m[1] + 'Agree(' + m[2] + ', ' + m[3] + ');'
    text = re.sub(pat, change, text)
    return text.replace('  law ', f'  data Agree(a: {ty}, b: {ty}) {{ Identical(v: {ty}): Agree(v, v); }}\n  law ', 1)


def policy(flags):
    s = (HERE / 'Policy/Spec.yuta').read_text()
    if 'start' in flags:
        s = s.replace('  fn step', '  fn new: State;\n  fn step')
        s = s.rstrip()[:-1] + '  law starts: free(new) == Both;\n}'
    if 'equation' in flags:
        # Compute the allowed predicate directly from all constructor indices.
        arms = ''.join('(' + row + ') => Yes; ' for row in re.findall(r': Allowed\(([^)]+)\);', s))
        s = s.replace('  law allowed', '''  data Bit { Yes; No; }
  fn legal(o: Op, b: Free, r: Reply, a: Free): Bit {
    match (o, b, r, a) { ''' + arms + '''_ => No; }
  }
  law allowed''').replace(': Allowed(o, free(s), reply(s, o), free(after(s, o)));',
                          ': legal(o, free(s), reply(s, o), free(after(s, o))) == Yes;')
    if 'inline' in flags:
        s = s.replace('reply(s, o)', '{ let (r, t) = step(s, o); r }').replace('after(s, o)', '{ let (r, t) = step(s, o); t }')
    if 'tuple' in flags:
        s = s.replace('(Reply, State)', '(State, Reply)').replace('(r, t)', '(t, r)')
    return s


def variant(kind, text, flags, seed):
    rng = random.Random(seed)
    if kind == 'Policy' and 'swap' in flags and 'start' not in flags and 'equation' not in flags:
        flags = [*flags, 'equation']
    s = policy(flags) if kind == 'Policy' else text
    s = re.sub(r'//[^\n]*', '', s)
    s = re.sub(r':\s+', ': ', s)
    s = re.sub(r'\s*\b(law|fn|data) ', r'\n  \1 ', s)
    if 'swap' in flags:
        s = re.sub(r'(law \w+(?:\([^;]*?\))?: )([^;{}]+?) == ([^;{}]+);', r'\1\3 == \2;', s)
    if 'relation' in flags and kind != 'Policy':
        s = equality(s, {'Settings': 'Got', 'Lamp': 'Bulb'}.get(kind, 'Bit'))
    if 'inline' in flags:
        if kind == 'Lamp':
            s = s.replace('other(bulb(s))', 'match bulb(s) { Dark => Lit; Lit => Dark; }')
        if kind == 'Settings':
            for v in ['Is(v)', 'Unset']:
                s = s.replace(f'same(k, j, {v}, get(s, j))',
                              'match (k, j) { ' + ''.join(f'({k}, {k}) => {v}; ' for k in ['Theme', 'Lang', 'Sound']) + '_ => get(s, j); }')
    if 'args' in flags:
        # For unary signatures first take the product with a singleton.
        # Moving the state to the second slot now exercises a real change.
        if kind in ('Lamp', 'Random'):
            op = 'push' if kind == 'Lamp' else 'get'
            s = s.replace('  data ', '  data Unit { U; }\n  data ', 1)
            s = s.replace(op + '(', op + '(U, ').replace('fn ' + op + '(U, ', 'fn ' + op + '(u: Unit, ')
        for name, n in [('get', 2), ('set', 3), ('clear', 2), ('step', 2), ('Allowed', 4), ('Agree', 2)]:
            if kind == 'Random' and name == 'get':
                continue
            order = list(range(n))
            rng.shuffle(order)
            if order == list(range(n)):
                order.reverse()
            s = reorder(s, name, order)
    head, body = s.split('{', 1)
    parts = [p.strip() for p in re.split(r'(?m)(?=^  (?:law|data|fn) )', body.rstrip()[:-1]) if p.strip()]
    if 'duplicate' in flags:
        law = rng.choice([p for p in parts if p.startswith('law ')])
        parts.append(re.sub(r'^law \w+', 'law repeated', law))
    if 'shuffle' in flags:
        def shuffled(m):
            cs = [c.strip() for c in m[1].split(';') if c.strip()]
            rng.shuffle(cs)
            return '{ ' + '; '.join(cs) + '; }'
        parts = [re.sub(r'\{([^{}]+)\}', shuffled, p) if p.startswith('data ') else p for p in parts]
        rng.shuffle(parts)
    s = head + '{\n  ' + '\n  '.join(parts) + '\n}'
    if 'rename' in flags:
        keep = 'Spec data fn law match let index once reuse type _'.split()
        ids = {}
        def change(m):
            x = m[0]
            return x if x in keep else ids.setdefault(x, ('K' if x[0].isupper() else 'q') + str(len(ids)))
        s = re.sub(r'\b\w+\b', change, s)
    return s


def window_status(result):
    return (f'// window: {result}. In theory this class is decidable '
            '(a nonempty implementation or a contradiction). This command is not proved to reach a decision.')


def checked_output(spec):
    code, out = yuta('fill', '$0', texts=[spec])
    status = 'checked solution' if code == 0 else 'checked proof of Never'
    assert window_status(status) in out.splitlines(), (spec, out)
    if code == 0:
        assert 'Impl ' in out and 'Proof ' in out, (spec, out)
        assert yuta('$0', '$1', texts=[spec, out]) == (0, 'checked'), (spec, out)
        return 'filled', out
    assert 'law no: Never' in out and 'Spec Refutation' in out, (spec, out)
    code, msg = yuta('$0', '$1', texts=[spec, out[out.index('Spec Refutation'):]])
    assert code == 0 and msg.startswith('checked, open:'), (spec, out, msg)
    return 'Never', out


def outcome(spec):
    return checked_output(spec)[0]


def small():
    common = ['rename', 'args', 'shuffle', 'duplicate', 'swap']
    for kind, text in [('Policy', ''), ('Settings', (HERE/'Settings/Spec.yuta').read_text()), ('Lamp', LAMP)]:
        assert outcome(variant(kind, text, common + ['tuple', 'start', 'relation'], 23)) == 'filled'
        assert outcome(variant(kind, text, ['inline', 'equation'], 7)) == 'filled'
