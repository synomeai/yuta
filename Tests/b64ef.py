"""Replay the same public contract against linear, well-typed mutations."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
ring = root / 'Examples/B63/Ring.yuta'
base = root / 'Examples/B64D'
spec, layout = base / 'FIFO.yuta', base / 'Layout.yuta'
cli = root / '.lake/build/bin/yuta-old'


def check(*args, error=None):
    p = run(args, cwd=root, text=True, capture_output=True, timeout=90)
    if error:
        assert p.returncode != 0 and error in p.stderr + p.stdout, p
    else:
        assert p.returncode == 0, p
    return p.stdout


with TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    for name in ('Initial', 'Order'):
        law = root / f'Examples/B64/{name}.yuta'
        result = check(cli, 'induct', '--auto', law, ring)
        cert = tmp / 'Generated.yuta'
        cert.write_text(result)
        assert 'verified' in check(cli, 'induct', law, ring, cert)

    args = ['lake', 'env', 'lean', '-DwarningAsError=true', '--run', base / 'Verify.lean']
    assert '20 symbolic' in check(*args, ring, spec, layout)
    changes = [
        (ring, 'i,S(j),b,S(e),q,w,h', 'i,j,b,S(e),q,w,h', 'automatic replay failed'),
        (ring, 'First(Snoc(t,x),y)', 'First(Snoc(t,y),x)', 'automatic replay failed'),
        (ring, 'Refused(h,x)', 'Read(h,x)', 'observation'),
        (ring, 'Empty,w,Miss(h)', 'Empty,w,Saved(h)', 'observation'),
        (ring, 'w,t,Read(h,x)', 't,w,Read(h,x)', 'layout'),
        (ring, 'Live(s) => Live(s);', 'Live(s) => Invalid(s);', 'finish'),
        (ring, 'Seed(n) => Seed(More(n));', 'Seed(n) => Seed(n);', 'grow'),
        (ring, 'Live(s) => Invalid(s);', 'Live(s) => Live(s);', 'late grow'),
        (spec, 'cat(xs,word(x))', 'cat(word(x),xs)', 'observation'),
        (spec, 'Model(word,Nil)', 'Model(word,Miss(Nil))', 'observation'),
        (layout, 'cat(q,w)', 'cat(w,q)', 'unsupported layout'),
    ]
    for path, old, new, reason in changes:
        bad = tmp / path.name
        assert old in path.read_text()
        bad.write_text(path.read_text().replace(old, new))
        if path == ring:
            check(cli, 'check', bad)
        check(*args, *(bad if x == path else x for x in (ring, spec, layout)), error=reason)
    print('B6.4d–f: 40 symbolic transitions, script equations, 11 rejected edits')
