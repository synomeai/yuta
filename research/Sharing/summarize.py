"""Format the JSON lines from bench.py as a Markdown table."""
from collections import defaultdict
import json
from pathlib import Path
from statistics import median
import sys

def load(path):
    rows = defaultdict(lambda: defaultdict(list))
    with Path(path).open() as f:
        for line in f:
            _, args, _, mode, *result = json.loads(line)
            rows[tuple(args)][mode].append(result)
    return rows

def stats(runs):
    times = [r[1] for r in runs if isinstance(r[0], int)]
    reasons = sorted(set(r[0] for r in runs if isinstance(r[0], str)))
    rss = median(r[2] for r in runs) / (1 << 20)
    if reasons:
        return '/'.join(reasons), rss
    return median(times), rss

def label(args):
    parts = [arg.removeprefix('Examples/').removeprefix('.work/research/Slow/')
             .removeprefix('.work/').removesuffix('.yuta') for arg in args]
    if parts[0] == 'exchange':
        return 'Queue/Move (exchange)'
    if parts[0] == 'Word/Word':
        return parts[-1]
    return ' '.join([parts[0]] + [p.split('/')[-1] for p in parts[1:]])

def format_row(name, pair):
    (a, x), (b, y) = pair
    ratio = f'{b/a:.3f}' if isinstance(a,float) and isinstance(b,float) and a else '—'
    seconds = lambda s: f'{s:.4f}' if isinstance(s,float) else s
    return f'| {name} | {seconds(a)} | {x:.1f} | {seconds(b)} | {y:.1f} | {ratio} |'

def table(rows):
    yield '| 入力 | main 秒 | main MiB | 変更後 秒 | 変更後 MiB | 時間比 |'
    yield '|---|---:|---:|---:|---:|---:|'
    total = []
    for args, group in rows.items():
        assert all(group[m] for m in 'ms'), args
        results = {(r[0],r[4],r[5]) for runs in group.values()
                   for r in runs if isinstance(r[0], int)}
        assert len(results) <= 1, args
        pair = [stats(group[m]) for m in 'ms']
        yield format_row(label(args), pair)
        total.append(pair)
    if all(isinstance(t,float) for pair in total for t,_ in pair):
        yield format_row('合計／最大', [(sum(t for t,_ in col),max(x for _,x in col))
                                       for col in zip(*total)])

if __name__ == '__main__':
    for path in sys.argv[1:]:
        print(*table(load(path)), sep='\n')
