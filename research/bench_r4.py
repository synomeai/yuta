"""Run after lake build r4bench. Writes CSV on stdout, one process per sample group."""
import csv
import os
import random
import statistics
import subprocess
import sys
from collections import defaultdict

EXE = '.lake/build/bin/r4bench'
SIZES = {
    **{kind: (128, 256, 512, 1024)
       for kind in ('nested', 'batch', 'linear', 'reverse', 'alias', 'cross', 'same', 'diff')},
    'wideSame': (32, 64, 128, 256),
    'wideDiff': (32, 64, 128, 256),
}
ENGINES = ('exact', 'elab', 'conv')

def sample(engine, kind, n):
    rd, wr = os.pipe()
    args = [EXE, engine, kind, str(n), '7']
    pid = os.posix_spawn(EXE, args, os.environ, file_actions=[(os.POSIX_SPAWN_DUP2, wr, 1)])
    os.close(wr)
    with os.fdopen(rd) as stream:
        line = stream.read().strip()
    _, status, usage = os.wait4(pid, 0)
    if status or not line:
        raise RuntimeError((args, status, line))
    fields = line.split(',')
    assert fields[:3] == args[1:4]
    rss = usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024)
    return (*map(int, fields[3:]), rss)

def main():
    matrix = [(engine, kind, n) for kind, sizes in SIZES.items() for n in sizes
              for engine in ENGINES if not (engine == 'exact' and kind in ('cross', 'diff', 'wideDiff'))]
    # Validate projections separately so this does not inflate measured RSS.
    for kind, sizes in SIZES.items():
        for n in sizes:
            expected = 'accept' if ('exact', kind, n) in matrix else 'reject'
            subprocess.run([EXE, 'compare', kind, str(n), expected], check=True)
    jobs = matrix * 3
    random.Random(4).shuffle(jobs)
    data = defaultdict(list)
    for key in jobs:
        data[key].append(sample(*key))
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['engine','case','n','input_nodes','type_nodes','output_nodes',
                  'median_ns','min_group_ns','max_group_ns','peak_rss_bytes'])
    for key in matrix:
        samples = data[key]
        assert len(set(x[:3] for x in samples)) == 1
        times = [x[3] for x in samples]
        out.writerow([*key,*samples[0][:3],statistics.median(times),min(times),max(times),
                      max(x[4] for x in samples)])

if __name__ == '__main__':
    main()
