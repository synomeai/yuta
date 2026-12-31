"""Index the working tree, including untracked experiments. Run from the repo root."""
import argparse
import csv
import json
import re
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from pathlib import Path

from math_inventory import index

# Modules built under short names by the research check scripts.
SHORT = dict(Ownership='research.Ownership', Storage='research.Optimization.Storage',
             Routing='research.LinearMemory.Routing', Regions='research.LinearMemory.Regions',
             AuthorityCore='research.AutoRegion.AuthorityCore')
GENERATED = dict(GoodWitness='check-static-release.sh', TicketRoute='check-ticket-context.sh',
                 WalkWith='check.sh')


def table(path, header, rows):
    with path.open('w', newline='', encoding='utf-8') as out:
        writer = csv.writer(out, delimiter='\t', lineterminator='\n')
        writer.writerow(header.split())
        writer.writerows(rows)


def references(files, lib, covered):
    # Editor references are source uses, not a kernel axiom or proof dependency audit.
    for mod, path in files.items():
        info = lib / path.with_suffix('.ilean')
        if not info.exists() or info.stat().st_mtime_ns < path.stat().st_mtime_ns:
            continue
        data = json.loads(info.read_text())
        if data['module'] != mod:
            continue
        covered.add(mod)
        refs = iter(data['references'])
        for key, entry in zip(refs, refs):
            if len(key) != 3 or key[0] != 0 or key[1] not in files:
                continue
            for use in entry['usages']:
                yield mod, use[0], use[4] if len(use) > 4 else '', key[1], key[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--lib', type=Path, default=Path('.lake/build/lib/lean'))
    args = parser.parse_args()
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    files = {'.'.join(p.with_suffix('').parts): p for p in sorted(Path('.').rglob('*.lean'))
             if not {'.git', '.lake'}.intersection(p.parts)}
    by_name = defaultdict(list)
    for mod, path in files.items():
        by_name[path.stem].append(mod)
    deps = {mod: set() for mod in files}
    edges, decls, lines = [], [], {}
    for mod, path in files.items():
        src = path.read_text()
        lines[mod] = len(src.splitlines())
        for k, n, line, digest in index(src):
            decls.append((mod, line, k, n, digest))
        for name in re.findall(r'^(?:public )?import\s+([\w.]+)', src, re.M):
            target, kind = name, 'project'
            if name.split('.')[0] in ('Lean', 'Std', 'Init', 'Lake'):
                kind = 'library'
            elif name not in files:
                sibling = mod.rpartition('.')[0] + '.' + name
                if sibling in files:
                    target, kind = sibling, 'sibling'
                elif name in SHORT and SHORT[name] in files:
                    target, kind = SHORT[name], 'script'
                elif name in GENERATED and mod.startswith('research.ExecutionCommon.'):
                    target, kind = 'research/ExecutionCommon/' + GENERATED[name], 'generated'
                elif len(by_name[name]) == 1:
                    target, kind = by_name[name][0], 'candidate'
                else:
                    kind = 'unresolved'
            edges.append((mod, name, target, kind))
            if kind in ('project', 'sibling', 'script'):
                deps[mod].add(target)
    order = list(TopologicalSorter(deps).static_order())
    depth, ancestors = {}, {}
    for m in order:
        depth[m] = max((depth[d] + 1 for d in deps[m]), default=0)
        ancestors[m] = deps[m].union(*(ancestors[d] for d in deps[m]))
    used = Counter(d for ds in ancestors.values() for d in ds)
    cli = 'Yuta.Surface.Main'
    counts = Counter(d[0] for d in decls)
    duplicates = Counter(h for _, _, _, n, h in decls if n)
    covered = set()
    table(out/'references.tsv', 'module line caller target_module target', references(files, args.lib, covered))
    table(out/'modules.tsv', 'module path lines declarations level imports ancestors dependents cli ilean',
          ((m, files[m], lines[m], counts[m], depth[m], len(deps[m]), len(ancestors[m]), used[m],
            int(m == cli or m in ancestors[cli]), int(m in covered)) for m in sorted(files, key=depth.get)))
    table(out/'imports.tsv', 'module import target resolution', edges)
    table(out/'declarations.tsv', 'module line kind source_name sha256', decls)
    table(out/'duplicates.tsv', 'module line kind source_name sha256',
          sorted((d for d in decls if d[3] and duplicates[d[4]] > 1), key=lambda d: d[4]))
    print(len(covered), 'editor indexes')
    print(len(files), 'modules', sum(lines.values()), 'lines', Counter(d[2] for d in decls))
    print(Counter(e[3] for e in edges), sum(n > 1 for n in duplicates.values()), 'repeated blocks')


if __name__ == '__main__':
    main()
