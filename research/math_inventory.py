"""Compare two git trees. Text matches are candidates for review, never proof equivalence."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess
from collections import Counter, defaultdict


def git(*args):
    return subprocess.check_output(['git', *args])


def files(revision):
    for entry in git('ls-tree', '-rz', revision).split(b'\0'):
        if entry:
            info, path = entry.decode().split('\t', 1)
            if path.endswith('.lean'):
                yield path, info.split()[-1]


# Retain line numbers through nested Lean comments. Ignore declaration-like
# lines in strings. This is a source index, not a parser for generated names.
token = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"')
decl = re.compile(r"^[ \t]*(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*(theorem|lemma|def|abbrev|axiom|structure|class|instance|inductive|opaque|example|#guard_msgs|#guard)\b(?:[ \t]+([^\s({:\[⦃]+))?", re.M)


def index(src):
    depth = 0
    code = []
    for line in src.splitlines():
        pos = 0
        parts = []
        while True:
            m = (block if depth else token).search(line, pos)
            if not m:
                if not depth:
                    parts.append(line[pos:])
                break
            if not depth:
                parts.append(line[pos:m.start()])
            key = m.group()
            if key == '/-':
                depth += 1
            elif key == '-/' and depth:
                depth -= 1
                parts.append(' ')
            elif not depth and key.startswith('"'):
                parts.append('""')
            pos = m.end()
        code.append(''.join(parts))
    lines = src.splitlines()
    matches = list(decl.finditer('\n'.join(code)))
    starts = [m.string.count('\n', 0, m.start()) for m in matches] + [len(lines)]
    for i, m in enumerate(matches):
        kind, name = m.groups()
        if kind in ('example', '#guard_msgs', '#guard'):
            name = ''
        # Raw source up to the next declaration. Section boundaries and
        # adjacent comments may cause misses. Never infer theorem equality.
        section = '\n'.join(lines[starts[i]:starts[i+1]]).strip()
        digest = hashlib.sha256(section.encode()).hexdigest()
        yield kind, name or '', starts[i] + 1, digest


block = re.compile(r'/-|-/')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('left')
    parser.add_argument('right')
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    revs = [git('rev-parse', '--verify', r+'^{commit}').decode().strip()
            for r in (args.left, args.right)]
    trees = [dict(files(r)) for r in revs]
    paths = [defaultdict(list), defaultdict(list)]
    for i, tree in enumerate(trees):
        for path, sha in tree.items():
            paths[i][sha].append(path)
    cache = {}
    with subprocess.Popen(['git', 'cat-file', '--batch'], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for sha in set(paths[0]) | set(paths[1]):
            proc.stdin.write((sha+'\n').encode())
            proc.stdin.flush()
            length = int(proc.stdout.readline().split()[-1])
            src = proc.stdout.read(length).decode()
            assert proc.stdout.read(1) == b'\n'
            cache[sha] = list(index(src))
        proc.stdin.close()
    sections = [defaultdict(list), defaultdict(list)]
    for i, tree in enumerate(trees):
        for path, sha in sorted(tree.items()):
            for kind, name, line, digest in cache[sha]:
                sections[i][digest].append(f'{path}:{line}')
    with (args.output / 'files.tsv').open('w', encoding='utf8') as fs, (
            args.output / 'declarations.tsv').open('w', encoding='utf8') as ds:
        fw, dw = (csv.writer(f, delimiter='\t', lineterminator='\n') for f in (fs, ds))
        fw.writerow(['commit','path','blob','status','identical_paths_other_tree','entries'])
        dw.writerow(['commit','path','line','kind','source_name','file_status','same_source_block_elsewhere'])
        for i, tree in enumerate(trees):
            totals = Counter()
            for path, sha in sorted(tree.items()):
                other = trees[1-i].get(path)
                matches = paths[1-i].get(sha, [])
                status = ('same' if other == sha else 'relocated' if matches
                          else 'changed' if other else 'unmatched')
                totals[status] += 1
                fw.writerow([revs[i], path, sha, status, '|'.join(matches), len(cache[sha])])
                for kind, name, line, digest in cache[sha]:
                    dw.writerow([revs[i], path, line, kind, name, status,
                                 '|'.join(sections[1-i][digest]) if not matches else ''])
            print(revs[i], len(tree), dict(totals))


if __name__ == '__main__':
    main()
