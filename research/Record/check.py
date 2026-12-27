"""Recheck the closed programs, one at a time. No host, smoke tests or `yuta run`."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

sys.dont_write_bytecode = True
from reject import HERE, EX, CASES, candidate

YUTA = EX.parent / '.lake/build/bin/yuta'
BASE = ['Word/Word.yuta', 'Word/Bytes.yuta', 'Outside/System.yuta',
        'Outside/World.yuta']
COPY = 'Copy/Wanted.yuta'
CAREFUL = 'Outside/Careful.yuta'
FLOW = HERE / 'Flow.yuta'
IDENTITY = HERE / 'CopyFlow.yuta'


def check(label, *files, refused=None):
    start = monotonic()
    if CAREFUL in files:
        files = ("Outside/Tool.yuta", *files)
    try:
        result = subprocess.run(
            [YUTA, *BASE, *files], cwd=EX, text=True, capture_output=True,
            env=dict(os.environ, LEAN_NUM_THREADS='2'), timeout=60)
    except subprocess.TimeoutExpired:
        sys.exit(f'{label} exceeded 60 seconds')
    if refused:
        if result.returncode != 1 or refused not in result.stderr:
            sys.exit(f'{label} was not refused\n{result.stdout}{result.stderr}')
        print(f'{label:20} refused  {monotonic()-start:.2f}s', flush=True)
        return
    if result.returncode or result.stdout.strip() != 'checked':
        sys.exit(f'{label} failed\n{result.stdout}{result.stderr}')
    print(f'{label:20} checked  {monotonic()-start:.2f}s', flush=True)


if __name__ == '__main__':
    with TemporaryDirectory(dir=HERE) as folder:
        for case in CASES:
            path = Path(folder) / (case + '.yuta')
            path.write_text(candidate(case))
            check(case, COPY, path)
    check('World', HERE / 'Limits.yuta')
    check('Repeat', COPY, CAREFUL, HERE / 'Repeat.yuta')
    # Equal numbers would keep every other law, so `Promises` asks for `apart`.
    check('Ambiguous codes', HERE / 'Collision.yuta', CAREFUL, FLOW, IDENTITY, refused='apart')
    check('0 Promises + Copy', COPY, CAREFUL, 'Copy/Copy.yuta', 'Copy/Safe.yuta', HERE / 'Necessary.yuta')
    check('4 Strict', COPY, HERE / 'FromStrict.yuta', CAREFUL, HERE / 'StrictCopy.yuta')
    check('1 Flow', COPY, CAREFUL, FLOW, IDENTITY)
    check('2 wc', 'Tool/Decimal.yuta', HERE / 'Digits.yuta', 'Count/Count.yuta',
          HERE / 'WcWanted.yuta', CAREFUL, FLOW, HERE / 'WcFlow.yuta')
    check('3 grep', HERE / 'GrepWanted.yuta', CAREFUL, FLOW, HERE / 'GrepFlow.yuta')
