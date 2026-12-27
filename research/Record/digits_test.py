"""Compare the original decimal code and the reader in Spec Digits with Python."""
import random
from tempfile import TemporaryDirectory
from pathlib import Path
import sys
sys.dont_write_bytecode = True
from bounded import HERE, WORK, run


def term(bs):
    s = 'End'
    for b in reversed(bs):
        s = f'More({b}, {s})'
    return s


def test():
    rng = random.Random(20261227)
    top = 2**64 - 1
    points = [0, top, top // 10] + [10**k for k in range(20)] + [2**k for k in range(65)]
    xs = {p + i for p in points for i in range(-2, 3) if 0 <= p+i <= top}
    xs.update(rng.getrandbits(64) for _ in range(512))
    bad = [b'', b'00', b'01', b'0001', b'1 ', b' 1', b'+1', b'-1', b'1.0', b'1\n',
           b'0x10', b'1\x002', b'\xff', b'/', b':', b'9'*32]
    bad.extend(str(top + i).encode() for i in range(1, 17))
    bad.extend(str(2**64 + rng.getrandbits(80)).encode() for _ in range(64))
    bad.extend(b'0'+str(x).encode() for x in sorted(xs)[:32])
    calls, expected = [], []
    for x in sorted(xs):
        end = rng.randbytes(rng.randrange(0, 9))
        text = str(x).encode()
        calls.append(f'Print({x}, {term(end)})')
        expected.append(f'Printed({term(text)}, {term(text+end)}, {term(text+end)}, Is({x}))')
    for bs in bad:
        calls.append(f'Parse({term(bs)})')
        expected.append('Parsed(Not)')
    src = (HERE/'DigitsSaid.yuta').read_text()
    code = src[src.index('Spec Digits'):src.index('  fn show(')].replace('Spec Digits', 'Library Reader') + '}'
    code += '''
Library Probe {
  use Word; use Bytes; use Reader; use Decimal;
  data Input { Print(U64, Bytes); Parse(Bytes); }
  data Result { Printed(Bytes, Bytes, Bytes, Read); Parsed(Read); }
  fn observe(i: Input): Result {
    match i {
      Print(x, t) => let d = Decimal.show(x, End); Printed(d, Decimal.show(x, t), cat(d, t), reads(d));
      Parse(b) => Parsed(reads(b));
    }
  }
}
'''
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as temp:
        path = Path(temp)/'Probe.yuta'
        path.write_text(code)
        # The checker evaluates each call in the kernel. Keep individual
        # runs short on a shared machine, retaining all boundary cases.
        for start in range(0, len(calls), 160):
            batch = calls[start:start + 160]
            p = run(['run', 'Word/Word.yuta', 'Word/Bytes.yuta', 'Tool/Decimal.yuta',
                     path, '--', 'Probe.observe', '-'], '\n'.join(batch) + '\n')
            if p.returncode:
                sys.exit(p.stderr or p.stdout[-600:])
            rows = p.stdout.splitlines()
            if len(rows) != len(batch):
                sys.exit(f'expected {len(batch)} results, got {len(rows)}')
            for i, got in enumerate(rows, start):
                if got != expected[i]:
                    sys.exit(f'{calls[i]} gave {got}, expected {expected[i]}')
    print(f'{len(xs)} U64 values, {len(bad)} invalid strings, no differences')


if __name__ == '__main__':
    test()
