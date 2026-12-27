"""Small independent oracle. Enumerate block maps, including all payloads."""
from itertools import product


def maps(cap, base=0):
    if base == cap:
        yield ()
        return
    yield from maps(cap, base + 1)
    for size in range(1, cap - base + 1):
        for words in product(range(2), repeat=size):
            for tail in maps(cap, base + size):
                yield ((base, words),) + tail


def flatten(cap, blocks):
    cells = [None] * cap
    for base, words in blocks:
        for i, word in enumerate(words, base):
            assert 0 <= i < cap and cells[i] is None
            cells[i] = (base, len(words), word)
    return cells


def explore():
    states = requests = writes = frees = 0
    killed = {}
    for cap in range(5):
        for blocks in maps(cap):
            states += 1
            cells = flatten(cap, blocks)
            for size in range(1, cap + 2):
                requests += 1
                fits = [a for a in range(cap - size + 1)
                        if cells[a:a+size] == [None] * size]
                gaps = []
                for i, cell in enumerate(cells):
                    if cell is None:
                        if gaps and sum(gaps[-1]) == i:
                            gaps[-1][1] += 1
                        else:
                            gaps.append([i, 1])
                first = next((a for a, n in gaps if n >= size), None)
                last = next((a for a in reversed(range(cap))
                             if all(i < cap and cells[i] is None
                                    for i in range(a, a+size))), None)
                assert first == (fits[0] if fits else None)
                assert last == (fits[-1] if fits else None)
                if fits:
                    killed.setdefault("always fail", (cap, blocks, size))
                elif cells.count(None) >= size:
                    killed.setdefault("count free cells", (cap, blocks, size))
                for a in fits:
                    new = flatten(cap, blocks + ((a, (0,) * size),))
                    assert new == cells[:a] + [(a, size, 0)] * size + cells[a+size:]
            for a, words in blocks:
                frees += 1
                size = len(words)
                rest = tuple(b for b in blocks if b[0] != a)
                cleared = flatten(cap, rest)
                assert cleared == cells[:a] + [None] * size + cells[a+size:]
                assert cleared[a:a+size] == [None] * size
                for i, x in product(range(size), range(2)):
                    writes += 1
                    changed = words[:i] + (x,) + words[i+1:]
                    new = flatten(cap, rest + ((a, changed),))
                    assert new[a+i] == (a, size, x)
                    assert all(new[j] == cells[j] for j in range(cap) if j != a+i)
                    if new[a+i][2] != 0:
                        killed.setdefault("always read zero", (cap, blocks, a, i, x))
                    overwritten = [(b, (x,) * len(w)) for b, w in rest]
                    if flatten(cap, overwritten) != cleared:
                        killed.setdefault("overwrite all", (cap, blocks, a, i, x))
    assert len(killed) == 4
    print(states, "maps,", requests, "requests,", frees, "frees,", writes, "writes")
    for name, witness in killed.items():
        print(name, witness)


if __name__ == "__main__":
    explore()
