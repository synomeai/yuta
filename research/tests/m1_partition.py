"""Independent choice vs build cost. Run after lake build yuta:exe."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from collections import defaultdict

ROOT = Path(__file__).resolve().parents[2]
QUEUE = ROOT / "Examples/Queue"


def independent(rows, mask):
    return all(tuple(a if i in mask else b for i, (a, b) in enumerate(zip(x, y))) in rows
               for x in rows for y in rows)


def finest(rows):
    # Rows encode acceptable combinations, with named coordinates fixed in advance.
    n = len(next(iter(rows)))
    masks = [{i for i in range(n) if bits >> i & 1} for bits in range(1 << n)]
    cuts = [s for s in masks if independent(rows, s)]
    groups = defaultdict(list)
    for i in range(n):
        groups[tuple(i in s for s in cuts)].append(i)
    return sorted(groups.values())


def constrained():
    # Pairwise independence misses three-way constraints.
    parity = {r for r in product((0,1), repeat=3) if sum(r) % 2 == 0}
    for i,j in ((0,1),(0,2),(1,2)):
        assert len({(r[i],r[j]) for r in parity}) == 4
    assert finest(parity) == [[0,1,2]]
    # Independent oracle: reconstruct the relation from projections of each partition.
    points = list(product((0,1), repeat=3))
    for bits in range(1, 1 << len(points)):
        rows = {r for i,r in enumerate(points) if bits >> i & 1}
        groups = finest(rows)
        for p in partitions(3):
            count = 1
            for j in set(p):
                count *= len({tuple(v for i,v in enumerate(r) if p[i] == j) for r in rows})
            respects = all(len({p[i] for i in group}) == 1 for group in groups)
            assert respects == (count == len(rows)), (rows,p)
    print("Checked all 255 nonempty ternary Boolean relations and their 5 partitions")


def queue():
    matrix = {}
    with TemporaryDirectory() as folder:
        impl, proof, client = (Path(folder) / (n + ".yuta") for n in ("Impl", "Proof", "Client"))
        for a, b, reverse in product(("Chain", "Tagged"), ("Chain", "Tagged"), (False, True)):
            # Normalize the *module* name only. A mismatch must actually check the proof body.
            source = (QUEUE / (a + ".yuta")).read_text().split("Proof ")[0]
            impl.write_text(source.replace("Impl " + a + " :", "Impl TestImpl :"))
            body = (QUEUE / (b + ".yuta")).read_text().split("Proof ")[1]
            proof.write_text("Proof " + body.replace(" for " + b + " {", " for TestImpl {"))
            args = "y), x" if reverse else "x), y"
            client.write_text("Library User { use Queue; fn two(x: Page, y: Page): Rest {"
                              " close(put(put(start, " + args + ")) } }")
            p = subprocess.run([ROOT / ".lake/build/bin/yuta", "run", QUEUE / "Spec.yuta", impl,
                                proof, client, "--", "two", "A", "B"],
                               capture_output=True, text=True, timeout=60)
            detail = (p.stdout + p.stderr).strip()
            if a == b:
                assert p.returncode == 0, detail
                assert detail == ("Held(Held(End, B), A)" if reverse else "Held(Held(End, A), B)")
                matrix[a,b,reverse] = detail
            else:
                assert p.returncode == 1 and "is not a constructor of State" in detail, detail
                print("rejection", a, b, detail.split(": ")[-1])
    assert finest(set(matrix)) == [[0,1],[2]]
    assert len(set(matrix.values())) == 2
    # Under this public observation, the two *verified pairs* are interchangeable.
    assert all(matrix['Chain','Chain',r] == matrix['Tagged','Tagged',r] for r in (False,True))
    print("Queue: 4/8 accepted; finest [[impl, proof], [client]]")


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        for x in range(max(p, default=-1) + 2):
            yield p + (x,)


def surface():
    # The ten files and their imports when docs/kernel/m1-boundaries.md was written.
    # The number of partitions grows too fast to follow every later file.
    names = "Check Link Machine Main Parse Reread Syntax Terms Types World".split()
    recorded = ("Check:Terms Link:Check Link:Machine Main:Reread"
                " Parse:Syntax Reread:Link Terms:Types Types:World World:Parse")
    imports = {tuple(map(names.index,edge.split(":"))) for edge in recorded.split()}
    scores = defaultdict(list)
    examined = 0
    for p in partitions(len(names)):
        examined += 1
        n = max(p)+1
        edges = {(p[i],p[j]) for i,j in imports if p[i] != p[j]}
        # A change in an imported group may force all clients to rebuild.
        reach = [1 << i for i in range(n)]
        for i,j in edges:
            reach[j] |= 1 << i
        for k in range(n):
            for j in range(n):
                if reach[j] >> k & 1:
                    reach[j] |= reach[k]
        if any(reach[i] >> j & 1 for i,j in edges):
            continue
        sizes = [p.count(i) for i in range(n)]
        work = sum(sizes[i] * sum(sizes[j] for j in range(n) if reach[i] >> j & 1)
                   for i in range(n))
        scores[len(edges),work].append(p)
    assert examined == 115975
    frontier = sorted(k for k in scores if not any(
        a <= k[0] and b <= k[1] and (a,b) != k for a,b in scores))
    print("Surface", names, len(imports), "imports;", examined, "partitions;",
          sum(map(len,scores.values())), "acyclic")
    for e,w in frontier:
        p = scores[e,w][0]
        group = ['+'.join(name for name,i in zip(names,p) if i == j) for j in range(max(p)+1)]
        print("edges, work, tied, example:", e,w,len(scores[e,w]), "/".join(group))
    assert len(frontier) > 1 and any(len(scores[k]) > 1 for k in frontier)


if __name__ == '__main__':
    constrained()
    queue()
    surface()
