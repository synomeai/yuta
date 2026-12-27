"""Finite checks of the two models in Counterexample2.lean. Stop at the first grown witness."""
from itertools import product
from random import Random


def spans():
    count = 0
    for n, m in product(range(4), repeat=2):
        pairs = list(product(range(n), range(m)))
        for flags in product([False, True], repeat=len(pairs)):
            relation = {xy for xy, keep in zip(pairs, flags) if keep}
            witnesses = sorted(relation)
            left = [x for x, _ in witnesses]
            right = [y for _, y in witnesses]
            assert set(zip(left, right)) == relation
            count += 1
    print("span: relations recovered", count)


# Two hidden states. start is 0, and a step retains its state and calls
# test : (grow -> grow) -> Bool. All versions have both declarations.
states = range(2)
keys = range(3)
callbacks = list(product(keys, repeat=3))
# test observes k(B); each of the three possible results gets a random bit.
def exchange(v, w, known, relation, move):
    if (0, 0) not in relation or any((s, move[s]) not in relation for s in states):
        return False
    # Valid is True. Check the full arrow law, not just the chosen client.
    for k, l in product(callbacks, repeat=2):
        if all(k[x] == l[x] and k[x] in known for x in known):
            if v[k[1]] != w[l[1]]:
                return False
    return True


def search():
    rng = Random(72)
    def bits(n):
        return tuple(rng.randrange(2) for _ in range(n))
    def edge():
        return {xy for xy in product(states, repeat=2) if rng.randrange(2)}, bits(2)
    passed = 0
    for trial in range(1, 100001):
        v, w, z = bits(3), bits(3), bits(3)
        r, m = edge()
        q, n = edge()
        if not exchange(v, w, range(1), r, m) or not exchange(w, z, range(2), q, n):
            continue
        passed += 1
        for k in callbacks:
            # k = lam (split here (fun x => con (k x))).
            # Only the A branch has to fit the initial version.
            if k[0] == 0 and v[k[1]] != z[k[1]]:
                print("grown: trial",trial,"passing chains",passed)
                print("V W Z",v,w,z,"R move",sorted(r),m,"Q move",sorted(q),n)
                print("callback",k,"answers",v[k[1]],w[k[1]],z[k[1]])
                return
    raise AssertionError("expected a witness")


if __name__ == "__main__":
    spans()
    search()
