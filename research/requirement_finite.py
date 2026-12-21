"""CS9–11. Exhaustive Boolean compatibility tables. No external packages."""
from itertools import product

def subsets(n):
    return list(range(1 << n))

def study(n):
    labels = range(n)
    masks = subsets(n)
    # Rows are sets of allowed decoders for one encoder.
    rectangles = {tuple(cols if rows >> x & 1 else 0 for x in labels)
                  for rows, cols in product(masks, repeat=2)}
    tags = list(product(labels, repeat=n))
    policies = list(product(labels, repeat=n))
    independent = total = constant = blind = one_to_one = 0
    distribution = [0] * (n + 1)
    for rows in product(masks, repeat=n):
        union = 0
        for row in rows:
            union |= row
        naive = tuple(union if row else 0 for row in rows)
        cross = all(not a or not b or a & b == b for a, b in product(rows, repeat=2))
        assert (rows in rectangles) == cross == (naive == rows)
        independent += int(cross)
        total += int(all(rows))
        # Encode then discard a duplicate row. Enumerate all possible public tags.
        best = n
        for tag in tags:
            grouped = [0] * n
            for x in labels:
                grouped[tag[x]] |= rows[x]
            lossless = all(grouped[tag[x]] == rows[x] for x in labels)
            assert lossless == all(tag[x] != tag[y] or rows[x] == rows[y]
                                   for x, y in product(labels, repeat=2))
            if lossless:
                best = min(best, len(set(tag)))
            # Reinterpret rows as allowed actions per world and tags as observations.
            allowed = [masks[-1]] * n
            for x in labels:
                allowed[tag[x]] &= rows[x]
            can = any(all(rows[x] >> policy[tag[x]] & 1 for x in labels)
                      for policy in policies)
            assert can == all(allowed)
            if tag == (0,) * n:
                blind += int(can)
            if tag == tuple(labels):
                one_to_one += int(can)
        constant += int(any(all(row >> y & 1 for row in rows) for y in labels))
        assert best == len(set(rows))
        distribution[best] += 1
    assert one_to_one == total and blind == constant
    print(f"{n}x{n}: independent={independent}/{len(masks)**n}, min tags={distribution[1:]}, "
          f"all visible={total}, hidden={blind}, table/tag pairs={len(masks)**n * len(tags)}")
    return independent, total, blind

if __name__ == "__main__":
    assert study(2) == (10, 9, 7)
    assert study(3) == (50, 343, 169)
