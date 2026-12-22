"""Independent exhaustive comparison for the four-bit B3.1 example."""
from itertools import product, combinations
from collections import deque


states = list(product(range(2),repeat=4))
moves = [[states.index(s[:i]+tuple(sorted(s[i:i+2]))+s[i+2:]) for s in states]
         for i in range(3)]
goal = tuple(x == tuple(sorted(x)) for x in states)
tests = {goal: ()}
queue = deque([goal])
while queue:
    test = queue.popleft()
    for i,op in enumerate(moves):
        extended = tuple(test[j] for j in op)
        if extended not in tests:
            tests[extended] = (i,)+tests[test]
            queue.append(extended)

# Every predicate is a column. A pair of rows must be separated iff it
# is separated by some column. Solve the minimum cover for this example.
def mask(t):
    return sum(1 << k for k,(x,y) in enumerate(combinations(t,2)) if x != y)


def cover(columns):
    result = 0
    for c in columns:
        result |= c
    return result


columns = {mask(t):w for t,w in tests.items()}
full = cover(columns)
for width in range(len(columns)+1):
    witness = next((c for c in combinations(columns,width) if cover(c)==full),None)
    if witness is not None:
        break
print('predicates',len(tests),'minimum',width,'witness',[columns[c] for c in witness])
signatures = list(zip(*tests))
assert len(set(signatures)) == 12
for i,j in combinations(range(16),2):
    if signatures[i] == signatures[j]:
        assert all(signatures[m[i]]==signatures[m[j]] for m in moves)


def bfs(view):
    def key(image):
        return frozenset(view[i] for i in image)
    initial = frozenset(range(16))
    seen = {key(initial)}
    todo = deque([(initial,())])
    while todo:
        image,word = todo.popleft()
        if all(goal[i] for i in image):
            return word,len(seen)
        for i,m in enumerate(moves):
            after = frozenset(m[j] for j in image)
            if key(after) not in seen:
                seen.add(key(after))
                todo.append((after,word+(i,)))
    return None,len(seen)


exact,learned,naive = map(bfs,[states,signatures,goal])
print('raw, learned, goal-only',exact,learned,naive)
assert exact[0]==learned[0] and len(exact[0])==6 and naive[0] is None
assert len(tests)==24 and width==5
assert len({tuple(t[i] for t in tests if mask(t) in witness) for i in range(16)})==12
# A counterexample for a goal-only key.
for i,j in combinations(range(16),2):
    if goal[i]==goal[j] and goal[moves[0][i]] != goal[moves[0][j]]:
        print('merged too early',states[i],states[j])
        break
