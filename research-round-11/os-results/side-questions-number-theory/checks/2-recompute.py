"""Independent check for Sun Conjecture 3.8 at F_11, a_0=2."""
from math import gcd


def primitive_elements(q):
    return {x for x in range(1, q)
            if len({pow(x, e, q) for e in range(1, q)}) == q-1}

q, offset = 11, 2
P = primitive_elements(q)
assert P == {2, 6, 7, 8}, P
N = {}
for x in range(1, q):
    N[x] = {b for b in range(1, q)
            if b != x and (x*b+offset) % q in P}
assert N[2] == {3, 8}, N[2]
assert N[9] == {3, 8}, N[9]
assert N[2] == N[9] == {3, 8}
forced = {(2, 3), (3, 9), (9, 8), (8, 2)}
assert all(y in N[x] and x in N[y] for x, y in forced)

# Independent DFS over Hamilton cycles; retains each residual rotation once.
seen = set()
calls = 0

def dfs(path):
    global calls
    calls += 1
    if len(path) == q-1:
        return 1 if (path[-1]*path[0]+offset) % q in P else 0
    total = 0
    for b in sorted(N[path[-1]] - seen):
        seen.add(b)
        total += dfs(path+[b])
        seen.remove(b)
    return total

seen.add(1)
cycles = dfs([1])
assert cycles == 0, cycles
print("primitive elements:", sorted(P))
print("N(2) = N(9) =", sorted(N[2]))
print("forced cycle: 2-3-9-8-2")
print("DFS Hamilton-cycle count:", cycles, "calls:", calls)
print("ALL CHECKS PASSED")
