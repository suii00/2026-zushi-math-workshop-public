"""Reverse 0-1 shortest paths from all independent positions of the two combs."""
from collections import deque
from itertools import permutations


def check():
    # Vertices a,...,r.  The root a is a leaf and its neighbor is b.
    adj = [[] for _ in range(18)]
    for e in "ab bc cd de ef fg gh di fj bk kl lm mn no op lq nr".split():
        i, j = [ord(x) - ord('a') for x in e]
        adj[i].append(j)
        adj[j].append(i)
    n = len(adj)
    jumps = [(1 << x | 1 << y, 1 << z)
             for y in range(n) for x, z in permutations(adj[y], 2)]
    full = (1 << n)-1
    ends = [0]
    for j in range(n):
        neighbors = sum(1 << x for x in adj[j])
        ends += [s | 1 << j for s in ends if not neighbors & s]

    def run(mode):
        dist = [full+1]*(full+1)
        q = deque(ends)
        for i in ends:
            dist[i] = 0
        # All use O, D and U. Add E, or C, or C and L respectively.
        paid = jumps + [(1, 0), (3, 0)]
        if mode == 0:
            paid.append((2, 0))
        if mode == 2:
            paid.append((1, 2))
        while q:
            s = q.popleft()
            if s == full:
                return dist[s]
            if mode and s & 1 and dist[s ^ 1] > dist[s]:
                dist[s ^ 1] = dist[s]
                q.appendleft(s ^ 1)
            for before, after in paid:
                if s & (before | after) == after:
                    previous = s ^ before ^ after
                    if dist[previous] > dist[s]+1:
                        dist[previous] = dist[s]+1
                        q.append(previous)
        raise AssertionError("unreachable")

    return len(ends), max(i.bit_count() for i in ends), *(run(i) for i in range(3))


if __name__ == "__main__":
    result = check()
    print("independent, alpha, O/D/U/E, O/D/U/C, all", result)
    if result != (9488, 11, 9, 9, 8):
        raise AssertionError(result)
