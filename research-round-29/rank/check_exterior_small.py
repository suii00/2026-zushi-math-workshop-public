"""Check the five opening words and solve small extensions on the uncut graph."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from check_move_to_leaf import connected, numbers


def data(n, edges):
    independent = [s for s in range(1 << n)
                   if not any(s >> i & s >> j & 1 for i, j in edges)]
    return max(s.bit_count() for s in independent), independent


def openings(n, edges, x, independent):
    near = [set() for _ in range(n)]
    for i, j in edges:
        near[i].add(j)
        near[j].add(i)
    jumps = [(1 << i | 1 << j, 1 << k)
             for j in range(n) for i, k in permutations(near[j], 2)]

    def reach(states):
        done = set(states)
        todo = list(done)
        while todo:
            s = todo.pop()
            for a, b in jumps:
                v = s ^ a ^ b
                if s & (a | b) == a and v not in done:
                    done.add(v)
                    todo.append(v)
        return done

    start = (1 << n)-1
    y = 1 << x
    for word in ("D", "U", "DD", "DU", "UD"):
        pool = {start}
        for letter in word:
            new = set()
            for s in pool:
                if s & y:
                    if letter == "D":
                        new.add(s ^ y)
                    else:
                        for i in near[x]:
                            z = 1 << i
                            if s & z:
                                new.add(s ^ y ^ z)
            pool = reach(new)
        assert any(s and s in pool for s in independent), (edges, x, word)


def examples():
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            g = [e for j, e in enumerate(pairs) if bits >> j & 1]
            if connected(n, g):
                yield n, g
    for n in range(6, 10):
        pairs = list(combinations(range(n), 2))
        for k in (0, 1, n-2):
            yield n, pairs[k:]


def main():
    games, checked = Counter(), Counter()
    for n, g in examples():
        alpha, independent = data(n, g)
        for x in range(n):
            t = alpha - max(s.bit_count() for s in independent if not (s >> x & 1))
            if n >= 5 and sum(x in e for e in g) >= 2 and not all(x in e for e in g):
                openings(n, g, x, independent)
                checked[n] += 1
            if 5*alpha > n+4+4*t:
                continue
            for length in (1, 2):
                edges = g+[(x, n), (n, n+1), (n+1, n+2), (n+2, n)]
                if length == 2:
                    edges.append((n, n+3))
                order = n+2+length
                root = n if length == 1 else n+3
                _, _, d = numbers(order, edges, root)
                assert 5*d <= order
                games[length, t] += 1
    print("openings", sorted(checked.items()))
    print("games", sorted(games.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
