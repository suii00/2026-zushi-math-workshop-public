"""Insert a second distinguished point in the 85 remaining rooted kernels."""
from collections import Counter
from itertools import permutations
import sys

from check_rank_four_kernels import cactus


def orbit(n, paths, x):
    perms = []
    for p in permutations(range(n)):
        if p[x] != x:
            continue
        moved = [tuple(sorted((p[a], p[b]))) for a, b in paths]
        if sorted(moved) == sorted(paths):
            perms.append((p, moved))
    for y in range(n):
        if y != x and min(p[y] for p, _ in perms) == y:
            yield n, y, paths
    for j, (a, b) in enumerate(paths):
        if min(paths.index(t[j]) for _, t in perms) == j:
            yield n+1, n, paths[:j] + [(a, n)] + paths[j+1:] + [(b, n)]


def rank_after_deletion(n, paths, x):
    others = set(range(n)) - {x}
    rem = [e for e in paths if x not in e]
    groups = []
    while others:
        seed = {others.pop()}
        todo = list(seed)
        for a in todo:
            for e in rem:
                if a in e:
                    for b in set(e) & others:
                        seed.add(b)
                        others.remove(b)
                        todo.append(b)
        groups.append(seed)
    return len(rem) - n + 1 + len(groups)


def main():
    count = Counter()
    for line in sys.stdin:
        row, k, x, p, lower, *codes = map(int, line.split())
        edges = [divmod(code, 10) for code in codes]
        assert len(edges) == k+3 and lower < 1 << len(edges)
        count['root'] += 1
        if rank_after_deletion(k, edges, x) <= 2:
            count['apex'] += 1
            continue
        for n, y, paths in orbit(k, edges, x):
            if p >> y & 1:
                continue
            assert len(paths) == n+3 and all(i <= j for i, j in paths)
            flag = 0
            for j, e in enumerate(paths):
                if x in e and e[0] != e[1]:
                    rest = set(range(n)) - set(e)
                    if cactus(rest, [t for t in paths if set(t) <= rest]):
                        flag |= 1 << j
            print(row, n, x, y, p, flag, *(10*i+j for i, j in paths))
            count['marked'] += 1
    assert count == Counter(root=85, apex=22, marked=492)
    print(count, file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
