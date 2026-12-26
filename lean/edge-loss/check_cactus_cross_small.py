"""Direct game check of four sufficient conditions in CactusCross.md."""

from collections import Counter
from check_cactus_apex_small import boards, direct, square_stem
from check_cactus_stems_small import positions


def component(source, graph, removed=None):
    found, todo = {source}, [source]
    for x in todo:
        for y in graph[x] - found:
            if removed != (min(x, y), max(x, y)):
                found.add(y)
                todo.append(y)
    return found


def main():
    hits = Counter()
    for n in range(2, 10):
        for edges in boards(n-1):
            old = {x for x, length in positions(n, edges)}
            contacts = {v for u, v in edges if u == 0}
            sub = [set() for _ in range(n)]
            bridges = [set() for _ in range(n)]
            for u, v in edges:
                if u:
                    sub[u].add(v)
                    sub[v].add(u)
            for u, v in edges:
                if u and v not in component(u, sub, (u, v)):
                    bridges[u].add(v)
                    bridges[v].add(u)
            alpha, _, forced = direct(n, edges)
            for x in range(1, n):
                next_to = len(bridges[x] & contacts)
                conditions = (x in contacts, next_to >= 2,
                              len(sub[x]) >= 3 and next_to > 0,
                              not forced and len(sub[x]) >= 2 and
                              bool(component(x, bridges) & contacts))
                if not any(conditions):
                    continue
                for i, flag in enumerate(conditions):
                    hits[i+1] += flag
                hits["all"] += 1
                hits["outside"] += x not in old
                p = list(range(n))
                p[x], p[0] = 0, x
                rooted = [tuple(sorted((p[u], p[v]))) for u, v in edges]
                a, m, _ = direct(n, rooted)
                assert a == alpha and 5*(a+m-n) <= n
                assert (5*(a+m-n) == n) == square_stem(n, rooted)
    print(dict(hits))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    main()
