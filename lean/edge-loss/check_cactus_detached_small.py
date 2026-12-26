"""A mandatory apex and two components, by direct game distances."""
from collections import Counter
from functools import cache
from check_cactus_apex_small import connected, direct


@cache
def avoidable_marks(n):
    # Vertex 0 is the apex. The remaining connected cactus carries
    # at least one mark. Check simultaneous avoidance by enumeration.
    result = []
    for edges in connected(n):
        marks = frozenset(j for i, j in edges if i == 0)
        pairs = [(1 << i) | (1 << j) for i, j in edges if i]
        forbidden = sum(1 << i for i in marks)
        alpha = reduced = 0
        for s in range(0, 1 << (n+1), 2):
            if any(s & pair == pair for pair in pairs):
                continue
            alpha = max(alpha, s.bit_count())
            if not s & forbidden:
                reduced = max(reduced, s.bit_count())
        if alpha == reduced:
            result.append((edges, marks, alpha))
    return result


def instances(limit):
    for h in range(3, limit-2):
        for left, marks, a in avoidable_marks(h):
            if len(marks) < 2:
                continue
            for t in range(2, limit-h):
                for right, remote, b in avoidable_marks(t):
                    edges = left + tuple((i+h if i else 0, j+h) for i, j in right)
                    for x in range(1, h+1):
                        if x in marks:
                            continue
                        n = 1+h+t
                        order = list(range(n))
                        order[x], order[0] = 0, x
                        relabeled = [tuple(sorted((order[i], order[j]))) for i, j in edges]
                        alpha, cost, _ = direct(n, relabeled)
                        assert alpha == a+b+1
                        assert 5*(alpha+cost-n) <= n
                        yield len(marks) >= 3, len(remote) >= 2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    print(sorted(Counter(instances(10)).items()))
