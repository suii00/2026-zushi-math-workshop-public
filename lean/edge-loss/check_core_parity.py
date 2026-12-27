"""Audit the parity filter of check_leaf_core.cpp, reading --core rows.

Use actual subdivisions, with two internal vertices for even parity and
three for odd parity. In either case every possible parity of the two
pieces at an omitted internal vertex occurs. The root stays in the core.
"""
from functools import cache
import sys


def possible(n, edges, parity, marks):
    adj = [0]*n

    def link(i, j):
        assert i != j and not adj[i] >> j & 1
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for k, (i, j) in enumerate(edges):
        for _ in range(2+((parity >> k) & 1)):
            t = len(adj)
            adj.append(0)
            link(i, t)
            i = t
        link(i, j)

    @cache
    def alpha(mask):
        # There is a maximum independent set containing any specified
        # vertex of degree at most one. Otherwise branch at a largest degree.
        bonus = 0
        while mask:
            candidates = mask
            largest = 1
            while candidates:
                bit = candidates & -candidates
                candidates -= bit
                neighbours = adj[bit.bit_length()-1] & mask
                d = neighbours.bit_count()
                if d <= 1:
                    mask ^= bit | neighbours
                    bonus += 1
                    break
                if d > largest:
                    largest, pivot = d, bit
            else:
                rest = mask ^ pivot
                return bonus+max(alpha(rest), 1+alpha(rest & ~adj[pivot.bit_length()-1]))
        return bonus

    full = (1 << len(adj))-1
    # No deletion for an even arm. For an odd arm try omitting each
    # possible attachment. Omitting a mark cannot leave it compulsory.
    for a in range(-1, len(adj)):
        mask = full if a == -1 else full ^ (1 << a)
        if any(not mask & bit for bit in marks):
            continue
        size = alpha(mask)
        if all(alpha(mask ^ bit) < size for bit in marks):
            return True
    return False


def main():
    before, after = [0]*6, [0]*6
    cases = 0
    lines = sys.stdin.read().splitlines()
    assert len(lines) == 63
    for i, line in enumerate(lines):
        _, n, root, p, *codes = map(int, line.split())
        edges = [divmod(e, 10) for e in codes]
        assert 2 <= n <= 7 and 0 <= root < n and 0 <= p < (1 << n)
        assert len(edges) == n+3 and all(0 <= u < v < n for u, v in edges)
        marks = [1 << v for v in range(n) if p >> v & 1]
        count = 1 << len(edges)
        before[i % 6] += count
        if not marks:
            after[i % 6] += count
            continue
        cases += count
        after[i % 6] += sum(possible(n, edges, b, marks) for b in range(count))
    print("before", *before)
    print("after", *after)
    print("marked cases", cases, "retained", sum(after))
    assert before == [4736, 5888, 6784, 5120, 4352, 4736]
    assert after == [1939, 2542, 3094, 1486, 2011, 2013]
    assert cases == 19584 and sum(after) == 13085


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    main()
