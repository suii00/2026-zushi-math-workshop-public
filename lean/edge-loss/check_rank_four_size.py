"""Necessary order limits for a rank-four block with no attached trees.

Read the labelled kernel list from check_rank_four_kernels.py on stdin.
This only tests integer conditions. No solitaire position is evaluated.
"""
import sys

from check_rank_four_parity import mandatory


def cycles(n, edges):
    # Minimal nonempty even subgraphs include the two-edge cycles.
    found = []
    for mask in range(1, 1 << len(edges)):
        odd = 0
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                odd ^= (1 << u) | (1 << v)
        if not odd and all(mask & c != c for c in found):
            found.append(mask)
    return found


def obstructions(n, edges):
    simple = cycles(n, edges)
    # Two distinct simple cycles with a common edge.
    return {a | b for a in simple for b in simple if a < b and a & b}


def limits(n, edges, patterns, internal):
    answer = [0]*5
    m = len(edges)
    for pair in obstructions(n, edges):
        for root in (range(m) if internal else [-1]):
            for s in range(5):
                caps = [5 if pair >> j & 1 else 10+s for j in range(m)]
                if root >= 0:
                    caps[root] = 1 + 2*caps[root]
                # The upper bound only needs the total and its parity.
                for pattern in patterns:
                    order = n + sum(caps)
                    step = 1
                    if pattern is not None:
                        # Round each cap down to the desired parity.
                        order -= sum((cap ^ (pattern >> j)) & 1
                                     for j, cap in enumerate(caps))
                        step = 2
                    while order % 5 != s:
                        order -= step
                    answer[s] = max(answer[s], order)
    return answer


def cactus(edges, mask):
    # Count alternative paths for each edge, retaining parallel edges.
    def paths(v, target, visited, skip):
        if v == target:
            return 1
        if v in visited:
            return 0
        total = 0
        for i, (a, b) in enumerate(edges):
            if i != skip and mask >> i & 1 and v in (a, b):
                total += paths(a+b-v, target, visited | {v}, skip)
        return total
    return all(paths(a, b, set(), i) <= 1 for i, (a, b) in enumerate(edges)
               if mask >> i & 1)


def direct(n, edges, patterns, internal):
    # Require at least one inner vertex per edge, even on simple edges.
    # If each reported limit is still attained in this arithmetic test,
    # the upper bound cannot be improved from those conditions alone.
    best = [0]*5
    for pair in obstructions(n, edges):
        for root in (range(len(edges)) if internal else [-1]):
            for s in range(5):
                for p in patterns:
                    sizes = 1 << n
                    for j in range(len(edges)):
                        cap = 5 if pair >> j & 1 else 10+s
                        choices = range(1, cap+1)
                        if j == root:
                            choices = {a+b+1 for a in range(cap+1) for b in range(cap+1)}
                        updated = 0
                        for h in choices:
                            if p is None or p >> j & 1 == h % 2:
                                updated |= sizes << h
                        sizes = updated
                    possible = (v for v in range(s, sizes.bit_length(), 5) if sizes >> v & 1)
                    best[s] = max(best[s], max(possible, default=0))
    return best


def main():
    summary = {}
    for i, line in enumerate(sys.stdin, 1):
        if i not in (9, 13, 14, 15, 17):
            continue
        degrees, code, good, paths = line.strip().split(" | ")
        n = len(degrees)
        edges = [tuple(map(int, pair)) for pair in code.split()]
        assert paths == "-" and len(edges) == n+3
        if good == "-":
            patterns = [None]
        else:
            need = sum(1 << int(v) for v in good)
            patterns = [p for p in range(1 << len(edges))
                        if mandatory(n, edges, p)[1] & need == need]
        branch = limits(n, edges, patterns, False)
        inner = limits(n, edges, patterns, True)
        assert all(v % 5 == s for row in [branch, inner] for s, v in enumerate(row))
        pairs = obstructions(n, edges)
        for mask in range(1 << len(edges)):
            assert cactus(edges, mask) == all(mask & p != p for p in pairs)
        assert branch == direct(n, edges, patterns, False)
        assert inner == direct(n, edges, patterns, True)
        print(i, min(m.bit_count() for m in pairs), "|", *branch, "|", *inner)
        summary[i] = max(branch + inner)
    assert summary == {9: 84, 13: 89, 14: 89, 15: 94, 17: 99}
    print(summary)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
