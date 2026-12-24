"""One missing edge in the complete supply. No weight bounds in the search."""

from functools import cache
from itertools import permutations
from tight13_check import Board

if not __debug__:
    raise RuntimeError("Enable assertions before running the checks.")


def solve(m, n, length, size, ports, bridge):
    board = Board(m, n, length, size, ports, bridge=bridge)
    # One endpoint of the missing edge belongs to A, the other is outside.
    x, y = board.A[-1], board.B[-1]
    board.neighbors[x].remove(y)
    board.neighbors[y].remove(x)
    full = (1 << len(board.full)) - 1
    moves = [(1 << a | 1 << b, 1 << c)
             for b, row in enumerate(board.neighbors) for a, c in permutations(row, 2)]
    swaps = [tuple(s) for s in board.leaves.values()]
    swaps.extend((board.A[:-1], board.B[:-1]))
    tables = []
    for group in swaps:
        if len(group) < 2:
            continue
        assert list(group) == list(range(group[0], group[0] + len(group)))
        table = [i ^ ((1 << i.bit_count()) - 1) for i in range(1 << len(group))]
        tables.append((group[0], len(table)-1, table))

    def canonical(p):
        for start, mask, table in tables:
            p ^= table[(p >> start) & mask] << start
        return p

    @cache
    def visit(p):
        best = 0
        for sources, dest in moves:
            if p & sources == sources and not p & dest:
                best = max(best, visit(canonical(p ^ sources ^ dest)))
        return best or p.bit_count()

    result = max(visit(canonical(full ^ (1 << u))) for u in board.full)
    states = visit.cache_info().currsize
    visit.cache_clear()
    return result, states


if __name__ == "__main__":
    from math import log, log2, sqrt

    total = 0
    for m in (1, 2):
        for size, ports in [(5, 4), (6, 2), (6, 3), (6, 4), (7, 3), (8, 2)]:
            before, left = solve(m, m, 2, size, ports, True)
            after, right = solve(m, m, 2, size, ports, False)
            assert before == 4*m + 4
            # Here r = 1 or 2 at the target before + 2 - m.
            assert (after >= before + 2 - m) == (size + ports >= 10)
            print(m, size, ports, before, after, left + right, flush=True)
            total += left + right
    assert total == 7039735
    print("positions:", total)

    phi = (1 + sqrt(5))/2
    lo, hi = 0.0, 0.5
    for _ in range(48):
        q = (hi + lo)/2
        if log2(phi)*(1+q)*log((1-q)/q) > 1:
            lo = q
        else:
            hi = q
    phase = log(1+q, phi)
    peak = -q*log2(q) - (1-q)*log2(1-q) - phase
    print(f"critical point: {phase:.8f}, height: {peak:.8f}")
    assert 0.34803 < peak < 0.34804
