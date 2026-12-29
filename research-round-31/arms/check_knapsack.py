"""問題13。完全二部の価格、三十二点での整数化の差、被覆の変換を調べる。"""

from fractions import Fraction
from itertools import combinations_with_replacement, product

from check_prices import ARMS, PRICES, search


def local_and_small():
    local = small = 0
    for l in range(1, 7):
        for b in range(1, 7):
            edges = [(i, b+j) for i in range(b) for j in range(l)]
            tests = set(PRICES + [Fraction(3, 4), Fraction(1)])
            if b < l:
                tests.add(Fraction(l-b, l))
            for t in sorted(tests):
                assert search(edges, t) == min(b, l*(1-t))
                local += 1
            if b < l and b + l <= 7:
                board = [(0, 1), (0, 8)] + [(1+i, 1+j) for i, j in ARMS['T']]
                board += [(8+i, 8+j) for i, j in edges]
                for cap in (None, 0, 1):
                    assert search(board, cap=cap) == b + 4
                    small += 1
    print('local', local, 'small joined boards with caps', small)


def replay():
    # Center 0. Complete bipartite side 1..4 with root 1, other side 5..10.
    donors = [11, 18, 25]
    edges = [(0, 1)] + [(i, j) for i in range(1, 5) for j in range(5, 11)]
    for root in donors:
        edges.append((0, root))
        edges += [(root+i, root+j) for i, j in ARMS['T']]
    links = {frozenset(e) for e in edges}
    occupied = set(range(32))
    occupied.remove(0)
    jumps = 0

    def jump(a, b, c):
        nonlocal jumps
        assert len({a, b, c}) == 3 and {a, b} in links and {b, c} in links
        assert {a, b} <= occupied and c not in occupied
        occupied.difference_update({a, b})
        occupied.add(c)
        jumps += 1

    for j in range(6):
        jump(5+j, 1, 0)
        if j < len(donors):
            p = donors[j]
            jump(p, 0, 1)
            jump(p+2, p+1, p)
            jump(p+4, p+3, p+2)
        else:
            assert 0 in occupied and 1 not in occupied and {0, 1} in links
            occupied.remove(0)  # L
            occupied.add(1)
    assert jumps == 15 and all(not edge <= occupied for edge in links)
    print('replay 32', 'O', jumps, 'pegs', len(occupied))


def embedding():
    cases = 0
    catalogue = [(1, 1), (1, 3), (2, 1), (2, 5), (3, 2), (4, 3)]
    for count in range(1, 5):
        for items in combinations_with_replacement(catalogue, count):
            scale = 1 + 2*sum(c for _, c in items)
            prices = {Fraction(0), Fraction(1, 2)}
            prices.update(Fraction(c, scale*d) for d, c in items)
            for demand in range(1, 1+sum(d for d, _ in items)):
                ip = lp = projected = scale
                for mask in product((False, True), repeat=count):
                    chosen = [item for item, use in zip(items, mask) if use]
                    cost = sum(c for _, c in chosen)
                    missing = demand - sum(d for d, _ in chosen)
                    projected = min(projected, cost + (max(0, scale*missing)+1)//2)
                    if missing <= 0:
                        ip = min(ip, cost)
                        lp = min(lp, cost)
                    else:
                        for (d, c), use in zip(items, mask):
                            if not use and d >= missing:
                                lp = min(lp, cost + Fraction(c*missing, d))
                dual = max(t*scale*demand - sum(max(0, t*scale*d-c) for d, c in items)
                           for t in prices)
                assert ip == projected and lp == dual
                cases += 1
    print('knapsack', cases)


if __name__ == '__main__':
    local_and_small()
    replay()
    embedding()
