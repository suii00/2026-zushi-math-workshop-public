"""Seven-vertex arms in ExtraLeaves.md. Test all legal ordinary jumps."""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def scores(edges):
    edges = set(edges) | {(v, u) for u, v in edges}
    moves = [(frozenset((a, b)), c) for a, b, c in permutations(range(7), 3)
             if (a, b) in edges and (b, c) in edges]

    @cache
    def finish(pegs):
        if not any(u in pegs and v in pegs for u, v in edges):
            return len(pegs)
        return max((finish(pegs - pair | {c}) for pair, c in moves
                    if c not in pegs and pair <= pegs), default=-1)

    first = frozenset(range(1, 7))
    one = finish(first)
    two = max(finish(first - {v}) for v in first if (0, v) in edges)
    assert min(one, two) >= 0
    return one, two


def main():
    white = range(4)
    black = range(4, 7)
    options = [set(s) for size in (2, 3, 4) for s in combinations(white, size)]
    all_black = list(combinations(black, 2))
    count = low_f = low_m = both = 0
    for sets in combinations_with_replacement(options, 3):
        if len(set.union(*sets)) < 4:
            continue
        if any(len(a | b) < 3 for a, b in combinations(sets, 2)):
            continue
        base = [(b, w) for b, near in zip(black, sets) for w in near]
        for mask in range(8):
            extra = [e for i, e in enumerate(all_black) if mask >> i & 1]
            f, m = scores(base + extra)
            count += 1
            low_f += f <= 2
            low_m += m <= 2
            both += max(f, m) <= 2
    assert count > 0 and not both
    print("arms", count, low_f, low_m, both)


if __name__ == "__main__":
    main()
