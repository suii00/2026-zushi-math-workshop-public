"""Decide a necessary integer-flow condition for duplicate-free gossip schedules."""
import argparse
from functools import lru_cache


def profiles(n, target, predicate=None, all_profiles=False):
    """Return feasible terminal multisets and the search counts."""
    if n < 1 or target < 0:
        raise ValueError("vertex and call counts must be positive and nonnegative")
    unit = 1 << (n.bit_length() - 1)

    def value(size):
        k = size.bit_length() - 1
        return (k - 1) * unit + size * (unit >> k)

    val = [0] + [value(size) for size in range(1, n + 1)]
    spare = n * val[n] - 2 * unit * target
    if spare < 0:
        return [], (0, 0, 0)
    terminal_cost = [val[n] - v for v in val]
    choices = [[] for _ in val]
    for size in range(2, n + 1):
        for a in range(1, 1 + size // 2):
            b = size - a
            cost = 2 * val[size] - val[a] - val[b] - 2 * unit
            assert cost >= 0
            if cost <= spare:
                choices[size].append((a, b, cost))

    @lru_cache(None)
    def reverse(state, left):
        size = len(state)
        if size == 1:
            return left == 0 and state[0] == n
        count = state[-1]
        if count % 2:
            return False
        if not count:
            return reverse(state[:-1], left)
        counts = list(state[:-1])

        def distribute(index, remaining, budget):
            if remaining == 0:
                return reverse(tuple(counts), budget)
            if index == len(choices[size]):
                return False
            a, b, cost = choices[size][index]
            bound = min(remaining, budget // cost) if cost else remaining
            for copies in range(bound + 1):
                counts[a - 1] += copies
                counts[b - 1] += copies
                feasible = distribute(index + 1, remaining - copies, budget - copies * cost)
                counts[a - 1] -= copies
                counts[b - 1] -= copies
                if feasible:
                    return True
            return False

        return distribute(0, count // 2, left)

    results = []
    tested = 0
    counts = [0] * n

    def terminal(size, free, remaining):
        nonlocal tested
        if size == n:
            counts[-1] = free
            state = tuple(counts)
            if predicate and not predicate(state):
                return
            tested += 1
            if reverse(state, remaining):
                results.append(state)
            return
        max_count = min(free, remaining // terminal_cost[size])
        for count in range(max_count + 1):
            counts[size - 1] = count
            terminal(size + 1, free - count, remaining - count * terminal_cost[size])
            if results and not all_profiles:
                return
        counts[size - 1] = 0

    terminal(1, n, spare)
    info = reverse.cache_info()
    return results, (tested, info.misses, info.hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("target", type=int)
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    states, stats = profiles(args.n, args.target, all_profiles=args.all)
    print("n", args.n, "calls", args.target, "profiles", len(states),
          "checked terminals / reverse states / memo hits", *stats)
    for state in states:
        deficit = sum(count * (args.n - size) for size, count in enumerate(state, 1))
        print("missing", deficit, "sizes", [(i, c) for i, c in enumerate(state, 1) if c])


if __name__ == "__main__":
    main()
