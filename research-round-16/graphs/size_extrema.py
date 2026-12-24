"""Replay exact lower witnesses and the scalar upper obstructions for several sizes."""
from collections import Counter

from balanced_gossip import balanced_schedule, upper
from gossip_bounds import check_schedule, west12
from half_integral_gossip import schedule
from size_flow import profiles


def lower(n):
    if n == 17:
        return [(v, v ^ (1 << i)) for i in range(5) for v in range(n) if v < v ^ (1 << i) < n]
    if n == 21:
        # Restricted West schedules on 10+11 people, then a cross matching.
        calls = []
        for start, removed in [(0, {2, 3}), (10, {2})]:
            remap = {v: start + i for i, v in enumerate(sorted(set(range(12)) - removed))}
            calls.extend((remap[a], remap[b]) for a, b in west12() if a in remap and b in remap)
        return calls + [(i, i + 10) for i in range(10)]
    if n == 23:
        original = balanced_schedule(3, 8)
    elif n == 27:
        _, original, _ = schedule(7)
    else:
        raise ValueError(n)
    degrees = Counter(v for edge in original for v in edge)
    removed = min(degrees, key=degrees.get)
    remap = {v: i for i, v in enumerate(sorted(set(range(n + 1)) - {removed}))}
    return [(remap[a], remap[b]) for a, b in original if removed not in (a, b)]


def main():
    for n, target in [(17, 34), (21, 45), (23, 51), (27, 63), (35, 89)]:
        assert int(upper(n)) == target
        terminal, stats = profiles(n, target, all_profiles=True)
        print(n, target, len(terminal), *stats)
        if n == 17:
            observed = set()
            for state in terminal:
                deficits = tuple(sorted(n - i for i, c in enumerate(state, 1) for _ in range(c) if i < n))
                observed.add(deficits)
            assert observed == {(1, 1, 5), (1, 1, 6)}
            print("forward and reverse both have exactly 3 deficient endpoints", sorted(observed))
        else:
            assert not terminal
        if n != 35:
            calls = lower(n)
            assert len(calls) == target - 1
            reached = check_schedule(range(n), calls)
            print("verified edges", len(calls), "reached ordered pairs", reached)


if __name__ == "__main__":
    main()
