"""Exact eventual Grundy cycles and Larsson–Manabe–Miyadera §4.1 checks."""
import argparse
from itertools import combinations


def grundy_cycle(moves):
    values, seen = [], {}
    window = max(moves)
    while True:
        n = len(values)
        if n >= window:
            state = bytes(values[-window:])
            if state in seen:
                start = seen[state]
                word = values[start:]
                while start and values[start - 1] == values[start - 1 + len(word)]:
                    start -= 1
                return values[:start], values[start:start + len(word)]
            seen[state] = n
        values.append(mex(values[n - a] for a in moves if n >= a))


def mex(options):
    used = set(options)
    return next(g for g in range(len(used) + 1) if g not in used)


def failures(moves, prefix, word):
    a, _, c = moves
    period = len(word)

    def residue(n):
        return word[(n - len(prefix)) % period]

    def actual(n):
        return prefix[n] if n < len(prefix) else residue(n)

    condition = []
    reverse_tail = []
    for w in range(len(prefix), len(prefix) + period):
        if residue(w) == 0:
            distance = next(k for k in range(1, period + 1) if residue(w - k*a) == 0)
            right = (residue(w + c - a), residue(w + c - 3*a))
            if distance >= 4 and distance % 2 == 0 and (right[0] == 0 or right[1] != 0):
                condition.append((w, distance, right))
        target = mex(residue(w + s) for s in moves)
        if residue(w) != target:
            reverse_tail.append((w, residue(w), target))
    reverse_prefix = []
    for w, g in enumerate(prefix):
        target = mex(actual(w + s) for s in moves)
        if g != target:
            reverse_prefix.append((w, g, target))
    return condition, reverse_tail, reverse_prefix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    args = parser.parse_args()
    first = {}
    total = additive = additive_gaps = 0
    triples = ((a, b, c) for c in range(3, args.bound + 1)
               for a, b in combinations(range(1, c), 2))
    for moves in triples:
        total += 1
        is_additive = moves[0] + moves[1] == moves[2]
        additive += is_additive
        prefix, word = grundy_cycle(moves)
        bad, tail, early = failures(moves, prefix, word)
        if is_additive:
            a, b, _ = moves
            for w, value in enumerate(word):
                if value != 0:
                    continue
                distance = next(k for k in range(1, len(word) + 1)
                                if word[(w - k*a) % len(word)] == 0)
                if distance >= 4:
                    assert word[(w + b) % len(word)] != 0
                    assert (word[(w + b - 2*a) % len(word)] == 0) == (distance % 2 == 0)
                    additive_gaps += 1
        if prefix and not tail:
            assert early and early[-1][0] == len(prefix) - 1
        for verdict, failed in (
            ('Conj 1, whole word', bool(bad) != bool(tail or early)),
            ('Conj 1, eventual word', bool(bad) != bool(tail)),
            ('Conj 2', is_additive and bool(bad)),
            ('whole vs eventual reverse-mex', bool(tail) != bool(tail or early)),
        ):
            if failed and verdict not in first:
                first[verdict] = (moves, prefix, word, bad, tail, early)
    print(f'{total} triples, largest move ≤ {args.bound}, including {additive} additive triples')
    print(f'{additive_gaps} additive zero gaps of length >= 4 checked including odd gaps')
    for verdict in ('Conj 1, whole word', 'Conj 1, eventual word', 'Conj 2',
                    'whole vs eventual reverse-mex'):
        print(f'{verdict}: {first.get(verdict, "no witness")}')


if __name__ == '__main__':
    main()
