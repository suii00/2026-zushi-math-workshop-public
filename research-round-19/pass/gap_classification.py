"""Compare Zhang's cyclic words with exact states derived from heap zero."""
from collections import Counter
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-18' / 'pass'))
from reverse_mex import grundy_cycle, failures


def smallest_one(b, c):
    if b % 2:
        return '01' if c % 2 else '01'*(c//2) + '23'*((b-1)//2) + '2'
    k = b//2
    t, r = divmod(c, b+1)
    base = '01'*k + '2'
    if b == 2:
        return '012' if r else '012'*t + '3'
    if c == b+1:
        return '01'*k + '23'*k
    if r in (1, b):
        return base
    if r % 2:
        return base*(t+1) + '32'*((r-1)//2)
    short = '2' + '01'*(k-1)
    if r == b-2:
        return base*t + '01'*(k-1) + '2'
    if b == 4:
        return base*(t-1) + '012012'
    v = r//2
    if t+v >= k:
        return short * (k-v) + ('2'+'01'*k)*(t-k+v+1)
    if t+v == k-1:
        return short
    bridge = '2' + '32'*(k-v-t-1) + '01'*(v+t)
    return bridge + short*t + '2' + '01'*(v+t)


def zero_distances(word, a):
    period = len(word)
    return [(w, next(k for k in range(1, period+1) if word[(w-k*a) % period] == 0))
            for w, g in enumerate(word) if g == 0]


def rotations_equal(a, b):
    return len(a) == len(b) and a in b+b


def main():
    one, double = 0, 0
    one_even, double_hist = Counter(), Counter()
    for b in range(2, 70):
        for c in range(b+1, 141):
            moves = (1, b, c)
            prefix, word = grundy_cycle(moves)
            calculated = ''.join(map(str, word))
            predicted = smallest_one(b, c)
            assert rotations_equal(calculated, predicted), (moves, calculated, predicted)
            bad, tail, _ = failures(moves, prefix, word)
            assert not bad and not tail
            evens = [(w, d) for w, d in zero_distances(word, 1) if d >= 4 and d % 2 == 0]
            if evens:
                assert len(evens) == 1
                assert (b % 2 == 0 and c == b+1) or (b == 2 and c % 3 == 0)
                one_even['triggering rule sets'] += 1
            one += 1
    for a in range(1, 41):
        for c in range(2*a+1, 10*a+5):
            moves = (a, 2*a, c)
            prefix, word = grundy_cycle(moves)
            p = len(word)
            assert p == c+a or 3*a % p == 0
            ds = tuple(sorted({d for _, d in zero_distances(word, a)}))
            assert set(ds) <= {3, 4}
            bad, tail, _ = failures(moves, prefix, word)
            assert not bad and not tail
            double_hist[ds] += 1
            double += 1
    print('smallest move 1:', one, 'exact cycles match classified words and satisfy cyclic reverse mex')
    print('non-vacuous condition (a) counts:', dict(one_even))
    print('middle move twice smallest:', double, 'exact cycles; gap spectra:', dict(sorted(double_hist.items())))


if __name__ == '__main__':
    main()
