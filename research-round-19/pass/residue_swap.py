"""Check the cyclic example and its independently anchored recurrence."""
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-18' / 'pass'))
from reverse_mex import failures, grundy_cycle, mex


def digits(word):
    return ''.join(map(str, word))


def main():
    total = 0
    for t in range(1, 31):
        word = [0, 1, 2] * t + [3]
        p = len(word)
        for r in range(1, 11):
            moves = (1, 3*t, 2+r*p)
            for w, g in enumerate(word):
                for sign in (-1, 1):
                    assert g == mex(word[(w+sign*s) % p] for s in moves)
            condition, tail, _ = failures(moves, [], word)
            assert condition == [(0, 4, (1, 3))] and not tail
            initial, actual = grundy_cycle(moves)
            assert not failures(moves, initial, actual)[0]
            total += 1
    prefix, word = grundy_cycle((1,6,9))
    print('(1,6,9), true anchored preperiod:', len(prefix), digits(prefix), 'period:', digits(word))
    print(total, 'two-sided cyclic violations verified, each separate from anchored cycle')


if __name__ == '__main__':
    main()
