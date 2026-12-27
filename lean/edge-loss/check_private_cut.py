"""PrivateCut.md. Read the verified rows and test the four scores."""

from collections import Counter
import sys

from check_rank_three_small import WORDS
from check_root_bundles import read_rows


def f(v, word, star=True):
    return v[1+2*WORDS.index(word)+star]


def scores(v):
    d, u, dd, dl, du, uc, ul = (f(v, k) for k in ("D", "U", "DD", "DL",
                                                "DU", "UC", "UL"))
    base = max(d, u, dd, dl-5, du+5, uc-5, ul)
    once = max(base, d+5, dd+5, dl)
    return base, once, max(once, dd+10), max(base, u+5)


def other(v):
    return max(f(v, w, False)-5*(w.count("C")+w.count("L")-w.count("U"))
               for w in WORDS if w and w != "U")


def check(rows):
    assert len(rows) == 4412
    large = [r for r in rows if r[1] == -1000]
    assert len(large) == 4411
    for t in (0, 1):
        use = [r for r in large if r[0] == t]
        print('bit', t, len(use), 'minimum', *map(min, zip(*map(scores, use))),
              'other', min(map(other, use)))
        assert all(other(v) >= -1 for v in use)
        low = Counter()
        for v in use:
            a, b, c, d = scores(v)
            if not t:
                assert a >= -2 and b >= 1
                if a == -2:
                    assert d >= 3 and f(v, 'D', False) >= 3
            else:
                assert a >= -5 and b >= -3
                if a == -5:
                    assert b >= 0 and d >= 0
                if b <= -2:
                    assert c >= 2 and d >= 2
            if a == (-5 if t else -2) or b <= -2:
                low[a, b, c, d, f(v, 'D', False)] += 1
        print('weak', sorted(low.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    check(read_rows(sys.stdin))
    assert len(read_rows(sys.stdin)) == 1230
    assert not sys.stdin.read().strip()
