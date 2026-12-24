"""Compare the two exact threshold formulas with unreduced legal moves."""
from itertools import combinations

from subtraction import mex


def verify(odd, scale, positive_pass):
    maximum = max(odd)
    steps = tuple(scale * s for s in odd)
    reflected = {maximum + 1 - s for s in odd} == set(odd)
    tail = (scale * (maximum + reflected) + 1 if positive_pass
            else scale * (maximum + 1 + reflected))
    checked = scale * (4 * maximum + 6)
    g, h = [], []
    for x in range(checked + max(steps) + 1):
        options = [x - s for s in steps if s <= x]
        g.append(mex({g[y] for y in options}))
        values = {h[y] for y in options}
        if x > 0 and (options or positive_pass):
            values.add(g[x])
        h.append(mex(values))

        y, residue = divmod(x, scale)
        expected = (1 - y % 2 if residue and positive_pass
                    else 2 * (y in odd) if y % 2 else int(y > 0))
        assert g[x] == y % 2 and h[x] == expected, (odd, scale, x)
    bad = [x for x in range(max(steps), checked + 1)
           if h[x] != mex({h[x-s] for s in steps}) or h[x] != mex({h[x+s] for s in steps})]
    assert max(bad) + 1 == tail, (odd, scale, positive_pass, tail, bad)
    return checked + 1


def main():
    optional = tuple(range(3,16,2))
    groups = [(1, *extra) for size in range(len(optional) + 1)
              for extra in combinations(optional, size)]
    cases = 0
    positions = 0
    for odd in groups:
        for scale in range(1, 5):
            for mode in (False, True):
                positions += verify(odd, scale, mode)
                cases += 1
    print(f'{len(groups)} odd sets, {cases} games, {positions} pile heights; '
          'both exact thresholds and every value agree')


if __name__ == '__main__':
    main()
