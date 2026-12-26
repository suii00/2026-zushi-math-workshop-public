"""Direct distances for one or two cycles before a stem or a fork."""
from collections import Counter
from itertools import product
from check_cactus_apex_small import direct


def heads():
    kinds = ((0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3))
    for stem, number in product(range(3), (1, 2)):
        for arcs in product(kinds, repeat=number):
            edges = [(i, i+1) for i in range(stem)]
            end = stem+number+1
            for i, pair in enumerate(arcs, stem):
                for k in pair:
                    path = [i, *range(end, end+k), i+1]
                    edges.extend(tuple(sorted(e)) for e in zip(path, path[1:]))
                    end += k
            yield end, edges, stem+number


def check():
    counts = Counter()
    # All vertices added beyond the bridge satisfy the apex condition.
    # Their deletion of p leaves a single path.
    for n, edges, v in heads():
        p = n
        for size in range(3, min(7, 15-n)):
            tail = [(p+i, p+i+1) for i in range(1, size)]
            alpha = direct(p, edges)[0] + (size+1)//2
            for mask in range(1 << size):
                if mask.bit_count() < 3:
                    continue
                contacts = [(p, p+1+i) for i in range(size) if mask >> i & 1]
                order = p+size+1
                a, m, _ = direct(order, edges+[(v, p)]+tail+contacts)
                assert 5*(a+m-order) <= order
                counts['mandatory' if a > alpha else 'optional'] += 1

        # The two contacts have a common branch point y beyond the
        # bridge from v. The apex can meet the head as well.
        for left, right in product((0, 1), (-1, 0, 1)):
            if right > left:
                continue
            y = n
            h = edges+[(v, y)]
            last = y
            targets = []
            for k in (left, right):
                if k == -1:
                    targets.append(y)
                    continue
                arm = [y, *range(last+1, last+2+k)]
                h.extend(zip(arm, arm[1:]))
                targets.append(arm[-1])
                last = arm[-1]
            p = last+1
            if p+1 > 15:
                continue
            alpha, _, forced = direct(p, h)
            if not forced:
                continue
            for subset in ([], [v], [n-1], list(range(1, n))):
                a, m, _ = direct(p+1, h+[(i, p) for i in sorted(set(targets+subset))])
                if a != alpha:
                    continue
                assert 5*(a+m-p-1) <= p+1
                counts['fork'] += 1
    print(dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check()
