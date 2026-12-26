"""Independent contact-set checks using direct move distances at p."""
from collections import Counter
from itertools import product
from check_tricyclic_contact_small import examples, independent
from check_cactus_apex_small import direct


def verify():
    counts = Counter()
    for n, edges in examples():
        if n > 4:
            continue
        stable = independent(n, edges)
        alpha = max(z.bit_count() for z in stable)
        choices = [s for s in stable if s.bit_count() == alpha]
        masks = range(1, 1 << n)
        avoid = {v: any(not v & s for s in choices) for v in masks}
        for i, j in product((1, 2, 3), repeat=2):
            # The two paths have i and j vertices and are rooted at 0 and i.
            start = i+j
            fixed = [(k, k+1) for k in range(start-1) if k != i-1]
            fixed.append((0, i))
            fixed.extend((start+min(a, b), start+max(a, b)) for a, b in edges)
            for x, y in product(masks, repeat=2):
                h = j % 2 and avoid[y]
                r = i % 2 and avoid[x]
                if y.bit_count() == 1:
                    continue
                if y.bit_count() > 2 and (h or (j == 1 and not r)):
                    continue
                board = fixed + [(0, start+k) for k in range(n) if x >> k & 1]
                board.extend((i, start+k) for k in range(n) if y >> k & 1)
                a, m, mandatory = direct(start+n, board)
                assert a == alpha+i//2+j//2+max(h, r)
                assert mandatory == (r and not h)
                assert 5*(a+m-start-n) <= start+n
                counts[y.bit_count()] += 1
    print("tests by number of q contacts", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    verify()
