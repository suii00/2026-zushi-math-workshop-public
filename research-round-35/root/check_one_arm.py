"""OneArm.md. Test the two mixed estimates with an extra white on one side."""
from itertools import product

from check_three import positions, scores, variants


def check(a, b):
    new = 6 + 2 * (a + b)
    tests = tight = 0
    for ea, u, sa, pa in variants(4, a):
        for eb, v, sb, pb in variants(5 + 2 * a, b):
            base = [(0, 1), (1, 2), (2, 3), (3, u), (3, v)] + ea + eb
            adj = positions(new, base)
            f, m, w, r = scores(adj, *pa)
            _, _, d, t = scores(adj, *pb)
            assert a + 1 <= w + r and b + 1 <= d + t
            assert w <= f and r <= m
            lower = 2 + max(f + t, m + d)
            between = list(product(sa, sb))
            near = [1, 3] + sb
            for mask in range(1 << len(between)):
                edges = base + [e for i, e in enumerate(between) if (mask >> i) & 1]
                for side in range(4, 1 << len(near)):
                    extra = [(new, x) for i, x in enumerate(near) if (side >> i) & 1]
                    adj = positions(new + 1, edges + extra)
                    _, total, _, _ = scores(adj, (1 << (new + 1)) - 1, 1, 0, [])
                    assert total >= lower
                    tests += 1
                    tight += total == lower
    print("arms", a, b, tests, tight)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for sizes in ((1, 1), (1, 2), (2, 1)):
        check(*sizes)
