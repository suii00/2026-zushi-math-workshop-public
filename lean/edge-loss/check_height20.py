"""Small independent checks for Height20.md using integer pairs a*phi+b."""
from itertools import product


def nonpositive(a, b):
    t = a + 2*b
    if a > 0:
        return t < 0 and 5*a*a <= t*t
    return t <= 0 or t*t <= 5*a*a


def lift(w, z):
    occ, out = 1, []
    for c in w:
        if c == 'R':
            if occ:
                out.append('E')
            occ = 1
        else:
            if not occ:
                out.append('F')
            if c == 'F':
                out.append('S')
            elif c == 'E':
                out.append('R')
            else:
                assert c == 'S'
            occ = 0
    if z != occ:
        out.append('F' if z else 'E')
    return ''.join(out)


def inner(w):
    return sum(c == 'R' and w[i-1] != 'R'
               for i, c in enumerate(w.rstrip('R')) if i)


def check_three():
    terms = {}
    tested = 0
    for f, k, j, u, z in product(range(7), range(7), range(7), range(7), range(2)):
        if j > f or (f and not j+k) or j*z:
            continue
        b = 1 + j + 3*k + 2*f + 2*u
        if not (f+k+u+z):
            b = 2  # unselected star root needs a child
        if f:
            x = 'R' + 'E'*u + 'F' + 'RF'*(f-1) + 'R'*k
            w = 'E' + 'RF'*u + 'S'*f + 'E'*(k-z)
        elif u:
            x = 'R'*k + 'E'*u
            w = 'E'*k + 'RF'*(u-1) + 'R' + 'F'*z
        else:
            x = 'R'*k
            w = 'E'*(k+1-z)
        assert lift(x, z) == w
        kind = -1 if w == "E" else 0 if f or w.startswith('EE') else 1 if w in ('RF', 'RFR', 'RFRF') else 2
        cost = 1 if kind == -1 else 2 if kind < 2 else 0
        p = w.count('F') + w.count('E')
        q = len(w) - p - 2*inner(w)
        assert nonpositive(p-b+cost, q+b-2*cost), (f,k,j,u,z,b,x,w,p,q,cost)
        if f+k+u <= 5:
            terms[(w, kind)] = min(terms.get((w, kind), 1000), b)
        tested += 1
    print("height three", tested)
    return [(w, k, b) for (w, k), b in terms.items()]


def check_four(terms):
    tested = 0
    for t in (1, 2, 3):
        for items in product(terms, repeat=t):
            ordered = sorted(items, key=lambda item: item[1])
            e = sum(k <= 0 for _, k, _ in ordered)
            only_e = all(k != 0 for _, k, _ in ordered)
            r = sum(k == 1 for _, k, _ in ordered)
            w = ''.join(s for s, _, _ in ordered)
            b = 1 + sum(n for _, _, n in ordered)
            assert inner(w) >= sum(inner(s) for s, _, _ in ordered) + r - (not e and r > 0)
            for z in (0, 1):
                v = lift(w, z)
                assert inner(v) >= e-1-only_e
                p = v.count('F') + v.count('E')
                q = len(v) - p - 2*inner(v)
                assert nonpositive(50*p, 50*q-53*b)
                tested += 1
    print("height four", tested)


if __name__ == '__main__':
    check_four(check_three())
