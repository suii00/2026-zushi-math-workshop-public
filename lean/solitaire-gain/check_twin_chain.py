"""TwinChain.md. Verify the extended play, the types and the separator count."""
from fractions import Fraction
from math import comb
from check_twin_series import TYPES
from check_example import jumps
from check_twin_growth import setup


def play(k, j):
    # Relabel old middle points starting at 8, then add j new middle points.
    p = k-6
    if p:
        _, _, masks = setup(k)
        naming = [0,1,2,*range(8,8+p),3,4,5]
        rows = {frozenset(naming[i] for i in range(k) if m >> i & 1)
                for m in masks}
    else:
        rows = {frozenset(i for i in range(k) if m >> i & 1) for m in TYPES}
        rows.add(frozenset([1,3]))  # the exceptional point 9 of SixHoles
    old = set(range(8,8+p))
    new = set(range(8+p,8+p+j))
    middle = old | new
    s = set(range(6)) | middle
    region = old | {2,3}
    edges = {(0,1),(0,2),(0,6),(1,7)}
    v = 8+p+j
    samples = {}
    eligible = set()
    for row in sorted(rows, key=sorted):
        # Two reserved singleton leaves at each old point.
        copies = 1 if not p and row == {1,3} else k
        samples[row] = []
        for i in range(copies):
            samples[row].append(v)
            neighbours = set(row)
            if row <= region and (len(row) > 1 or i >= 2):
                neighbours |= new
                eligible.add(v)
            assert any(neighbours <= g for g in
                       [region | new, {1,2,3}, {0,1}, {1,4}, {4,5}])
            edges.update((a,v) for a in neighbours)
            v += 1
    assert len(eligible) == k*(2**(k-4)-1)-2*(k-4) > j
    path = jumps(edges)
    duo = samples[frozenset(region)][:2]
    b = samples[frozenset([1,2,3] if p else [1,3])][0]
    c = samples[frozenset([1,4])][0]
    e = samples[frozenset([4,5])][0]
    seq = [(0,2,duo[0])]
    for i,u in enumerate(sorted(middle)):
        seq.append((duo[i%2],u,duo[1-i%2]))
    seq.extend([(duo[len(middle)%2],3,b), (b,1,c), (c,4,e), (5,e,4)])
    assert all(s.intersection(edge) for edge in edges)
    for a,b,c in seq:
        assert (a,b,c) in path and {a,b} <= s and c not in s
        s ^= {a,b,c}
    assert s == {4}


def count(t,e):
    for n in range(41):
        for r in range(n+1):
            grouped = sum(comb(a+e-1,e-1)*comb(n-a+t-e-1,t-e-1)
                          for a in range(r,n+1))
            bars = sum(comb(r+e-1,i)*comb(n-r+t-e,t-1-i) for i in range(e))
            assert grouped == bars
    return Fraction(sum(comb(t-1,i) for i in range(e)), 2**(t-1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in [6,7,8]:
        for j in range(1,6):
            play(k,j)
        t = 8*k-39
        e = 2**(k-4)-1
        print("half", k, t, e, count(t,e))
