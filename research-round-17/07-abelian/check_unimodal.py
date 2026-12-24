"""Independent checks of the bounds in unimodal.md, using only Python stdlib."""
from collections import Counter, defaultdict
from itertools import groupby, product
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")


def check_crossing(word, width, h, expected):
    """Check the actual centre and both endpoint parities in section 4."""
    if word.count('aa') == 0:
        raise AssertionError(word)
    lo, hi = word.index('aa'), word.rindex('aa') + 2
    inner = word[lo:hi]
    d = len(inner)
    assert len(inner.split('b')) == h and all(len(x) >= 2 for x in inner.split('b'))
    assert lo >= width and len(word) - hi >= width
    prefix = [0]
    for c in word:
        prefix.append(prefix[-1] + (1 if c == 'a' else -1))
    def f(t):
        return prefix[lo + t] - prefix[lo]
    delta = f(d)
    centre = next(t for t in range(1, d) if f(t) == delta // 2)
    assert abs(2*centre - d) <= 2*h - 1
    hits = 0
    for half in range(max(centre, d-centre)+2, min(centre, d-centre)+width+1):
        left, right = centre-half, centre+half
        if left == -2 and right == d+2:
            continue
        total = f(left) + f(right)
        assert total == (delta if delta % 2 == 0 else delta-1+2*(left % 2))
        if total == 2*f(centre):
            factor = word[lo+left:lo+right]
            assert square_key(factor) == 'other'
            assert factor[:half].count('a') == factor[half:].count('a')
            hits += 1
    assert hits >= expected

def unimodal(seq):
    return all(x <= y for x, y in zip(seq, seq[1:])) or (
        bool(seq) and seq[-1] <= seq[-2] and unimodal(seq[:-1])
    )

def all_squares(word):
    pref = [0]
    for c in word:
        pref.append(pref[-1] + (c == 'a'))
    return {word[start:start + 2*k]
            for start in range(len(word))
            for k in range(1, (len(word) - start)//2 + 1)
            if pref[start] + pref[start + 2*k] == 2 * pref[start + k]}

def square_key(s):
    runs = [(c, len(list(g))) for c, g in groupby(s)]
    if len(runs) == 1:
        return 'pure'
    if len(runs) == 3:
        assert runs[0] == runs[-1]
        return tuple(dict(runs)[c] for c in 'ab')
    sizes = [(set(v for a, v in runs[1:-1] if a == c)) for c in 'ab']
    if any(len(z) != 1 for z in sizes):
        return 'other'
    return tuple(next(iter(z)) for z in sizes)

def inspect(r):
    if len(r) < 2:
        assert len(all_squares('a'*r[0])) == r[0]//2 >= r[0]//4
        return 'pure'
    maxima = [max(r[c::2]) for c in (0, 1)]
    peaks = [i for i, x in enumerate(r) if x == maxima[i%2]]
    i, j = min(((a, b) for a, b in zip(peaks, peaks[1:]) if (a-b)%2),
               key=lambda x: (x[1]-x[0], x[0]))
    letters = 'ab' if i%2 == 0 else 'ba'
    word = ''.join(letters[x%2]*v for x,v in enumerate(r))
    A, B = r[i], r[j]
    charges = defaultdict(lambda: [0,0,0])
    for z, ids in enumerate([range(i-1), range(i,j-2,2), range(j-1,len(r)-3)]):
        for t in ids:
            a,b,c,d = r[t:t+4]
            tag = (c,b) if (t-i)%2 == 0 else (b,c)
            charges[tag][z] += [a,b+c,d][z]
    E = sum(r[t] for t in (i-1, i, j, j+1) if 0 <= t < len(r))
    assert E + sum(map(sum,charges.values())) == len(word)
    assert E <= 2*A+2*B-1
    squares = all_squares(word)
    count = Counter(map(square_key,squares))
    assert count['pure'] == A//2+B//2
    assert len(squares) >= len(word)//4
    triple = [key for key,c in charges.items() if all(c)]
    assert len(triple) <= 1
    for key, weight in charges.items():
        assert 2 * count[key] >= max(weight), (r,key,weight,count)
    if not triple:
        return 'no triple'
    H = triple[0]
    p,q = H
    X,Z,Y = charges[H]
    assert (r[i-1],r[i+1],r[j-1],r[j+1]) == (q,q,p,p)
    assert A > p and B > q
    def slack(key):
        return 4*count[key]-sum(charges[key])
    assert slack((A,q)) >= p and slack((p,B)) >= q
    if p+q >= 3:
        assert slack(H) >= -p-q
        return 'large triple'
    totals = []
    for c in 'ab':
        levels = Counter(v for t,v in enumerate(r) if v > 1 and letters[t%2] == c)
        for D,k in levels.items():
            tag = (D,1) if c == 'a' else (1,D)
            assert slack(tag) >= k, (r,tag,k,slack(tag))
        totals.append(sum(levels.values()))
    J = max(0,min(X,Y,Z)//2-min(totals))
    assert count['other'] >= J, (r,J,count)
    oriented = word if totals[0] <= totals[1] else word[::-1].translate(str.maketrans("ab","ba"))
    check_crossing(oriented, min(X,Y,Z), min(totals), J)
    return 'alternating triple' if not J else 'crossing needed'

def tests():
    # Every length through 16. Swapping letters preserves both the theorem
    # and the exact square count, so always choose the first letter as 'a'.
    for n in range(1,17):
        for bits in product((0,1),repeat=n-1):
            runs = [1]
            for cut in bits:
                if cut:
                    runs.append(1)
                else:
                    runs[-1] += 1
            if all(unimodal(runs[c::2]) for c in (0,1)):
                yield runs
    # Both large humps separated by a constant valley in each tested word.
    # Each hump is a change in one color only, with random plateaus.
    rng = Random(1707)
    for j in range(1250):
        p,q = (1,1) if j%2 else (rng.randint(1,3),rng.randint(2,4))
        def hump(base):
            a = [base+rng.randint(1,5) for _ in range(rng.randint(1,4))]
            b = [base+rng.randint(1,5) for _ in range(rng.randint(1,4))]
            return sorted(a)+sorted(b,reverse=True)
        left,mid,right = [rng.randint(3,14) for _ in range(3)]
        yield ([p,q]*left + [y for x in hump(p) for y in (x,q)] +
               [p,q]*mid + [y for x in hump(q) for y in (p,x)] +
               [p,q]*right)

if __name__ == '__main__':
    print(Counter(inspect(r) for r in tests()))
