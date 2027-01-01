"""Finite checks for Profile.md. Standard library only. Run with assertions."""

from collections import Counter
from itertools import product


def check_cutoff(s, w, counts):
    # Use all factors directly. No suffix array or periodicity assumption.
    n = len(s)
    h = w
    while h <= n:
        windows = [s[i:i+h] for i in range(n-h+1)]
        d = len(set(windows))
        if 8*d < h:
            break
        h *= 2
    if 2*h > n:
        return
    shifts = {b-a for a in range(d) for b in range(a+1, d+1)
              if windows[a] == windows[b]}
    assert shifts
    for step in shifts:
        assert s[d:n-d-step] == s[d+step:n-d]
        q, r = divmod(n-2*d, step)
        assert s[:d] + s[d:d+step]*q + s[d:d+r] + s[n-d:] == s
    counts['cutoffs'] += 1
    counts['shifts'] += len(shifts)


def verify_history(x, start, word, history):
    # Each row gives all input tokens and boundaries of the actual finite parse.
    # Recover both preimages backwards and test every periodic neighbourhood.
    next_row = (x,)
    width = len(word[x])
    for row, pos, a, rank in reversed(history):
        u, v, w = (pos.index(start+i*width) for i in range(3))
        d = row[u:v]
        assert d and d == row[v:w]
        ends = set()
        offset = 0
        for z in next_row:
            offset += len(word[z])
            ends.add(offset)
        offset = 0
        for i, z in enumerate(d):
            offset += len(word[z])
            left, right = d[i-1], d[(i+1) % len(d)]
            if rank is None:
                keep = not (z == right and len(word[z]) <= a)
            else:
                keep = (z not in rank or right not in rank
                        or rank.get(left, -1) > rank[z] < rank[right])
            assert keep == (offset in ends)
        next_row = d
    assert ''.join(word[z] for z in next_row) == word[x]


def check_windows(s, w, roots, counts):
    groups = {}
    for base, top in roots.items():
        k, start = top
        p = len(base)
        if p*k <= w:
            continue
        q = k // max(1, w//p)
        v = w
        charges = 0
        while v <= p*k:
            if 4*p <= v:
                groups.setdefault(v, []).append((base, start, k))
                charges += 1
            v *= 2
        assert q.bit_length() <= 4 + charges
        counts['roots'] += 1
    for v, items in groups.items():
        seen = set()
        for base, start, k in items:
            p = len(base)
            end = start+p*k
            while end < len(s) and s[end] == s[end-p]:
                end += 1
            for r in range((v+1)//2, v):
                window = s[end-r:end-r+v].ljust(v, '#')
                assert window not in seen
                seen.add(window)
                assert next(i for i in range(p, v)
                            if window[i] != window[i-p]) == r
                counts['padded'] += '#' in window
        assert len(seen) == (v//2)*len(items)
        counts['windows'] += len(seen)


def parse(s, mode, widths, counts):
    word = sorted(set(s))
    row = tuple(word.index(c) for c in s)
    history = []
    classes, roots = {}, {}
    num = den = 1
    while len(row) > 1:
        assert num <= 8*len(s)*den
        a = num // den
        for join in (False, True):
            pos = [0]
            for x in row:
                pos.append(pos[-1]+len(word[x]))
            assert pos[-1] == len(s)
            cuts = [0]
            rank = None
            if join:
                active = sorted({x for x in row if len(word[x]) <= a})
                if mode == 1 or (mode == 2 and (len(history)//2) % 2):
                    active.reverse()
                rank = {x: i for i, x in enumerate(active)}
            for i in range(1, len(row)):
                x, y = row[i-1:i+1]
                if not join:
                    keep = x != y or len(word[x]) > a
                elif x not in rank or y not in rank:
                    keep = True
                else:
                    assert x != y
                    keep = (i >= 2 and row[i-2] in rank
                            and rank[row[i-2]] > rank[x] < rank[y])
                if keep:
                    cuts.append(i)
            cuts.append(len(row))
            new, ids = [], {}
            for lo, hi in zip(cuts, cuts[1:]):
                children = row[lo:hi]
                x = row[lo]
                k = hi-lo
                if k == 1:
                    new.append(x)
                    continue
                if not join:
                    assert children == (x,)*k
                    verify_history(x, pos[lo], word, history)
                    base = word[x]
                    turns = {base[i:]+base[:i] for i in range(len(base))}
                    assert len(turns) == len(base)
                    old = classes.setdefault(min(turns), (len(history), x))
                    assert old == (len(history), x)
                    roots[base] = max(roots.get(base, (0, 0)), (k, pos[lo]))
                    counts['runs'] += 1
                    counts['squares'] += k == 2
                    counts['edge'] += lo == 0 or hi == len(row)
                if children not in ids:
                    ids[children] = len(word)
                    word.append(s[pos[lo]:pos[hi]])
                new.append(ids[children])
            history.append((row, pos, a, rank))
            row = tuple(new)
        num *= 4
        den *= 3
    assert word[row[0]] == s
    for w in widths:
        check_windows(s, w, roots, counts)
    counts['parses'] += 1


def digits(q):
    # A unary SLP, evaluated on lengths. A rule is always a sum of two
    # previously built positive lengths. Track height separately.
    ell = q.bit_length()
    b = max(1, (ell.bit_length()-1)//2)
    table = [(1, 0)]
    for _ in range(1, ell):
        n, h = table[-1]
        table.append((2*n, h+1))
    extra = 0

    def add(a, c):
        nonlocal extra
        if not a:
            return c
        extra += 1
        return (a[0]+c[0], 1+max(a[1], c[1]))

    buckets = {}
    for i in range(0, ell, b):
        d = (q >> i) % (1 << b)
        if d:
            buckets[d] = add(buckets.get(d), table[i])
    result = None
    for d, u in buckets.items():
        v = u
        for j in range(d.bit_length()-2, -1, -1):
            v = add(v, v)
            if (d >> j) & 1:
                v = add(v, u)
        result = add(result, v)
    assert result[0] == q
    assert extra <= (ell+b-1)//b + (2*b+1)*((1 << b)-1)
    return b, result[1], extra


def check_decode():
    cases, ambiguous = 0, set()
    for sigma, k in product(range(2, 5), range(1, 4)):
        codes = ['001'+''.join(str(d)+'1' for d in ds)
                 for ds in product(range(sigma), repeat=k)]
        w = len(codes[0])
        v = [0, 1, 0, len(codes)-1, 0]
        text = ''.join(codes[d] for d in v)
        assert [i for i in range(len(text)) if text.startswith('00', i)] == [
            i*w for i in range(len(v))]
        phases = {}

        def complete(lo, hi):
            return v[(lo+w-1)//w:hi//w]

        for lo in range(len(text)-2*w+1):
            for hi in range(lo+2*w, len(text)+1):
                phase = (-text[lo:hi].index('00')) % w
                assert phase == lo % w
                for cut in range(lo+1, hi):
                    out = complete(lo, cut)
                    start = cut-cut % w
                    if lo <= start < cut and start+w <= hi:
                        out.append(codes.index(text[start:start+w]))
                    out += complete(cut, hi)
                    assert out == complete(lo, hi)
                    for u, z in ((lo, cut), (cut, hi)):
                        if z-u < 2*w:
                            token = text[u:z]
                            if phases.setdefault(token, u % w) != u % w:
                                ambiguous.add((sigma, k, token))
                    cases += 1
    return cases, len(ambiguous)


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    counts = Counter()

    def check(s):
        sigma = max(2, len(set(s)))
        widths = [w for w in range(1, len(s).bit_length()) if sigma**w <= len(s)]
        for w in widths:
            check_cutoff(s, w, counts)
        for mode in range(3):
            parse(s, mode, widths, counts)
        counts['strings'] += 1

    for letters, last in [('01', 11), ('012', 7)]:
        for length in range(2, last+1):
            for chars in product(letters, repeat=length):
                check(''.join(chars))
    for base in ['0', '01', '001', '01001', '0120211']:
        for prefix, suffix in [('', ''), ('2', '1'), ('1002', '220')]:
            check(prefix + base*256 + suffix)
        check('3'.join((base[i:]+base[:i])*16 for i in range(len(base))))
    print('parse', *sorted(counts.items()))
    tests = list(range(1, 8193))
    for n in [15, 16, 17, 63, 64, 65, 255, 256, 257, 1023, 1024, 1025]:
        tests.extend([(1 << n)-1, 1 << n, (1 << n)+1, ((1 << n)-1)//3])
    print('digits', len(tests), *map(max, zip(*(digits(q) for q in tests))))
    print('decode', *check_decode())


if __name__ == '__main__':
    main()
