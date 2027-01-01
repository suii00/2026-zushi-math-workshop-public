"""Finite checks for the factor counts in Decay.md. Requires assertions."""

from itertools import product


def profile(word):
    """All p(h) from a suffix automaton, without sorting suffixes."""
    trans, link, size = [{}], [-1], [0]
    last = 0
    for c in word:
        cur = len(trans)
        trans.append({})
        size.append(size[last]+1)
        link.append(0)
        state = last
        while state >= 0 and c not in trans[state]:
            trans[state][c] = cur
            state = link[state]
        if state >= 0:
            to = trans[state][c]
            if size[to] == size[state]+1:
                link[cur] = to
            else:
                copy = len(trans)
                trans.append(trans[to].copy())
                link.append(link[to])
                size.append(size[state]+1)
                while state >= 0 and trans[state].get(c) == to:
                    trans[state][c] = copy
                    state = link[state]
                link[cur] = link[to] = copy
        last = cur
    p = [0]*(len(word)+2)
    for state in range(1, len(trans)):
        p[size[link[state]]+1] += 1
        p[size[state]+1] -= 1
    for h in range(1, len(word)+1):
        p[h] += p[h-1]
    return p[:-1]


def suffix_profile(word):
    """Independent comparator using a doubling suffix array and adjacent LCPs."""
    n = len(word)
    if n < 2:
        return [0, 1][:n+1]
    order = list(range(n))
    ranks = list(word)
    width = 1
    while width < n:
        pairs = [(ranks[i], ranks[i+width] if i+width < n else -1)
                 for i in range(n)]
        order.sort(key=pairs.__getitem__)
        ranks = [0]*n
        for i in range(1, n):
            a, b = order[i-1], order[i]
            ranks[b] = ranks[a] + (pairs[a] != pairs[b])
        if ranks[order[-1]] == n-1:
            break
        width *= 2
    by_lcp = [0]*(n+1)
    common = 0
    for i, r in enumerate(ranks):
        if not r:
            common = 0
            continue
        j = order[r-1]
        while (i+common < n and j+common < n
               and word[i+common] == word[j+common]):
            common += 1
        by_lcp[common] += 1
        common = max(0, common-1)
    p = [0]*(n+1)
    duplicates = 0
    for h in range(n, 0, -1):
        duplicates += by_lcp[h]
        p[h] = n-h+1-duplicates
    return p


def sparse(length, label):
    # Disjoint pairs. The longer blocks begin with the second symbol.
    out = [2*label]*length
    start = 1
    while 2*start <= length:
        out[start-1+((3*label+7) % start)] += 1
        start *= 4
    assert all(count <= 2*h for h, count in enumerate(profile(out)))
    return out


def witness(beta, sigma, multiplicities, budget):
    blocks = []
    for j, count in enumerate(multiplicities):
        for _ in range(count):
            blocks.append(sparse(2**(2**j-1), len(blocks)))
    v = [c for block in blocks for c in block]
    m = len(blocks)
    k = 1
    while sigma**k < 2*m:
        k += 1
    w = 2*k+3

    def code(c):
        digits = [1]
        for _ in range(k):
            c, d = divmod(c, sigma)
            digits.extend([d, 1])
        assert c == 0
        return [0, 0]+digits[::-1]

    # Fill with a repeated symbol before coding. Truncate inside the last code.
    extended = v + [v[0]]*(7*len(v)+3)
    n = w*(8*len(v)+1)-1
    assert 2 <= sigma <= budget <= n
    s = [digit for c in extended for digit in code(c)][:n]
    assert len(s) == n and all(0 <= c < sigma for c in s)
    assert [i for i in range(n-1) if s[i] == s[i+1] == 0] == list(range(0, n, w))
    pv, ps = profile(extended), profile(s)
    assert pv == suffix_profile(extended)
    assert ps == suffix_profile(s)
    worst, witness_h = 0, 0
    for u, value in enumerate(pv[1:], start=1):
        # Short blocks pay by starting position. Others pay up to 3u.
        assert value <= 1+sum(len(b) if len(b) < u else 3*u for b in blocks)
    for h, value in enumerate(ps[1:], start=1):
        assert value <= sum(pv[(t+h+w-1)//w] for t in range(w))
        # Integer upper rounding even for non-dyadic h.
        scale = 1+(h-1).bit_length()
        needed = (value * scale**beta + h-1)//h
        if needed > worst:
            worst, witness_h = needed, h
    print('encoded', beta, sigma, n, w, ps[1], budget, worst, witness_h)
    assert worst <= budget
    if (beta, sigma) == (2, 2):
        # A smaller constant fails even before rounding the logarithm up.
        assert ps[19] == len({tuple(s[i:i+19]) for i in range(n-18)})
        assert ps[19]*5**2 > 2048*19
        print('obstruction', 19, ps[19], 2048)


def check_rigid(word):
    out = {c: set() for c in word}
    for a, b in zip(word, word[1:]):
        out[a].add(b)
    s = len(out)
    if sum(map(len, out.values())) > s:
        return 0
    forks = [c for c in out if len(out[c]) > 1]
    if forks:
        assert len(forks) == 1 and len(out[forks[0]]) == 2
        positions = [i for i, a in enumerate(word) if a == forks[0]]
        first, second = positions[:2]
        end = positions[-1]
        copies = len(positions)-1
    else:
        if len(word) == s:
            return 1
        second = next(i for i, c in enumerate(word) if c in word[:i])
        first = word.index(word[second])
        copies = (len(word)-first)//(second-first)
        end = first+copies*(second-first)
    a, b, c = word[:first], word[first:second], word[end:]
    assert max(len(a), len(b), len(c)) <= s
    assert word == a+b*copies+c
    return 1


def check_one_less(word, p):
    c = 128
    if len(set(word)) != 2:
        return 0
    if any((1+(h-1).bit_length())*p[h] > (c//32)*h
           for h in range(1, len(word)+1)):
        return 0
    for extra in (0, 1):
        s = list(range(2, c-1))
        for x in word:
            s.extend([x, 0])
        s.extend([0]*extra)
        ps = profile(s)
        assert len(s) >= c and ps[1] == c-1 and ps[2] <= c
        for h in range(1, len(s)+1):
            # ceil(log2(h**6))/6 bounds log2(h) from above.
            assert (6+(h**6-1).bit_length())*ps[h] <= 6*c*h
    return 2


def main():
    trials = rigid = one_less = 0
    for alphabet, stop in [(2, 10), (3, 7)]:
        for n in range(1, stop+1):
            for word in product(range(alphabet), repeat=n):
                p = profile(word)
                assert suffix_profile(word) == p
                for h in range(1, n+1):
                    assert p[h] == len({word[i:i+h] for i in range(n-h+1)})
                rigid += check_rigid(word)
                if alphabet == 2:
                    one_less += check_one_less(word, p)
                trials += 1
    print('direct', trials, 'rigid', rigid, 'one-less', one_less)
    for sigma in [2, 4, 16]:
        witness(1, sigma, (16, 8, 4, 2), 512)
        witness(2, sigma, (64, 16, 4, 1), 4096)
        witness(3, sigma, (8, 1, 0, 1), 4096)


if __name__ == '__main__':
    main()
