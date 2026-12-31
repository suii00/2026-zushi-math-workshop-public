"""End-to-end finite tests for Paper.md, including explicit grammar expansion."""

from collections import Counter
from itertools import product

from check_order import choose, terms, windows


def complexity(text):
    """Adjacent suffixes with LCP >= h account for all repeated h-prefixes."""
    n = len(text)
    suffixes = sorted(text[i:] for i in range(n))
    counts = [0]*(n+1)
    for left, right in zip(suffixes, suffixes[1:]):
        j = 0
        while j < min(len(left), len(right)) and left[j] == right[j]:
            j += 1
        counts[j] += 1
    overlap = 0
    result = {}
    for h in range(n, 0, -1):
        overlap += counts[h]
        result[h] = n-h+1-overlap
        if n <= 64:
            assert result[h] == len({text[i:i+h] for i in range(n-h+1)})
    return result


def ilog(n, base):
    x = 0
    while base**(x+1) <= n:
        x += 1
    return x


class Grammar:
    """Rules are terminal bytes or pairs of earlier rule numbers."""

    def __init__(self):
        self.rules = []
        self.values = []
        self.heights = []

    def emit(self, rule):
        i = len(self.rules)
        if isinstance(rule, bytes):
            assert len(rule) == 1
            value, height = rule, 0
        else:
            a, b = rule
            assert 0 <= a < i and 0 <= b < i
            value = self.values[a] + self.values[b]
            height = max(self.heights[a], self.heights[b])+1
        self.rules.append(rule)
        self.values.append(value)
        self.heights.append(height)
        return i

    def combine(self, ids):
        assert ids
        if len(ids) == 1:
            return ids[0]
        m = len(ids)//2
        return self.emit((self.combine(ids[:m]), self.combine(ids[m:])))

    def slice(self, root, a, b):
        """Collect complete subtrees in the specified interval."""
        nodes = []

        def visit(i, pos):
            end = pos + len(self.values[i])
            if end <= a or pos >= b:
                return
            if a <= pos and end <= b:
                nodes.append(i)
            else:
                x, y = self.rules[i]
                visit(x, pos)
                visit(y, pos+len(self.values[x]))

        visit(root, 0)
        assert 1 <= len(nodes) <= 2*self.heights[root]+1
        sub = self.combine(nodes)
        assert self.values[sub] == self.values[root][a:b]
        return sub


class Dictionary:
    def __init__(self, text, sigma, width):
        self.width = width
        self.sigma = sigma
        self.g = Grammar()
        self.lookups = [None, [self.g.emit(bytes([x])) for x in range(sigma)]]
        for _ in range(2, width+1):
            self.lookups.append([self.g.emit((i, j)) for i in self.lookups[-1]
                                 for j in self.lookups[1]])
        self.codes = [0]*(len(text)+1)
        for i in reversed(range(len(text))):
            self.codes[i] = text[i]*sigma**(width-1) + self.codes[i+1]//sigma
        self.text = text

    def lookup(self, start, length):
        assert 1 <= length <= self.width
        key = self.codes[start] // self.sigma**(self.width-length)
        i = self.lookups[length][key]
        assert self.g.values[i] == self.text[start:start+length]
        return i


def powers(dic, base, start, exponents, radix):
    """One set of powers for a base. Never materialize a table past Q."""
    g, width = dic.g, dic.width
    unit = g.values[base]
    p = len(unit)
    a = max(1, width//p)
    qmax = max(exponents)//a
    assert min(exponents)*p > width and qmax >= 1
    z = base if a == 1 else dic.lookup(start, a*p)
    factor, rows = 1, []
    while factor <= qmax:
        row = [None, z]
        for j in range(2, min(radix, qmax//factor)+1):
            item = g.emit((row[j//2], row[(j+1)//2]))
            assert g.values[item] == unit*(a*j*factor)
            row.append(item)
        rows.append(row)
        z = row[-1]
        factor *= radix
    assert sum(len(r)-1 for r in rows) <= 2*qmax
    output = {}
    for k in exponents:
        q, r = divmod(k, a)
        parts = []
        i = 0
        while q:
            q, d = divmod(q, radix)
            if d:
                parts.append(rows[i][d])
            i += 1
        if r:
            parts.append(dic.lookup(start, r*p))
        result = parts[0]
        for child in parts[1:]:
            result = g.emit((result, child))
        assert g.values[result] == unit*k
        output[k] = result
    return output


def build(text, sigma, cap, unrestricted=False):
    """Use distinct parser names even when the SLP dictionary merges equal words."""
    n = len(text)
    assert 2 <= sigma <= cap <= n and max(text) < sigma
    a0 = ilog(n, sigma)
    dense = (cap*a0 >= n and not unrestricted)
    width = 1 if unrestricted else max(1, a0//2) if dense else ilog(cap, sigma)
    dic = Dictionary(text, sigma, width)
    g = dic.g
    if dense:
        root = g.combine([dic.lookup(i, min(width, n-i)) for i in range(0, n, width)])
        assert g.values[root] == text
        return g, root, Counter(dense=1)
    assert width*cap <= n
    lam = 1 + ((n-1)//(cap*width)).bit_length()
    b = 1
    while 4**b < 1+lam:
        b += 1
    radix = 2**b
    used = Counter(split=1)
    row = list(text)
    refs = list(dic.lookups[1])
    num = den = 1

    def data():
        values = [g.values[refs[x]] for x in row]
        assert b"".join(values) == text
        cuts = [0]
        for v in values:
            cuts.append(cuts[-1]+len(v))
        # All endpoint pairs at once.  (j-i-1)H <= 8(cut[j]-cut[i]).
        low = 0
        for j, pos in enumerate(cuts):
            current = j*num - 8*pos*den
            low = min(low, current)
            assert current-low <= num
        border = 10*num//den
        if 2*border < n:
            names = {p: x for p, x in zip(cuts, row)}
            boundary_contexts = {}
            for pos in range(border, n-border+1):
                key = text[pos-border:pos+border]
                assert boundary_contexts.setdefault(key, pos in names) == (pos in names)
            contexts = {}
            for i, (x, y) in enumerate(zip(cuts, cuts[1:])):
                if x >= border and y+border <= n:
                    key = (y-x, text[x-border:y+border])
                    assert contexts.setdefault(key, row[i]) == row[i]
        return values, cuts

    while len(row) > 1:
        assert num <= 8*n*den
        values, cuts = data()
        h = num//den
        runs, jobs = [], {}
        i = 0
        while i < len(row):
            j = i+1
            if len(values[i]) <= h:
                while j < len(row) and row[i] == row[j]:
                    j += 1
            runs.append((i, j))
            if j-i >= 2 and cuts[j]-cuts[i] > width:
                jobs.setdefault(row[i], {})[j-i] = cuts[i]
            i = j
        results = {}
        assert sum(max(ks) for ks in jobs.values()) <= len(row)
        for x, ks in jobs.items():
            results[x] = powers(dic, refs[x], ks[max(ks)], ks, radix)
            used["bases"] += 1
            used["powers"] += len(ks)
        fresh, mid = {}, []
        for i, j in runs:
            x = row[i]
            if j-i == 1:
                mid.append(x)
                continue
            if (x, j-i) not in fresh:
                size = cuts[j]-cuts[i]
                fresh[x, j-i] = len(refs)
                refs.append(dic.lookup(cuts[i], size) if size <= width
                            else results[x][j-i])
            mid.append(fresh[x, j-i])
        row = mid
        values, cuts = data()
        ids = {}
        seq = tuple(ids.setdefault(x, len(ids)) if len(v) <= h else -1
                    for x, v in zip(row, values))
        assert all(x != y or x == -1 for x, y in zip(seq, seq[1:]))
        count = len(ids)
        if n*den >= cap*num:
            s = (n*den+cap*num-1)//(cap*num)
            length = 8*(1 + (s-1).bit_length())
            stats = windows(seq, count, 2*length)
            bits = choose(list(terms(stats, length, s)), count, length+1, False)
        else:
            bits = [0]*count
        ranks = [-1 if x == -1 else bits[x]*count+x for x in seq]
        ends = [0]
        for i in range(len(row)-1):
            if (min(ranks[i], ranks[i+1]) < 0
                    or i > 0 and ranks[i-1] > ranks[i] < ranks[i+1]):
                ends.append(i+1)
        ends.append(len(row))
        fresh, out = {}, []
        for i, j in zip(ends, ends[1:]):
            if j-i == 1:
                out.append(row[i])
                continue
            key = tuple(row[i:j])
            if key not in fresh:
                size = cuts[j]-cuts[i]
                fresh[key] = len(refs)
                refs.append(dic.lookup(cuts[i], size) if size <= width
                            else g.combine([refs[x] for x in key]))
                used["joins"] += 1
            out.append(fresh[key])
        row = out
        num, den = 4*num, 3*den
    root = refs[row[0]]
    assert g.values[root] == text
    assert g.heights[root] <= 32*n.bit_length()
    return g, root, used


def decode(g, root, codebook, source):
    """Recover a grammar from the reachable DAG, using phases of long rules only."""
    width = len(next(iter(codebook)))
    reachable = set()
    todo = [root]
    while todo:
        i = todo.pop()
        if i in reachable:
            continue
        reachable.add(i)
        if isinstance(g.rules[i], tuple):
            todo.extend(g.rules[i])
    new, decoded, phases = Grammar(), {}, {}
    for i in sorted(reachable):
        value = g.values[i]
        if len(value) < 2*width:
            continue
        x, y = g.rules[i]
        left = g.values[x]
        phase = -value.index(b"\0\0") % width
        middle = (phase+len(left)) % width
        parts = []
        for side, (idx, start_phase) in enumerate(((x, phase), (y, middle))):
            if idx in decoded:
                parts.append(decoded[idx])
            else:
                phases.setdefault(idx, set()).add(start_phase)
                start = -start_phase % width
                if start+width <= len(g.values[idx]):
                    parts.append(new.emit(codebook[g.values[idx][start:start+width]]))
            if side == 0 and middle and len(left) >= middle and len(g.values[y]) >= width-middle:
                token = value[len(left)-middle:len(left)-middle+width]
                parts.append(new.emit(codebook[token]))
        decoded[i] = new.combine(parts)
    assert new.values[decoded[root]] == source
    assert len(new.rules) <= 5*len(reachable)
    return len(decoded), sum(len(v) > 1 for v in phases.values())


def sparse(n, t):
    word = bytearray(n)
    i, power = 0, 1
    while 2*power <= n:
        word[power-1+(i*i+11*t+3) % power] = 1
        power *= 4
        i += 1
    return bytes(word)


def lower(sigma, a, cap):
    n = sigma**a
    m = min(cap, n//a)//128
    assert 1 <= m <= 128
    k = 1 + ilog(2*m-1, sigma)
    width = 2*k+3
    count = (n-sigma+2)//(m*width)
    source = b"".join(bytes(2*i+x for x in sparse(count, i)) for i in range(m))

    def encode(x):
        digits = [x//sigma**i % sigma for i in reversed(range(k))]
        return b"\0\0\1"+b"".join(bytes((d, 1)) for d in digits)

    codebook = {encode(x): bytes([x]) for x in range(2*m)}
    encoded = b"".join(encode(x) for x in source)
    text = (bytes(range(2, sigma)) + encoded).ljust(n, b"\1")
    assert len(text) == n and len(set(text)) == sigma
    assert all(p <= h*cap for h, p in complexity(text).items())
    g, root, _ = build(text, sigma, cap)
    h = g.heights[root]
    sub = g.slice(root, sigma-2, sigma-2+len(encoded))
    results = decode(g, sub, codebook, source)
    print("fixed", sigma, n, cap, m, width, h, *results)


def ambiguous_children():
    """A cut in a marker and repeated short rules used at different offsets."""
    code = b"\0\0\1\0\1\0\1"
    source = b"\3"*7
    text = code * len(source)
    book = {code: source[:1]}
    g = Grammar()
    bits = [g.emit(bytes([c])) for c in range(2)]
    first = g.combine([bits[c] for c in code[1:]+code[:1]])
    pair = g.emit((first, first))
    root = g.emit((bits[0], pair))
    for c in text[len(g.values[root]):]:
        root = g.emit((root, bits[c]))
    assert g.values[root] == text
    long_rules, multi = decode(g, root, book, source)
    assert multi >= 2
    print("phases", long_rules, multi)


def main():
    assert __debug__
    totals = Counter()
    for sigma, maximum in ((2, 9), (3, 6)):
        for n in range(sigma, maximum+1):
            for seq in product(range(sigma), repeat=n):
                text = bytes(seq)
                cap = max(sigma, max((p+h-1)//h for h, p in complexity(text).items()))
                for c in {cap, n}:
                    for unrestricted in (False, True):
                        totals.update(build(text, sigma, c, unrestricted)[2])
    print("small", *sorted(totals.items()))
    disjoint = b"".join(bytes([i])*(129+2*i) for i in range(16))
    for text, cap in ((sparse(2048, 4), 2), (b"\0"*1024, 2),
                      (bytes(range(128)), 128), (disjoint, 16)):
        assert all(p <= h*cap for h, p in complexity(text).items())
        g, root, used = build(text, max(2, max(text)+1), cap)
        if text == disjoint:
            assert used["bases"] == used["powers"] == 16
        print("edge", len(text), cap, len(g.rules), g.heights[root],
              used["bases"], used["powers"])
    cases = targets = 0
    for unit in (b"\0", b"\1\0", b"\1\1\0"):
        for width in (1, 2, 5, 7):
            for radix in (2, 4, 8, 32):
                dic = Dictionary(unit*257, 2, width)
                base = dic.g.combine([dic.lookups[1][c] for c in unit])
                exponents = range(max(2, width//len(unit)+1), 258)
                table = powers(dic, base, 0, exponents, radix)
                assert max(dic.g.heights[i] for i in table.values()) <= 30
                cases += 1
                targets += len(table)
    print("tables", cases, targets)
    for args in ((2, 12, 256), (3, 8, 512), (4, 6, 512), (5, 5, 625)):
        lower(*args)
    ambiguous_children()


if __name__ == "__main__":
    main()
