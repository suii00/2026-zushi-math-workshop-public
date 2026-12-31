"""Balanced.md の通常文法を有限語について実際に作る。"""

from collections import Counter, defaultdict
from itertools import product

from check_balanced_parse import Parser, complexity, examples
from check_balanced_powers import Table


def ilog(n, base):
    x = 0
    while base**(x+1) <= n:
        x += 1
    return x


class Grammar:
    def __init__(self, text, width):
        self.rules = []
        self.length = []
        self.words = {}
        alphabet = sorted(set(text))
        for n in range(1, width+1):
            for w in product(alphabet, repeat=n):
                if n == 1:
                    self.words[w] = len(self.rules)
                    self.rules.append(w)
                    self.length.append(1)
                else:
                    self.words[w] = self.join(self.words[w[:n//2]], self.words[w[n//2:]])

    def join(self, a, b):
        i = len(self.rules)
        assert 0 <= a < i and 0 <= b < i
        self.length.append(self.length[a]+self.length[b])
        self.rules.append((a, b))
        return i

    def tree(self, ids):
        if len(ids) == 1:
            return ids[0]
        mid = len(ids)//2
        return self.join(self.tree(ids[:mid]), self.tree(ids[mid:]))

    def audit(self, root, text, refs):
        # 連結規則を上から再生し、元の分割と独立に長さ比と展開を照合。
        words = []
        heights = []
        peak = 1
        for i, rule in enumerate(self.rules):
            if len(rule) == 1:
                words.append(rule)
                heights.append(0)
            else:
                a, b = rule
                assert 0 <= a < i and 0 <= b < i
                x, y = len(words[a]), len(words[b])
                assert max(x, y) <= 8*min(x, y)
                peak = max(peak, (max(x, y)+min(x, y)-1)//min(x, y))
                words.append(words[a]+words[b])
                heights.append(1+max(heights[a], heights[b]))
            assert len(words[i]) == self.length[i]
        for ref, word in refs:
            assert words[ref] == word
        assert words[root] == text
        assert 9**heights[root] <= len(text)*8**heights[root]
        return peak


def build(text, cap, specified, fixed=0):
    n = len(text)
    sigma = max(2, len(set(text)))
    assert 2 <= sigma <= cap <= n
    a0 = ilog(n, sigma)
    dense = specified and cap*a0 >= n
    W = 1 if not specified else max(1, a0//2) if dense else ilog(cap, sigma)
    g = Grammar(text, W)
    stats = Counter(cases=1)
    if dense:
        count = (n+W-1)//W
        parts = [g.words[text[i*n//count:(i+1)*n//count]] for i in range(count)]
        root = g.tree(parts)
        stats["dense"] += 1
        return stats, g.audit(root, text, [])

    assert 1 <= W <= n//cap
    stats["wide"] += int(W > 1)
    m = 1 + ((n-1)//(cap*W)).bit_length()
    parser = Parser(text, cap, fixed)
    start = parser.parse()
    jobs = defaultdict(set)
    source = {}
    for block in parser.sources:
        for a, b, item in block.fragments:
            if parser.size(item) <= W:
                continue
            if block.kind == "J":
                source.setdefault(item, (block, a, b))
            elif parser.rule[item][0] != "peel":
                jobs[block.units[0]].add(b-a)
    refs = []
    atlas = {}
    ladders = {}

    def many(base):
        # 分割記号の名前ごとに、反復数を先に集めておく。
        if base in ladders:
            return ladders[base]
        stats["bases"] += 1
        unit = parser.word[base]
        K = parser.runs[base]
        a = 1 << ilog(max(1, W//len(unit)), 2)
        assert a < K
        r = min(m, ((K-1)//a).bit_length())
        table = Table(a, m, r)
        goals = jobs[base]
        for k in sorted(goals):
            table.get(k)
        known = {1: refs[base]}
        for j in range(2, a+1):
            known[j] = g.words[unit*j]
        for x, y in table.chain:
            known[x+y] = g.join(known[x], known[y])
        stats["digits"] += table.selected
        stats["targets"] += len(goals)
        stats["multiple"] += int(len(goals) > 1)
        stats["a_large"] += int(a > 1)
        j = a
        while 2*j <= K:
            if 2*j not in known:
                known[2*j] = g.join(known[j], known[j])
            j *= 2
        ladders[base] = known
        return known

    def piece(item):
        block, a, b = source[item]
        seq = block.units
        h = block.base
        threshold = 16*(1+((n-1)//(h*cap)).bit_length()) if h*cap <= n else 0
        if not fixed:
            assert block.direct == (len(seq) > threshold)
        if len(seq) > threshold:
            stats["direct"] += 1
            return g.tree([refs[x] for x in seq[a:b]])
        if seq not in atlas:
            stats["tables"] += 1
            d = len(seq)
            table = {(i, i+1): refs[x] for i, x in enumerate(seq)}
            for size in range(2, d+1):
                for i in range(d-size+1):
                    j = i+size
                    mid = (i+j)//2
                    table[i, j] = g.join(table[i, mid], table[mid, j])
            atlas[seq] = table
        else:
            stats["reuse"] += 1
        return atlas[seq][a, b]

    for item, rule in enumerate(parser.rule):
        if parser.size(item) <= W:
            ref = g.words[parser.word[item]]
        elif rule[0] == "join":
            ref = g.join(refs[rule[2]], refs[rule[3]])
        elif rule[2] == "R":
            base = rule[4][0]
            k = len(rule[4])
            assert rule[4] == (base,)*k
            if rule[0] == "peel":
                stats["ladder"] += 1
                assert k & (k-1) == 0
            ref = many(base)[k]
        else:
            assert rule[2] == "J"
            ref = piece(item)
        refs.append(ref)

    return stats, g.audit(refs[start], text, zip(refs, parser.word))


def main():
    assert __debug__
    total = Counter()
    peak = 1
    for alphabet, upper in ((2, 10), (3, 7)):
        for n in range(2, upper+1):
            for word in product(range(alphabet), repeat=n):
                C = complexity(word)
                for cap, fixed_sigma in ((C, False), (C, True), (n, True)):
                    stats, ratio = build(word, cap, fixed_sigma)
                    total.update(stats)
                    peak = max(peak, ratio)
    print("exhaustive", *(total[k] for k in ("cases", "dense", "targets", "tables")), peak)

    extra = Counter()
    inputs = list(examples())
    for C in (5, 12, 32, 64):
        inputs.append(((1,)+(0,)*123+(1,)+(0,)*798+(1,)+(0,)*1034+(1,), C, 0))
    inputs.append((tuple(range(11))*19, 11, 1))
    inputs.append(((15,)*2+tuple(range(15))+(16,)*2, 17, 1))
    inputs.append((tuple(range(96))*2, 96, 0))
    for text, C, fixed in inputs:
        for specified in (False, True):
            stats, ratio = build(text, C, specified, fixed)
            extra.update(stats)
            peak = max(peak, ratio)
    keys = ("cases", "wide", "bases", "multiple", "a_large", "digits", "ladder",
            "tables", "reuse", "direct")
    print("special", *(extra[k] for k in keys), peak)
    assert all(extra[k] > 0 for k in keys)


if __name__ == "__main__":
    main()
