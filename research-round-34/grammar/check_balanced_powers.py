"""BalancedPowers.md の構成で実際に使う二項加算を検査する。"""


class Table:
    """指数 1,...,a は既知。各加算を後から順に再生できる形で残す。"""

    def __init__(self, a, m, r):
        assert a >= 1 and 1 <= r <= m
        self.a = a
        self.m = m
        self.r = r
        self.b = b = max(1, ((m+1).bit_length()-1)//2)
        self.D = D = 1 << b
        self.J = b*D
        self.B = 1 + (m+b-1)//b
        self.chain = []
        self.peak = 1
        self.selected = 0
        self.shared = 0

        # z_j = a 2^j と、余りを加えた z_j+v
        self.z = z = [a]
        for _ in range(r):
            z.append(self.add(z[-1], z[-1]))
        self.tail = [[a] + [self.add((a+v)//2, (a+v+1)//2) for v in range(1, a)]]
        for j in range(1, r+1):
            self.tail.append([z[j]] + [self.add(x, z[j-1]) for x in self.tail[-1][1:]])

        # z_j + z_u で u は b の倍数
        pair = {}
        for u in range(0, r+1, b):
            pair[u, u] = self.add(z[u], z[u])
            for j in range(u+1, r+1):
                pair[j, u] = self.add(pair[j-1, u], z[j-1])

        # 大きさ z_s を足してそろえた各桁
        self.digits = {}
        for s in range(self.J, r+1, self.J):
            for u in range(0, s, b):
                arr = [z[s-b], pair[s-b, u]]
                for j in range(1, b+1):
                    arr = [self.add(arr[d//2], arr[(d+1)//2]) for d in range((1 << j)+1)]
                assert arr == [z[s] + d*z[u] for d in range(D+1)]
                self.digits[s, u] = arr

    def add(self, x, y):
        assert 1 <= min(x, y) and max(x, y) <= 2*min(x, y)
        self.peak = max(self.peak, (max(x, y)+min(x, y)-1)//min(x, y))
        self.chain.append((x, y))
        return x+y

    def tree(self, parts, h, P):
        # 実装では辞書で無印の部分木を共有する。
        plain = {1: P}
        def build(i, j):
            n = j-i
            if i >= len(parts) and n in plain:
                self.shared += int(n > 1)
                return plain[n]
            if n == 1:
                return parts[i]
            mid = (i+j)//2
            value = self.add(build(i, mid), build(mid, j))
            if i >= len(parts):
                plain[n] = value
            return value
        return build(0, h)

    def halve(self, k, cutoff, lookup):
        # 各段で相異なる商は高々二つ
        stages = []
        q = {k}
        while max(q) > cutoff:
            stages.append(q)
            q = {v for x in q for v in (max(1, x//2), (x+1)//2)}
            assert len(q) <= 2 and 0 not in q
        known = {v: lookup(v) for v in q}
        for old in reversed(stages):
            known = {v: known[v] if v == 1 else
                     self.add(known[v//2], known[(v+1)//2]) for v in old}
        return known[k]

    def one(self, k):
        a, b, B, J = self.a, self.b, self.B, self.J
        assert 1 <= k <= (a << self.r)
        q, v = divmod(k, a)
        s = 0
        while s+J <= self.r and 2*B << (s+J) <= q:
            s += J
        if s == 0:
            return self.halve(k, a, int)

        self.selected += 1
        h = q >> s
        P = self.z[s]
        rho = k - P*h
        parts = []
        for u in reversed(range(0, s, b)):
            d = (q >> u) % self.D
            if d:
                parts.append(self.digits[s, u][d])
        parts.append(self.tail[s][v])
        U = len(parts)
        assert U <= B and 2*B <= h < 2*B << J
        assert all(x >= y for x, y in zip(parts, parts[1:]))
        assert sum(parts) == U*P+rho and 0 <= rho < P
        return self.tree(parts, h, P)

    def get(self, k):
        result = self.halve(k, self.a << self.r, self.one)
        assert result == k
        return result


def test(a, m, r, exponents):
    table = Table(a, m, r)
    b = table.b
    size = len(table.chain)
    assert size <= 16*(a*r + (r*r+b-1)//b)
    for k in exponents:
        before = len(table.chain)
        assert table.get(k) == k
        depth = ((k-1)//(a << r)).bit_length()
        assert len(table.chain)-before <= 2*depth + 32*(table.J + (m+b-1)//b)
    # 独立の再生。左右の引数はその時点で生成済みか。
    values = set(range(1, a+1))
    for x, y in table.chain:
        assert x in values and y in values
        assert x <= 2*y and y <= 2*x
        values.add(x+y)
    assert set(exponents) <= values
    return len(exponents), table.selected, table.shared, table.peak


def main():
    assert __debug__
    totals = [0, 0, 0, 0]
    def update(record):
        for j in range(3):
            totals[j] += record[j]
        totals[3] = max(totals[3], record[3])

    for a in (1, 2, 4, 7):
        for m in (1, 2, 3, 4, 7, 11, 16):
            r = min(11, m)
            update(test(a, m, r, range(1, 1+max(1024, a << r))))
    print("exhaustive", *totals)
    for a in (1, 4, 16):
        for m in (15, 32, 64, 128, 256, 512):
            r = m
            cap = a << r
            targets = [cap+1, (cap << 13)-1, (cap << 19)+a, cap, cap-1]
            for j in range(2, r+1):
                high = a << j
                targets.extend([high-1, high//2+1, high*2//3, high*3//5])
            update(test(a, m, r, targets))
    assert totals[1] > 0 and totals[2] > 0 and totals[3] == 2
    print("total", *totals)


if __name__ == "__main__":
    main()
