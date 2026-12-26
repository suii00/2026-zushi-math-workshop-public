"""Exact finite covariance, conditioning and deletion checks, plus a rounding test."""
from decimal import Decimal, localcontext
from math import comb, exp, floor, log2
from check_odd_wave import core, fib, graphs


def test(m):
    count = 1 << comb(m, 2)
    total = 1 << m
    cuts = range(-m, m+1)
    degree_count = [[] for _ in range(m)]
    records = {d: [] for d in cuts}
    coded = set()
    steps = 0
    for adj, sets, w, top in graphs(m):
        forced = core(top)
        for k in range(m):
            degree_count[k].append(sum(row.bit_count() <= k for row in adj))
        f = dict.fromkeys(cuts, 0)
        for c in range(total):
            # q=0. The old entrance takes the label 0 in R-q.
            graph = tuple((adj[q] & ~1) | ((c >> q) & 1) for q in range(1, m))
            sites = adj[0] | (c & 1)
            coded.add((sites, graph))
            a = min((c & s).bit_count() for s in top)
            if not a:
                continue
            keep = [s for s in sets if not s & 1]
            keep += [s+1 for s in keep if not s & c]
            if not forced & 1:
                assert max(s.bit_count() for s in keep) == w
                a2 = min((s & sites).bit_count() for s in keep if s.bit_count() == w)
                assert 1 <= a2 <= w
            for d in cuts:
                if c.bit_count() > d+1+w+a:
                    continue
                f[d] += 1
                success = not forced & 1 and sites.bit_count() <= d+1+w+a2
                degree = adj[0].bit_count()
                assert (degree <= d+w)-(forced & 1) <= success <= (degree <= d+1+2*w)
                steps += 1
        for d in cuts:
            size = sum(comb(m, i) for i in range(d+1))
            assert size-(len(top) << (m-w)) <= f[d]
            assert f[d] <= sum(comb(m, i) for i in range(d+2+2*w))
            records[d].append(f[d]-size)
    # The map is bijective onto all neighbour sets and all graphs on the other m sites.
    assert len(coded) == count*total
    for k, row in enumerate(degree_count):
        p = sum(comb(m-1, i) for i in range(k+1))
        unit = 1 << (m-1)
        assert sum(row)*unit == count*m*p
        centered = [unit*v-m*p for v in row]
        ss = sum(v*v for v in centered)
        assert ss == count*(m*p*(unit-p)+m*(m-1)*comb(m-2, k)**2)
        for r in records.values():
            cov = sum(a*b for a, b in zip(centered, r))
            assert cov**2 <= ss*sum(v*v for v in r)
    print("M", m, "codes", len(coded), "thresholds", steps,
          "covariances", len(records)*m)


def center(j):
    with localcontext() as ctx:
        ctx.prec = 110
        m0 = Decimal(2*fib(j))/3
        x0 = m0.ln()/Decimal(2).ln()
        v = (m0.ln()-2*x0.ln()).sqrt()
        m = int((m0-v*m0.sqrt()/3).to_integral_value())
        n = m+j+3
        x = Decimal(n).ln()/Decimal(2).ln()
        z = Decimal(2*fib(j)-3*m)/Decimal(m).sqrt()
        ratio = Decimal(m).sqrt()*(-z*z/2).exp()/x
        l = 2*log2(n)-2*log2(log2(n))+2*log2(exp(1))-1
        k = floor(l)
        print("p", j, "theta", format(l-k, ".6f"),
              "scaled density minus one", format(ratio-1, ".6g"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for m in (3, 4, 5):
        test(m)
    for j in (43, 73, 115, 207):
        center(j)
