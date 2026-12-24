"""Compare the conditional take filters with direct, unrestricted legal moves."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "research-round-17/03-global-fibonacci"))
from verify_tiling import prefix

BOUND = 30000
fib = [0,1]
while fib[-1] <= 2*BOUND:
    fib.append(sum(fib[-2:]))

@cache
def zeck(n):
    idx = []
    for j in range(len(fib)-1,1,-1):
        if fib[j] <= n:
            idx.append(j)
            n -= fib[j]
    return tuple(reversed(idx))

@cache
def exceptional_filter(d,e):
    """Bit p records the admissibility of least-index parity p at the e-target."""
    q = e-d
    mask = 0
    for p in (0,1):
        candidates = []
        for t in (q-1,q,q+1):
            js = zeck(t)
            if not js or js[0]<14:
                continue
            j = js[0]
            if t+(j%2)-p != q:
                continue
            second_parity = js[1]%2 if len(js)>1 else p
            candidates.append(fib[j]+j%2-second_parity > 2*d)
        assert len(candidates)<=1
        if any(candidates):
            mask |= 1 << p
    assert mask != 3
    return mask

def main():
    families = 0
    for m in range(128,2001):
        for k in range(14,len(fib)):
            if fib[k]-1<=2*(m+1):
                continue
            e = fib[k] + m + k%2
            assert exceptional_filter(m,e)==1 and exceptional_filter(m+1,e)==2
            families += 1
    print("adjacent-take family parity filters checked:",families)
    raw = prefix(BOUND+1)
    examples = {}
    checks = 0
    for e in (305,492,493,506,510,798,987,1292,1597,2000):
        masks = [exceptional_filter(d,e) for d in range(128,e)]
        for d,mask in enumerate(masks,128):
            if mask in (1,2) and mask not in examples:
                examples[mask] = (d,e)
        for key,row in raw.items():
            # This lower cutoff leaves the initial marker and small singleton anomalies behind.
            for u in range(2*e+64, BOUND-e+1):
                if row[u]<=2*e:
                    continue
                assert key!=(3,4)
                if key==(4,6):
                    roots = [js[0]%2 for p in (0,1) if
                             (js := zeck(u-9-p)) and js[0]>=14 and js[0]%2==p]
                    assert len(roots)==1
                for d,mask in enumerate(masks,128):
                    if key==(4,6):
                        expected = bool(mask & (1 << roots[0]))
                    else:
                        expected = fib[zeck(e-d)[0]] > 2*d
                    assert (row[u+e-d]>2*d)==expected, (key,u,d,e)
                    checks += 1
        print("e",e,"d from 128 to",e-1,"exceptional parity filter counts",
              [masks.count(i) for i in range(4)])
    assert set(examples)=={1,2}
    print("first examples of even only (1), odd only (2):",sorted(examples.items()))
    e = 798
    both = {p:next(d for d in range(128,e) if exceptional_filter(d,e)==p)
            for p in (1,2)}
    print("mutually incompatible takes conditional on",e,":",both)
    print("direct checks conditional on larger take winning:",checks)
if __name__ == '__main__':
    main()
