"""Split equal-endpoint matches into timestamp blocks before taking a first-moment bound."""
from collections import Counter, defaultdict
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-8/games'))
from return_pairs import intervals, sequence, ranks, data

a = sequence(1400000)
rank = ranks(a)
levels = Counter()
for d,lo,j in intervals(a,1000000):
    if not d:
        continue
    pairs = list(data(a,rank,d,j))
    assert [t for t,x,k in pairs if not k] == [j-1]
    if d in (161,1673):
        # Independently count equal letters in the open interval for these two cases.
        assert all(sum(a[i]==x for i in range(t-d+1,t))==k for t,x,k in pairs)
    b = 1
    while b <= 2*j:
        lower = defaultdict(int)
        for t,x,k in pairs:
            lower[x,t*b//j] += 1-k
        if sum(max(0,n) for n in lower.values()) >= 1:
            levels[b] += 1
            if d in (161,1673):
                letter,block = next(key for key,n in lower.items() if n>0)
                members = [(t,k) for t,x,k in pairs if (x,t*b//j)==(letter,block)]
                print('gap',d,'arrival',j,'least dyadic block count',b,'letter',letter,
                      'block',block,'number of pairs',len(members),'sum of internal counts',sum(k for _,k in members))
            break
        b *= 2
    else:
        raise AssertionError(d)
print('least sufficient dyadic block count: number of gaps',sorted(levels.items()))
