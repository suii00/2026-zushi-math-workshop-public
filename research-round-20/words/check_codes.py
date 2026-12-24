"""Directly expand each source word, then check all code profiles by dot products."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json


@lru_cache(None)
def source(g):
    if g == 0:
        return '0'
    return source(g-1).translate(str.maketrans({'0':'0012', '1':'112', '2':'022'}))


def check(row):
    z = row['z']
    r = row['radius']
    k = (r+1)//2
    cuts = row['cuts']
    g = row['g']
    assert r >= 1 and any(z) and row['cycle']
    assert all(y-x > r for x,y in zip(cuts, cuts[1:]))
    controls = []
    for step in [None] + row['access'] + row['cycle']:
        if step is not None:
            assert len(step) == 4 and max(map(abs,step)) <= r
            # Only 0 expands into four symbols. All other symbols give three.
            cuts = [3*x + source(g).count('0', 0, x) + d for x,d in zip(cuts,step)]
            g += 1
        w = source(g)
        assert k <= cuts[0] and cuts[-1]+k <= len(w)
        assert all(y-x > r for x,y in zip(cuts, cuts[1:]))
        contexts = [w[i-k:i+k] for i in cuts]
        blocks = [w[i:j] for i,j in zip(cuts, cuts[1:])]
        differences = []
        j = next(t for t in range(3) if z[t])
        for a,b in zip(blocks, blocks[1:]):
            diff = [b.count(c)-a.count(c) for c in '012']
            assert [u*z[j] for u in diff] == [v*diff[j] for v in z]
            differences.append(diff)
        controls.append((contexts,differences))
    assert controls[len(row['access'])] == controls[-1]
    return tuple(z)


if __name__ == '__main__':
    rows = [json.loads(line) for line in Path(__file__).with_name('codes.jsonl').read_text().splitlines()]
    directions = {check(row) for row in rows}
    print('checked cycles', len(directions), 'max radius', max(row['radius'] for row in rows))
    letters = [''.join(w) for n in range(1,4) for w in product('01',repeat=n)]
    covered = set()
    total = 0
    for code in product(letters,repeat=3):
        profile = tuple(tuple(word.count(c) for word in code) for c in '01')
        valid = [z for z in directions if all(sum(a*b for a,b in zip(v,z))==0 for v in profile)]
        assert valid, code
        covered.add(profile)
        total += 1
    print('profiles', len(covered), 'binary morphisms', total)
