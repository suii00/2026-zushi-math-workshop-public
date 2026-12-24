"""Verify the largest-period witnesses directly for every image-weight triple."""
from itertools import product
from math import gcd
from pathlib import Path

word = '0'
for _ in range(9):
    word = ''.join({'0':'0012','1':'112','2':'022'}[x] for x in word)
lines = Path(__file__).with_name('08-directions.tsv').read_text().splitlines()
cert = {}
for entry in lines[1:]:
    x,y,start,size = map(int,entry.split())
    assert (x,y) not in cert and 4096 <= size <= 4108 and 0 <= start <= len(word)-3*size
    blocks = [word[start+k*size:start+(k+1)*size] for k in range(3)]
    cert[x,y] = [[block.count(c) for c in '012'] for block in blocks]
used = set()
total = 0
for weight in product(range(9),repeat=3):
    x,y = weight[0]-weight[2],weight[1]-weight[2]
    d = gcd(x,y) or 1
    if x<0 or (x==0 and y<0):
        d=-d
    direction = (x//d,y//d)
    counts = [sum(s*w for s,w in zip(parikh,weight)) for parikh in cert[direction]]
    assert counts[0] == counts[1] == counts[2]
    used.add(direction)
    total += 1
assert len(cert) == len(used) == 67
print(f'{total} weight triples verified directly against {len(used)} directions')
