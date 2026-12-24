"""Check every positive route using literal blocks and direct image lengths."""
from pathlib import Path
import sys

round_no=int(sys.argv[1])
values=Path(__file__).resolve().parents[2]/f'research-round-{round_no}/words/radii.log'
images={'0':'0012','1':'112','2':'022'}
def expand(w):return ''.join(images[c] for c in w)
word='0'
for _ in range(9):word=expand(word)
count=0
for line in values.read_text().splitlines():
    items=line.split()
    if items[6]!='min_radius':continue
    d,e=map(int,items[:2]);size=int(items[3]);r=int(items[7])
    cuts=list(map(int,items[8:]));assert len(cuts)==2*size+2
    w=word;maxgap=0
    for j in range(size+1):
        s,h=cuts[2*j:2*j+2];blocks=[w[s+k*h:s+(k+1)*h] for k in range(3)]
        assert all(len(b)==h for b in blocks) and len({d*b.count('0')+e*b.count('1') for b in blocks})==1
        if j<size:
            u,k=cuts[2*j+2:2*j+4]
            for i in range(4):
                at=s+i*h
                pos=3*at+w[:at].count('0')
                maxgap=max(maxgap,abs(u+i*k-pos))
            w=expand(w)
    assert maxgap==r
    count+=1
print('positive routes verified',count)
