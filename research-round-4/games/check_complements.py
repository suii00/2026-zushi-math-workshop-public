"""Cross-check the cutoff and archive only the triangular table of complements."""
import csv
import gzip
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'research-round-1/01-03'))
from complements import thresholds


def load(path):
    with open(path) as file:
        return {(int(r['a']),int(r['b'])):int(r['complement']) for r in csv.DictReader(file)}


def main(small,short,big):
    s,m,l=map(load,(small,short,big))
    assert all(l[p]==v for p,v in s.items())
    assert all((l[p] if l[p]<=1536 else -1)==v for p,v in m.items())
    direct,inf=thresholds(5,24,96)
    for a in range(6):
        for b in range(a,25):
            found=[n for n in range(97) if direct[a][b][n]==inf]
            assert found==([l[a,b]] if 0<=l[a,b]<=96 else [])
    missed=[p for p in m if m[p]<0]
    print('32,896 sorted pairs at cap 16,384; missing at 1,536:',len(missed))
    print('still missing:',[p for p in l if l[p]<0])
    print('largest complement and pair:',max((v,p) for p,v in l.items()))
    for p in [(3,4),(97,163),(111,112),(160,232)]:print(p,l[p])
    table=''.join(' '.join(str(l[a,b]) for a in range(b+1))+'\n' for b in range(256))
    # Fixed mtime and empty filename make the retained certificate reproducible.
    with open(HERE/'complements-triangle.txt.gz','wb') as raw:
        with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,filename='') as out:out.write(table.encode('ascii'))


if __name__=='__main__':main(*sys.argv[1:])
