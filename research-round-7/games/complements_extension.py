"""Check agreement and retain only the new sorted pairs."""
import csv,gzip,sys
from pathlib import Path
def table(path):
    with open(path) as f:return {(int(r['a']),int(r['b'])):int(r['complement']) for r in csv.DictReader(f)}
def main():
    a,b=map(table,sys.argv[1:]); assert a==b and len(a)==321*322//2
    fresh=[(x,y,z) for (x,y),z in sorted(a.items(),key=lambda t:(t[0][1],t[0][0])) if y>256]
    p=Path(__file__).with_name('complements-257-320.txt.gz')
    with p.open('wb') as raw,gzip.GzipFile(fileobj=raw,mode='wb',filename='',mtime=0) as f:
        f.write(''.join(f'{x} {y} {z}\n' for x,y,z in fresh).encode())
    print('new pairs',len(fresh),'missing',[(a,b) for a,b,c in fresh if c<0], 'maximum',max(fresh,key=lambda t:t[-1]))
if __name__=='__main__':main()
