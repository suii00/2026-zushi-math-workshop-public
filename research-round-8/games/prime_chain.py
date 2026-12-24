"""Build long chains of two-edge extensions, retaining each splice index."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/games'))
from extend_circle import circles, options, insert, sieve, verify
from itertools import combinations
from random import Random

def build(c,limit,seed,prime):
    rng=Random(seed); trace=[]
    while len(c)+2<=limit:
        opts=[(x,y,h) for x,y,h in options(c,prime) if len(h)>=2]
        if not opts: break
        x,y,h=rng.choice(opts);i,j=sorted(rng.sample(h,2))
        trace.append((len(c),x,y,i,j)); c=insert(c,x,y,i,j)
        verify(c)
    return c,trace
def main():
    limit=int(sys.argv[1]);prime=sieve((limit+2)**2)
    for c in list(circles())[:2]:
        print('start',len(c))
        out,trace=build(c,limit,0,prime)
        print('reached',len(out),'splices',len(trace),'last options',*[len(h) for _,_,h in options(out,prime)])
        p=Path(__file__).parent/f'chain-{len(c)}.txt'
        p.write_text(''.join(' '.join(map(str,z))+'\n' for z in trace))
if __name__=='__main__':main()
