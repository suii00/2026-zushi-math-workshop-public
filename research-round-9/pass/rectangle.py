"""Exploit that the completion table restricts the first two heights only."""
from collections import defaultdict
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/pass'))
from groups import pass_table, representatives


def rectangles(table,r,cs):
    result={}
    cap=64*r
    for a in range(cap):
        for b in range(cap):
            c=table[a][b]
            if c>=cs*r: continue
            q=(a//r*256+b//r)*256+c//r
            pos=(r*r-1-(a%r*r+b%r))*r+c%r
            result[q]=result.get(q,0)|(1<<pos)
    return result


def main():
    table=pass_table(1024)
    old,split=representatives(table)
    lookup={(s,t):i for i,(s,t,_) in enumerate(old)}
    split=set(split)
    sig=[rectangles(table,1<<d,128) for d in range(5)]
    v4=defaultdict(dict)
    for cap in (64,80,96,112,128):
        faces=range(0 if cap==64 else cap-16,cap)
        for a in range(64):
            for b in range(64):
                for c in faces:
                    q=(a*256+b)*256+c
                    short=sig[0].get(q,0)+2*sig[1].get(q,0)+512*sig[2].get(q,0)
                    l3=sig[3].get(q,0) if short in split else 0
                    v4[lookup[short,l3]].setdefault(sig[4].get(q,0),q)
        delta=sum(len(xs)-1 for xs in v4.values())
        print('third cap',cap,'split classes',sum(len(xs)>1 for xs in v4.values()),
              'additional',delta,'state lower bound',len(old)+delta,flush=True)
    out=Path(__file__).with_name('rect-codes.tsv')
    with out.open('w') as f:
        for k,vs in sorted(v4.items()):
            if len(vs)>1:
                for value,q in sorted(vs.items()):
                    print(k,q,sep='\t',file=f)


if __name__=='__main__':
    main()
