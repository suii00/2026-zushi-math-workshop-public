"""Enumerate every boundary-incident ordering of two good P3 disks."""
from itertools import combinations,product
from pathlib import Path
from math import comb
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/geometry'))
from orders14 import data,repeat_endpoint,good


def shuffles(a,b):
    for aa in combinations(range(len(a)+len(b)),len(a)):
        selected=set(aa); streams=iter(a),iter(b)
        yield [next(streams[i not in selected]) for i in range(len(a)+len(b))]


def interval_patterns(es,rows):
    # Fill in each disk's omitted interior edges just before its next boundary edge.
    frontier=[[i for i in row if any(v in (0,1,2) for v in es[i])] for row in rows]
    for word in shuffles(*frontier):
        indices=[0,0]; result=[]
        for e in word:
            p=int(e in frontier[1]); row=rows[p]
            j=row.index(e)
            result+=row[indices[p]:j+1];indices[p]=j+1
        for row,j in zip(rows,indices): result+=row[j:]
        yield result


def evaluate():
    es,adj,shared,blocks,_=data()
    layers=[list(interval_patterns(es,[r[i] for r in blocks])) for i in range(3)]
    good_count=0; bad=[]
    for a,b,c in product(*layers):
        order=a+shared[:1]+b+shared[1:]+c
        bad_event=repeat_endpoint(adj,order)
        assert good(adj,[order.index(i) for i in range(len(es))]) == (bad_event is None)
        if bad_event is None: good_count+=1
        else: bad.append((order,bad_event))
    return list(map(len,layers)), good_count,bad


if __name__=='__main__':
    sizes,passed,bad=evaluate()
    es,adj,shared,blocks,_=data()
    print('boundary interleavings',sizes,'accepted',passed,'rejected',len(bad))
    print('all linear extensions of local orders ignoring goodness',
          comb(35,18)*comb(39,15))
    if bad: print('first bad sequence, initial vertex, endpoints of collision edge:',bad[0])
