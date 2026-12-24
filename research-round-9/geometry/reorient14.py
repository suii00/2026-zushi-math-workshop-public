"""Move the three-terminal seam cyclically around either pentagon."""
from itertools import product, combinations
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/geometry'))
from orders14 import data,edge,patch,good
from patch14 import girth


def local_orders():
    es,adj,_,_,master=data()
    a,n=patch(False); b,m=patch(True)
    lift=lambda j:j if j<3 else j+n-3
    undo={edge(lift(i),lift(j)):edge(i,j) for i,j in b}
    return [es[k] for k in master if es[k] in a],[undo[es[k]] for k in master if es[k] in undo],n,m


def accepts(order,vertex_count):
    # bit s at v means source s can reach v by a path using preceding edge ranks.
    reach=[1<<s for s in range(vertex_count)]
    for u,v in order:
        if reach[u]&reach[v]:return False
        reach[u]=reach[v]=reach[u]|reach[v]
    return True


def alternatives(seq,start,end,forbidden):
    """Increasing path not using either seam edge."""
    visited={start}
    for e in seq:
        if e in forbidden:continue
        x,y=e
        if x in visited or y in visited:visited.update(e)
    return end in visited



def boundary_patterns(a,b,terminal):
    rows=(a,b)
    use=[[e for e in row if terminal.intersection(e)] for row in rows]
    for aa in combinations(range(sum(map(len,use))),len(use[0])):
        take=set(aa); target=[0,0]; cursor=[0,0]; output=[]
        for i in range(sum(map(len,use))):
            k=int(i not in take)
            e=use[k][target[k]];target[k]+=1
            j=rows[k].index(e)
            output+=rows[k][cursor[k]:j+1];cursor[k]=j+1
        for row,j in zip(rows,cursor): output+=row[j:]
        yield output


def compare(left,right,n,m,a,b,orientation):
    l=[(a+j)%5 for j in range(3)]; r=[(b+orientation*j)%5 for j in range(3)]
    mapping=dict(zip(r,l));fresh=n
    for v in range(m):
        if v not in mapping: mapping[v]=fresh; fresh+=1
    right=[edge(mapping[i],mapping[j]) for i,j in right]
    adjacency=[[] for _ in range(fresh)]
    for idx,(u,v) in enumerate(sorted(set(left)|set(right))):
        adjacency[u].append((v,idx));adjacency[v].append((u,idx))
    assert girth(adjacency)==5
    shared={edge(l[j],l[j+1]) for j in (0,1)}
    anchors=[e for e in left if e in shared]
    rshared=[e for e in right if e in shared]
    if rshared!=anchors: right=right[::-1]
    strips=[]
    for ls in (left,right):
        row=[[]]
        for e in ls:
            if e in shared: row.append([])
            else: row[-1].append(e)
        strips.append(row)
    ends=(l[2],l[0]) if edge(l[0],l[1])==anchors[0] else (l[0],l[2])
    impossible=all(alternatives(seq,*ends,shared) for seq in (left,right))
    winners=[]
    for bits in product(range(2),repeat=3):
        seq=[]
        for k,bit in enumerate(bits):
            seq+=strips[bit][k]+strips[1-bit][k]
            if k<2:seq.append(anchors[k])
        if accepts(seq,fresh):
            ordered_adj=[[] for _ in range(fresh)]
            for i,(s,t) in enumerate(seq):
                ordered_adj[s].append((t,i));ordered_adj[t].append((s,i))
            assert good(ordered_adj,list(range(len(seq))))
            winners.append(''.join(map(str,bits)))
    assert not (winners and impossible)
    if not winners and not impossible:
        layers=[list(boundary_patterns(strips[0][k],strips[1][k],set(l))) for k in range(3)]
        tested=0; valid=0
        for x,y,z in product(*layers):
            tested+=1
            seq=x+anchors[:1]+y+anchors[1:]+z
            if accepts(seq,fresh):
                valid+=1
                if valid==1:
                    adjacency=[[] for _ in range(fresh)]
                    for i,(s,t) in enumerate(seq):
                        adjacency[s].append((t,i)); adjacency[t].append((s,i))
                    assert good(adjacency,list(range(len(seq))))
        print('full boundary order census',a,b,orientation,'total',tested,'good',valid)
        if valid: winners.append('boundary-merge')
        else: impossible=True
    return ','.join(winners) or '-',int(impossible)


if __name__=='__main__':
    left,right,n,m=local_orders()
    tally=[0,0,0]
    for a,b,h in product(range(5),range(5),(-1,1)):
        w,im=compare(left,right,n,m,a,b,h)
        tally[0 if w!='-' else 1 if im else 2]+=1
        print(a,b,h,w,im)
    print('successful, impossible for these local orders, inconclusive',tally)
