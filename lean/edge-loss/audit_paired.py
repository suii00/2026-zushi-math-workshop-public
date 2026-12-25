"""Replay explicit full jump lists using representative rooted trees.
Feed the output of check_paired --tables to this script on stdin.
Uses one score at a time, never the clipped pair recurrence for the moves.
"""
from functools import cache
from itertools import permutations, combinations_with_replacement
from collections import Counter
from pathlib import Path
import sys
PARENT,OUTSIDE=-1,-2
WORDS={'','S','U','SR','UR','SD','UD','URU','SS','URUR','SRU','URD'}
stats=Counter()
fixed_hole='--fixed' in sys.argv[1:]
if fixed_hole:
    WORDS.remove('URD')
    WORDS.update(('SU','US','SUR'))

@cache
def size(t):return 1+sum(size(x) for x in t)

def decode(s):
    stack=[]
    for c in s:
        if c=='(':stack.append([])
        else:
            assert c==')'
            last=tuple(stack.pop())
            if stack:stack[-1].append(last)
            else:return last
    raise AssertionError

def edge(a,b,t):
    s,m,z=t
    if s==a and m==b:return 'S'
    if z==a and m==b:return 'R'
    if m==a and z==b:return 'U'
    if m==a and s==b:return 'D'
    return ''

@cache
def rules(k,mode):
    # Form possible local jumps as triples with an outside wildcard.
    # A branch starts full. A loop or a global root starts empty.
    nbr=tuple(range(1,k+1))+((PARENT,) if mode=='branch' else ())
    incidences=[(x,0,y) for x,y in permutations(nbr,2)]
    for x in nbr:incidences.extend([(0,x,OUTSIDE),(OUTSIDE,x,0)])
    edges=[(0,PARENT)]+[(i,0) for i in range(1,k+1)]
    delta={j:tuple(edge(a,b,j) for a,b in edges) for j in incidences}
    done=set()
    records=[[],[]]
    def go(occupied,terms,history):
        key=(occupied,terms)
        if key in done:return
        done.add(key)
        for side in range(2):
            sign=1 if not side else -1
            if mode=='loop' and occupied:continue
            matching=[None]
            if occupied==bool(side) and mode!='loop':matching.extend(nbr)
            for y in matching:
                top=terms[0]+('!' if y==PARENT else '')
                kids=tuple(w+('!' if y==i else '') for i,w in enumerate(terms[1:],1))
                val=sign*int(occupied)+int(y is not None and y!=PARENT)
                records[side].append((top,kids,val,y,history))
        for j in incidences:
            if occupied==(j[2]==0):continue
            nxt=tuple(x+y for x,y in zip(terms,delta[j]))
            if all(w in WORDS for w in nxt):go(not occupied,nxt,history+(j,))
    go(mode=='branch',('',)*(k+1),())
    return records

@cache
def data(t):
    adj=[set() for _ in range(size(t))]
    color=[None]*size(t)
    def visit(t,i,parent,level):
        color[i]=level
        if parent>=0:adj[parent].add(i);adj[i].add(parent)
        j=i+1
        for u in t:visit(u,j,i,1-level);j+=size(u)
    visit(t,0,-1,0)
    return adj,color

def replay(t,side,mode,top,score,moves,pairs):
    adj,color=data(t);n=len(adj)
    holes={0} if mode in ('root','loop') else set()
    boundary=''
    for a,b,c in moves:
        assert len({a,b,c})==3
        for x,y in [(a,b),(b,c)]:
            if x>=0 and y>=0:assert x in adj[y]
            elif x>=0 or y>=0:assert {x,y}=={0,PARENT}
            else:assert {x,y}=={PARENT,OUTSIDE}
        for x in (a,b,c):
            if x>=0:
                assert (x in holes)==(x==c)
                holes.symmetric_difference_update({x})
        boundary+=edge(0,PARENT,(a,b,c))
    assert top.rstrip('!')==boundary
    used=set()
    for a,b in pairs:
        assert a in adj[b] and a not in used and b not in used
        used.update((a,b))
        for x in (a,b):assert (color[x]==side)==(x in holes)
    if top.endswith('!'):assert 0 not in used and (0 in holes)==(side==0)
    if mode=='loop':assert 0 not in used and 0 in holes
    points=sum(1 if color[i]==side else -1 for i in range(n) if i not in holes)
    assert points+len(pairs)==score
    stats['checked']+=1;stats['jumps']+=len(moves)

@cache
def solve(t,side,mode='branch'):
    sub=[solve(u,1-side,'arm' if not fixed_hole and mode=='root' and u==((),) else 'branch') for u in t]
    best={}
    local='branch' if mode=='arm' else mode
    for top,kids,val,neighbor,history in rules(len(t),local)[side]:
        # URD and the use of an entirely idle arm at the root account
        # for the direct final case. Neither occurs in a general branch.
        if mode=='branch' and t and top.rstrip('!') in ('','URD'):continue
        for book,word in zip(sub,kids):
            entry=book.get(word)
            if entry is None:break
            val+=entry[0]
        else:
            if top not in best or val>best[top][0]:
                best[top]=val,kids,neighbor,history
    out={}
    for top,(val,kids,neighbor,history) in best.items():
        roots={0:0,PARENT:PARENT,OUTSIDE:OUTSIDE}
        moves=[];pairs=[];s=1;ready={}
        for i,(u,book,word) in enumerate(zip(t,sub,kids),1):
            roots[i]=s
            _,jumps,match=book[word]
            pairs.extend((a+s,b+s) for a,b in match)
            ready[i]=[(a+s if a>=0 else 0 if a==PARENT else OUTSIDE,
                       b+s if b>=0 else 0 if b==PARENT else OUTSIDE,
                       c+s if c>=0 else 0 if c==PARENT else OUTSIDE) for a,b,c in jumps]
            s+=size(u)
        for j in history:
            actual=tuple(roots[c] for c in j)
            for i in j:
                if i<=0:continue
                q=ready[i]
                while q and 0 not in q[0]:moves.append(q.pop(0))
                frag=q.pop(0)
                for a,b in zip(frag,actual):assert a==b or OUTSIDE in (a,b)
                actual=tuple(a if b==OUTSIDE else b for a,b in zip(frag,actual))
            moves.append(actual)
        for q in ready.values():
            assert all(0 not in j for j in q)
            moves.extend(q)
        if neighbor is not None and neighbor>=0:pairs.append((0,roots[neighbor]))
        replay(t,side,mode,top,val,moves,pairs)
        out[top]=(val,moves,pairs)
    return out

def total(t,mode):
    scores=[solve(t,z,mode).get('',(-10**6,))[0] for z in range(2)]
    return sum(scores)-size(t)//2


def test_loops(even,tables):
    # Find the reduced families using the supplied bounds. Whenever
    # the bounds close a loop, also test it by actual play on its trees.
    @cache
    def closes(kids):
        local=rules(len(kids),'loop')
        for _,a,_,_,_ in local[0]:
            for _,b,_,_,_ in local[1]:
                value=sum(tables[t].get((j,i),-100) for t,i,j in zip(kids,a,b))
                if value>=0:
                    assert total(kids,'loop')>=0
                    stats['loops']+=1
                    return True
        return False
    single=[t for t in even if not closes((t,))]
    pairs={(u,v) for u,v in combinations_with_replacement(single,2) if not closes((u,v))}
    triples=[(u,v,w) for u,v,w in combinations_with_replacement(single,3)
             if {(u,v),(u,w),(v,w)}<=pairs]
    assert all(closes(q) for q in triples)
    target=(27,18,30) if fixed_hole else (37,14,19)
    assert (len(single),len(pairs),len(triples))==target
    return single,pairs

def example():
    # Whole-board search on the first case that motivated the extra words.
    parents=(0,0,2,3,4,5,6,7,8,9,10,11,12,12,14,9,16,17,18,19,20,19,22)
    n=1+len(parents)
    adj=[set() for _ in range(n)]
    color=[0]
    for v,u in enumerate(parents,1):
        adj[u].add(v)
        adj[v].add(u)
        color.append(1-color[u])
    triples=[(a,b,c) for b in range(n) for a,c in permutations(sorted(adj[b]),2)]
    @cache
    def match(vertices):
        if not vertices:return 0
        x=max(vertices)
        left=vertices-{x}
        return max([match(left)]+[1+match(left-{y}) for y in adj[x]&left])
    start=frozenset(range(1,n))
    queue=[start]
    seen={start}
    results=[-n,-n]
    for state in queue:
        for j in range(2):
            side={i for i in range(n) if color[i]==j}
            val=2*len(state&side)-len(state)+match(state^side)
            results[j]=max(results[j],val)
        for a,b,c in triples:
            if {a,b}<=state and c not in state:
                after=state^{a,b,c}
                if after not in seen:
                    seen.add(after)
                    queue.append(after)
    assert len(seen)==20570 and results==[8,4]
    print('example',len(seen),results,flush=True)

def main(content):
    tables={}
    even=[];odd=[]
    for i,s in enumerate(content):
        if not s.startswith('tree '):continue
        t=decode(s.split()[1])
        assert t not in tables
        tables[t]={}
        (odd if size(t)%2 else even).append(t)
        a,b=[solve(t,z) for z in range(2)]
        for item in content[i+1].split():
            w,lower=item.split(':')
            x,y=w.replace('-','').split('|')
            assert 2*(a[x][0]+b[y][0])-size(t)>=int(lower)
            tables[t][x,y]=int(lower)
            stats['bounds']+=1
    assert (len(even),len(odd))==((37,52) if fixed_hole else (79,99))
    print('representative bounds',dict(stats),flush=True)
    single,pairs=test_loops(even,tables)
    print('closed scripts',dict(stats),flush=True)
    if fixed_hole:
        example()
        # An unmatched hole contributes one extra vertex. In that case
        # size(t)//2 counts the matching edges in the sole child.
        def test(t,loss):
            assert total(t,'root')>=-loss
            stats['roots']+=1
        for t in even:test((t,),0)
        for u in odd:
            test((u,),1)
            for x in single:test((u,x),1)
            for x,y in sorted(pairs):test((u,x,y),1)
        print('fixed roots',dict(stats),flush=True)
        return
    e=((),)
    for t in even:
        for root in [((),t),((e,),t),((e,e),t),((t,),),((t,e),)]:
            for r in (1,2):
                u=root+(e,)*r
                assert total(u,'root')>=0
                stats['roots']+=1
    print('root cases',dict(stats),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    files=[name for name in sys.argv[1:] if name!='--fixed']
    assert len(files)<=1
    stream=sys.stdin.read() if not files else Path(files[0]).read_text()
    main(stream.splitlines())
