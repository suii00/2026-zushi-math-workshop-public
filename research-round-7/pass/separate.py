"""Find a compact common set of four-column suffixes preserving every split."""
import gzip
from collections import defaultdict
from itertools import combinations
from pathlib import Path


def bits(x):
    while x:
        low=x & -x
        yield low.bit_length()-1
        x^=low


def main():
    here=Path(__file__).resolve().parent
    groups=defaultdict(list)
    for row in gzip.open(here/'groups.tsv.gz','rt'):
        k,q,v=row.split()
        groups[int(k)].append(int(v,16))
    forced=0
    pairs=set()
    for values in groups.values():
        for v,w in combinations(values,2):
            d=v^w
            assert d
            if d&(d-1)==0: forced |= d
            pairs.add(d)
    pending=sorted(d for d in pairs if not d&forced)
    # A submask constraint implies its superset. Small masks first limits the
    # number of redundant pair differences entering the exact same hitting test.
    minimal=[]
    for diff in sorted(pending,key=lambda x:bin(x).count('1')):
        if not any(diff & x == x for x in minimal):minimal.append(diff)
    covers=defaultdict(int)
    for i,d in enumerate(minimal):
        for b in bits(d):
            covers[b] |= 1<<i
    active=(1<<len(minimal))-1
    chosen=forced
    while active:
        best=max(covers,key=lambda b:(bin(covers[b]&active).count('1'),-b))
        chosen |= 1<<best
        active &= ~covers[best]
    for b in sorted(bits(chosen^forced),reverse=True):
        candidate=chosen^(1<<b)
        if all(x&candidate for x in minimal):
            chosen=candidate
    assert all(len({v&chosen for v in group})==len(group) for group in groups.values())
    indices=sorted(bits(chosen))
    with (here/'suffixes.tsv').open('w') as f:
        # Lean bit numbering reverses the (x,y) lane while z increases.
        for b in indices:
            xy,z=divmod(b,16)
            x,y=divmod(255-xy,16)
            print(x,y,z,int(bool(forced & (1<<b))),sep='\t',file=f)
    disjoint=0
    pack=[]
    for diff in sorted(minimal,key=lambda x:(bin(x).count('1'),x)):
        if not disjoint & diff:
            disjoint |= diff
            pack.append(diff)
    assert all(x&forced==0 for x in pack)
    (here/'disjoint.hex').write_text(''.join(hex(d)+'\n' for d in pack))
    print('forced suffixes',len(list(bits(forced))))
    print('more pairwise disjoint constraints',len(pack))
    print('minimum size at least',len(list(bits(forced)))+len(pack))
    print('explicit common suffixes sufficient',len(indices))
    print('all 532 original group splits preserved; number of additional minimal constraints',len(minimal))


if __name__=='__main__':
    main()
