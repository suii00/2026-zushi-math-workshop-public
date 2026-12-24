"""Verify the rectangular witness set from an independent sorted-triple move DP."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/pass'))
from check_groups import independent_masks, pass_table, representatives, reorder


def main():
    old,split=representatives(pass_table(1024))
    old_index={(s,t):k for k,(s,t,_) in enumerate(old)}
    split=set(split)
    masks=[]
    for d in range(5):
        w=1<<d
        # Sort-complete triples on the larger cube, retaining just the oriented rectangle.
        full=independent_masks(128*w,w)
        masks.append({p:v for p,v in full.items() if p[0]<64 and p[1]<64})
    groups=defaultdict(dict)
    values={}
    previous=0
    for c in range(128):
        for a,b in product(range(64),repeat=2):
            q=(a,b,c)
            s=sum(offset*reorder(masks[d].get(q,0),1<<d) for d,offset in enumerate((1,2,512)))
            t=reorder(masks[3].get(q,0),8) if s in split else 0
            k=old_index[s,t]
            v=reorder(masks[4].get(q,0),16)
            groups[k].setdefault(v,(a,b,c))
            values[(a*256+b)*256+c]=k,v
        current = sum(len(v)-1 for v in groups.values())
        if c>=63 and current!=previous:
            print('largest allowed prefix coordinate',c,'state lower bound',len(old)+current)
        previous=current
    lines=Path(__file__).with_name('rect-codes.tsv').read_text().splitlines()
    checked=set()
    for row in lines:
        k,q=map(int,row.split())
        assert values[q][0]==k and values[q] not in checked
        checked.add(values[q])
    expected={(k,v) for k,profiles in groups.items() if len(profiles)>1 for v in profiles}
    assert checked==expected
    print('independent ordered prefix count',64*64*128,'strictly split groups',
          sum(len(v)>1 for v in groups.values()),'replacement prefixes',len(checked))
    print('every group and four-column outcome in the certificate matched; combined lower bound',len(old)+previous)


if __name__=='__main__':
    main()
