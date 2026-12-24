"""Replay the four-column split on the entire [0,64)^3 cube via sorted positions."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
import gzip

from groups import pass_table, representatives
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-2/games-sequences'))
from pass_states import independent_masks


@lru_cache(maxsize=None)
def reorder(raw, width):
    # The Lean polynomial has decreasing (low_a,low_b) lanes.
    mask = (1 << width)-1
    value = 0
    for _ in range(width*width):
        value=(value<<width)|(raw&mask)
        raw >>= width
    assert not raw
    return value


def main():
    # The numbering of the certified old keys is imported, the outcomes below
    # are independently computed from moves on sorted triples.
    old, split = representatives(pass_table(1024))
    old_index = {(s,t):k for k,(s,t,q) in enumerate(old)}
    split=set(split)
    masks=[independent_masks(64*(1<<d),1<<d) for d in range(5)]
    classes=defaultdict(set)
    all_codes={}
    for p in product(range(64),repeat=3):
        a,b,c=p
        short=sum(offset*reorder(masks[d].get(p,0),1<<d)
                  for d,offset in enumerate((1,2,512)))
        long3=reorder(masks[3].get(p,0),8) if short in split else 0
        old_id=old_index[short,long3]
        refined=reorder(masks[4].get(p,0),16)
        classes[old_id].add(refined)
        all_codes[(a*256+b)*256+c]=(old_id,refined)
    expected={(k,v) for k,vs in classes.items() if len(vs)>1 for v in vs}
    selected=set()
    for line in gzip.decompress(Path(__file__).with_name('groups.tsv.gz').read_bytes()).decode().splitlines():
        k,q,v=line.split()
        record=int(k),int(v,16)
        assert all_codes[int(q)]==record and record not in selected
        selected.add(record)
    assert selected==expected
    sizes=Counter(len(vs) for vs in classes.values() if len(vs)>1)
    delta=sum((n-1)*mult for n,mult in sizes.items())
    print('ordered prefixes',64**3,'old groups present',len(classes))
    print('split size / number of groups',sorted(sizes.items()))
    print('all supplied (old key, four-column profile) pairs verified',len(expected))
    print('strictly split groups',sum(sizes.values()),'new states',delta,'total',len(old)+delta)


if __name__=='__main__':
    main()
