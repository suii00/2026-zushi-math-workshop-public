"""Minimize the uniform coordinate cutoff needed to beat the published 14172."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2] / 'research-round-2/games-sequences'))
from pass_states import completions, full_cube, independent_masks


def signatures(maps):
    keys=set().union(*(m.keys() for m in maps))
    return {q: tuple(m.get(q,0) for m in maps) for q in keys}


def main():
    cap=128
    table=completions(4*cap)
    maps=[]
    for w in (1,2,4):
        side=w*cap
        maps.append(full_cube([r[:side] for r in table[:side]],w))
    by_size=[set() for _ in range(cap+1)]
    for prefix,mask in signatures(maps).items():
        by_size[max(prefix)+1].add(mask)
    found=set()
    previous=0
    zero=(0,0,2)
    assert all(zero not in m for m in maps)
    for h,new in enumerate(by_size):
        found.update(new)
        if h>max(zero):
            found.add((0,0,0))
        if len(found)>14172:
            break
        previous=len(found)
    else:
        raise AssertionError('cutoff not reached')
    print('least H, signatures at H-1 and H',h,previous,len(found))
    # The fixed all-zero representative is checked here for both cutoffs.
    zero=next(q for q in ((0,0,c) for c in range(h-1)) if all(q not in m for m in maps))
    print('all-zero witness',zero)
    for H,expected in ((h-1,previous),(h,len(found))):
        independent=[independent_masks(H*w,w) for w in (1,2,4)]
        result=set(signatures(independent).values())|{(0,0,0)}
        assert len(result)==expected and all(zero not in m for m in independent)
        print('max heap',4*H-1,'independent count',len(result))
        print('only length 2:',len(set(independent[2].values())|{0}))

if __name__ == '__main__':
    main()
