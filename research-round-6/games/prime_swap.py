"""Check the degree condition and print prime circles preserving the relabelled edges."""
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-4/games"))
from prime_segments import components, expand, repair_components, verify
from prime_repairs import construct_circle, edges, sieve


def short_vertex(circle, prime):
    kept = {v:set() for v in circle}
    for a,b in edges(circle):
        if prime[a*b-1]:
            kept[a].add(b)
            kept[b].add(a)
    for v, neighbors in kept.items():
        if len(neighbors)==2:
            continue
        free = sum(y!=v and y not in neighbors and len(kept[y])<2 and prime[y*v-1]
                   for y in circle)
        if free+len(neighbors)<2:
            return v
    return None


def main():
    prime=sieve(150**2)
    for n in range(101,151):
        start=construct_circle(n,[3,5])
        swaps=[(0,0), *((x,y) for x,y in combinations(range(2,n+1),2) if x!=3 and y!=3 and (y-x)%30==0)]
        valid=0
        for x,y in swaps:
            circle=[y if v==x else x if v==y else v for v in start]
            if short_vertex(circle,prime) is not None:
                continue
            valid+=1
            parts=components(circle,prime)
            for seed in range(3):
                order,_=repair_components(parts,prime,seed)
                if order:
                    witness=expand(parts,order)
                    kept=verify(circle,witness)
                    print(n,x,y,"kept",kept,"circle",*witness,flush=True)
                    break
            else:
                continue
            break
        else:
            print(n,"degree-passing swaps",valid,"tested",len(swaps),flush=True)


if __name__ == "__main__":
    main()
