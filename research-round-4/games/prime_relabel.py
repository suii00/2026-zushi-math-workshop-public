"""Reseat residue classes before fixing the initial prime edges."""
from prime_repairs import construct_circle, edges, sieve
from prime_segments import components, expand, repair_components, verify


def find(n):
    start=construct_circle(n,[3,5]); prime=sieve(n*n)
    # Prioritize the obstructed vertex, then try other pairs congruent mod 2*3*5.
    pairs=[(x,y) for x in range(2,n+1) for y in range(x+30,n+1,30) if x!=3 and y!=3]
    pairs.sort(key=lambda pair:73 not in pair)
    for x,y in pairs:
        altered=[y if v==x else x if v==y else v for v in start]
        assert all((a*b-1)>1 and (a*b-1)%3 and (a*b-1)%5 for a,b in edges(altered))
        parts=components(altered,prime)
        order,step=repair_components(parts,prime,0)
        if order:
            kept=verify(altered,expand(parts,order))
            print(n,'swap',x,y,'preserved_after_swap',kept,'repairs',step,flush=True)
            return
    raise RuntimeError(f'No repair found after relabeling at {n}')


if __name__=='__main__':
    for n in (75,77,79):find(n)
