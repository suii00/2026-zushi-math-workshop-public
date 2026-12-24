"""Give a degree obstruction to preserving all initial prime edges at 75, 77, 79."""
from prime_repairs import construct_circle, edges, prime_by_division


def obstruction(n):
    fixed = {v:set() for v in range(1,n+1)}
    for x,y in edges(construct_circle(n,[3,5])):
        if prime_by_division(x*y-1):
            fixed[x].add(y)
            fixed[y].add(x)
    x=73
    possible = [y for y in fixed if y!=x and prime_by_division(x*y-1)]
    free = [y for y in possible if y not in fixed[x] and len(fixed[y])<2]
    need = 2-len(fixed[x])
    assert len(free) < need
    print(n,'vertex',x,'fixed',sorted(fixed[x]),'needs',need,'available',free,
          'all prime neighbors',possible)


if __name__=='__main__':
    for n in (75,77,79):obstruction(n)
