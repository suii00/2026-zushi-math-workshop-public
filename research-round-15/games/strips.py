"""Follow an entire diagonal, checking difference saturation before detecting its cycle."""
from itertools import product
import sys


def orbit(bmax, width, bound):
    keys = list(product(range(2), range(bmax+1), range(2), range(4)))
    forced = []
    for key in keys:
        sources = []
        for fixed, slot in enumerate((0,1,2,4)):
            if key[fixed]:
                smaller = list(key)
                smaller[fixed] -= 1
                sources.append((keys.index(tuple(smaller)), (1 << slot) | (1 << ((slot-1)%6))))
        forced.append(sources)
    count = 2*width+1
    history = {}
    boards = []
    previous = []
    for h in range(bound+1):
        current = []
        for i,key in enumerate(keys):
            fixed = [0]*count
            for source,mask in forced[i]:
                fixed = [v | (x & mask) for v,x in zip(fixed,current[source])]
            prev = previous[i] if h else bytes(count)
            row = bytearray(count)
            row[0] = fixed[0] | (12 & prev[width+1]) | (48 & prev[1]) or 127
            for d in range(1,width+2):
                here = min(d,width)
                before = min(d+1,width)
                left = d-1
                right = (width+d-1 if d>1 else 0)
                front = fixed[here] | (12 & row[left]) | (48 & prev[before]) or 127
                back = fixed[width+here] | (48 & row[right]) | (12 & prev[width+before]) or 127
                if d<=width:
                    row[d],row[width+d] = front,back
                elif (front,back)!=(row[width],row[-1]):
                    print('outer-boundary failure',bmax,width,'at h',h,'slice',key)
                    return
            current.append(bytes(row))
        identity = b''.join(current)
        if identity in history:
            onset = history[identity]
            period = h-onset
            print('bmax',bmax,'saturated width',width,'first equal full diagonals',onset,h,'period',period)
            divisors = [d for d in range(1,period+1) if period%d==0]
            for i,key in enumerate(keys):
                if key[1]!=bmax:
                    continue
                word = [tuple(x==127 for x in board[i]) for board in boards[onset:]]
                p = next(d for d in divisors if word[d:]+word[:d]==word)
                if p==period:
                    half = period//2
                    z,t = next((z,t) for z in range(period) for t in range(count)
                               if word[z][t] != word[(z+half)%period][t])
                    h0 = onset+z
                    u,v = (h0+t,h0) if t<=width else (h0,h0+t-width)
                    print('full P-period slice',key,'half-period witness (u,v)',(u,v),
                          'P before/after',word[z][t],word[(z+half)%period][t])
            return
        history[identity] = h
        boards.append(current)
        previous = current
    print('unresolved after',bound,'diagonals',bmax,width)


if __name__=='__main__':
    orbit(*map(int,sys.argv[1:]))
