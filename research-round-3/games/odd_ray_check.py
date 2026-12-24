"""Rebuild the finite CN(6,2) certificate from whole legal rectangles, not from edge masks."""
from itertools import product


def moving(x,j):
    j2=(j+1)%6
    y=list(x)
    for y[j] in range(x[j]+1):
        for y[j2] in range(x[j2]+1):
            if y[j]!=x[j] or y[j2]!=x[j2]:
                yield tuple(y)


def bounds(h,d):
    small=min(h,d)
    low=small if small<7 else 7+(small-7)%8
    return low+min(6,h-small),low+min(6,d-small)


def compact(pos):
    x=list(pos)
    x[3],x[5]=bounds(x[3],x[5])
    return tuple(x)


def build():
    labels={}
    for x in product(range(2),range(5),range(2),range(21),range(4),range(21)):
        strict=[any(labels[child]&64 for child in moving(x,j)) for j in range(6)]
        labels[x]=sum(v<<j for j,v in enumerate(strict)) if any(strict) else 127
    return labels


def certificate(labels):
    tests=0
    for x in product(range(2),range(5),range(2),range(23),range(4),range(23)):
        a,b,c,u,e,v=x
        if min(u,v)>15 or abs(u-v)>7: continue
        candidate=labels[compact(x)]
        # Recompute from the two strict subrectangles for each edge separately.
        lower=0
        for j in range(6):
            for k in [j,(j+1)%6]:
                if x[k]:
                    child=list(x)
                    child[k]-=1
                    lower |= labels[compact(child)] & (1<<j)
        assert candidate==(lower if lower else 127)
        tests+=1
    assert tests==19200
    print('direct lower rectangles:',len(labels),'positions; boundary checks:',tests)
    return labels


if __name__=='__main__':
    certificate(build())
