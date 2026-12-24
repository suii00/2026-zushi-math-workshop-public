"""Lift the previous 67 cuts once, optimizing displacement of all four endpoints."""
from array import array
from collections import Counter
from pathlib import Path

IMAGES = (b'0012', b'112', b'022')
SOURCE = Path(__file__).resolve().parents[2] / 'research-round-2/words/08-directions.tsv'


def expand(word):
    return b''.join(IMAGES[x-48] for x in word)


def counts(word, char):
    result = array('I',[0])
    for c in word:
        result.append(result[-1]+(c==char))
    return result


def adjust(word, z, o, direction, centers, radius):
    d, e = direction
    best = None
    dist = centers[3]-centers[0]
    for p in range(max(1,(dist-2*radius+2)//3), (dist+2*radius)//3+1):
        offsets = [v-j*p for j,v in enumerate(centers)]
        low = max(0, max(offsets)-radius)
        high = min(len(word)-3*p, min(offsets)+radius)
        for start in range(low,high+1):
            v = [d*z[t] + e*o[t] for t in range(start,start+3*p+1,p)]
            if v[0]+v[2] == 2*v[1] and v[1]+v[3] == 2*v[2]:
                candidate = (max(abs(start-c) for c in offsets), start,p)
                if best is None or candidate < best:
                    best = candidate
    return best


def main(radius=128):
    rows = [tuple(map(int,line.split())) for line in SOURCE.read_text().splitlines()[1:]]
    word = b'0'
    for _ in range(9):
        word = expand(word)
    source_zeros = counts(word,48)
    child = expand(word)
    zeros, ones = (counts(child,c) for c in (48,49))
    outcomes, missing, witnesses = Counter(), [], []
    for d,e,i,old_p in rows:
        centers = [3*t+source_zeros[t] for t in range(i,i+3*old_p+1,old_p)]
        hit = adjust(child,zeros,ones,(d,e),centers,radius)
        if hit is None:
            missing.append((d,e))
            continue
        cost,start,p = hit
        blocks = [child[start+j*p:start+(j+1)*p] for j in range(3)]
        weights = {d*b.count(b'0') + e*b.count(b'1') for b in blocks}
        assert len(weights)==1 and len(blocks[-1])==p
        outcomes[cost] += 1
        witnesses.append((cost,d,e,start,p))
    print('child size',len(child),'minimum radii',sorted(outcomes.items()))
    print('missing through radius',radius,missing)
    print('hardest success',max(witnesses),'period range',
          min(w[-1] for w in witnesses),max(w[-1] for w in witnesses))


if __name__=='__main__':
    main()
