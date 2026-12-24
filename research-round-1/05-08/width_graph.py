"""Rebuild the context quotient independently, from one iterate per seed.

All pairs occur in the second iterate and form a closed pair set. Generating the
third or fourth iterate naively would be redundant: concatenate the appropriate
two letter-images from the second iterate and enumerate exactly its factors.
"""
import argparse
from pathlib import Path

SEEDS = ('01232101301032313031323010310123210','0123031321310120103010210131231303210')


def graph(seed):
    images = [bytes((int(d)+a)%4 for d in seed) for a in range(4)]
    def expand(w):
        return b''.join(images[a] for a in w)
    two = [expand(img) for img in images]
    pairs = set(zip(two[0],two[0][1:]))
    internal = {(a,b) for img in images for a,b in zip(img,img[1:])}
    boundary = {(images[a][-1], images[b][0]) for a,b in pairs}
    if pairs != internal | boundary:
        raise ValueError('unproved coverage of adjacent pairs')
    factors=set()
    for a,b in pairs:
        block=two[a]+two[b]
        for i in range(len(block)-160):
            if block[i]==0:
                factors.add(block[i:i+161])
    # Translation symmetry lets us restrict to factors starting at zero; translate
    # suffixes into the representative vertex with first letter zero.
    shifts=[bytes((x-d)%4 for x in range(256)) for d in range(4)]
    marked=[(w[:-1],w[1:].translate(shifts[w[1]]),w[-1],w[1]) for w in factors]
    vertices=sorted({v for a,b,_,_ in marked for v in (a,b)})
    numbers={v:i for i,v in enumerate(vertices)}
    edges=sorted((numbers[a],numbers[b],c,d) for a,b,c,d in marked)
    return str(len(vertices))+' '+str(len(edges))+'\n'+''.join(' '.join(map(str,e))+'\n' for e in edges)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('word',type=int,choices=(1,2))
    p.add_argument('graph',type=Path)
    args=p.parse_args()
    args.graph.write_text(graph(SEEDS[args.word-1]))
