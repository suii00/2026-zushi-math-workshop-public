"""Check a rational grid model for the lower strip in Figure 4, including oblique cuts."""
from collections import Counter
from fractions import Fraction as F
from statistics import median
import sys

ROWS = [".#.#.#######", "......#####.", ".....#######",
        "......#####.", ".....#######", "......#.#.#."]
TILE = {(i,j) for j,row in enumerate(ROWS) for i,v in enumerate(row) if v=="#"}
WIDTH = 12
HEIGHT = 6
SLOPE = F(185,252)  # (1 + 17/168)/(3/2)


def check_raster(path):
    from pypdf import PdfReader
    page = PdfReader(path).pages[6]
    (image,) = page.images
    gray = image.image.convert("L")
    assert gray.size == (1013,447)
    for base in (168,336,504):
        for j in range(HEIGHT):
            for i in range(WIDTH):
                # Five pixels square inside each 14 x 14 cell, clear of the grid lines.
                patch = gray.crop((base+5+14*i,314+14*j,base+10+14*i,319+14*j))
                marked = median(patch.getpixel((x,y)) for x in range(5) for y in range(5)) < 190
                assert marked == ((i,j) in TILE)
    estimates = []
    for y in range(160,290):
        x = next(x for x in range(350) if gray.getpixel((x,y)) < 190)
        estimates.append((x-(309-y)*SLOPE)/168)
    assert min(estimates)>F(5,8) and max(estimates)<F(13,20)
    print("3 full horizontal periods agree; raster intercept estimates",
          round(float(min(estimates)),5), round(float(max(estimates)),5))


def local_gluings():
    cover = Counter()
    cells = TILE
    for _ in range(4):
        cover.update(cells)
        cells = {(11-j,i) for i,j in cells}
    assert cells == TILE and len(cover) == 144 and set(cover.values()) == {1}
    halfturns = []
    cylinder = {(i,j) for i in range(WIDTH) for j in range(HEIGHT)}
    for t in range(WIDTH):
        transformed = {((t-1-i)%WIDTH, HEIGHT-1-j) for i,j in TILE}
        if transformed == cylinder-TILE:
            halfturns.append(t)
    assert halfturns == [11]
    # Internal, unoriented unit grid edges on the periodic strip.
    seams = set()
    for i,j in cylinder:
        if ((i,j) in TILE) != (((i-1)%WIDTH,j) in TILE):
            seams.add(("v",i,j))
        if j and (((i,j) in TILE) != ((i,j-1) in TILE)):
            seams.add(("h",i,j))

    def pair(e):
        direction,i,j = e
        if direction == "h":
            return ("h",(10-i)%WIDTH,HEIGHT-j)
        return ("v",(11-i)%WIDTH,HEIGHT-1-j)

    assert {pair(e) for e in seams} == seams
    assert {e for e in seams if pair(e)==e} == {("h",5,3),("h",11,3)}
    assert len(seams)==34 and all(pair(pair(e))==e for e in seams)
    print("34 internal grid edges: 16 exchanged pairs and 2 self-paired edges")
    print("per period:", len(TILE), "cells; four quarter turns tile 144 cells")
    print("complementary half turn: (x,y) maps to (11/12-x, 1/2-y), x modulo 1")


def connected_after_cut(a):
    # Grid units are 1/12. Retain open material a < x+s*y < a+48, 0 <= y <= 6.
    def survives(lo,hi):
        return hi>a and lo<a+4*WIDTH

    def point(i,j):
        return F(i)+SLOPE*j

    cells = {(i,j) for j in range(HEIGHT) for i in range(-HEIGHT,5*WIDTH)
             if (i%WIDTH,j) in TILE and survives(point(i,j),point(i+1,j+1))}
    reached = {(i,0) for i,j in cells if j==0 and survives(point(i,0),point(i+1,0))}
    pending = list(reached)
    for i,j in pending:
        for ni,nj in ((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
            other = (ni,nj)
            if other not in cells or other in reached:
                continue
            # Corners of the common grid edge in increasing x+s*y order.
            if survives(point(max(i,ni),max(j,nj)), point(min(i,ni)+1,min(j,nj)+1)):
                reached.add(other)
                pending.append(other)
    return len(cells)-len(reached)


def classify_cuts():
    # Changes occur only when one of the two parallels crosses a grid vertex.
    boundaries = sorted({(i+SLOPE*j)%WIDTH for j in range(HEIGHT+1)
                        for i in range(WIDTH)} | {F(WIDTH)})
    sequence = []
    for a,b in zip(boundaries, boundaries[1:]):
        sequence.extend([(a,connected_after_cut(a)),((a+b)/2,connected_after_cut((a+b)/2))])
    print("cut offsets in 1/12 units, bad cells per interval/endpoint:",
          sorted(Counter(v for _,v in sequence).items()))
    lo, hi = F(5,8)*WIDTH, F(13,20)*WIDTH
    samples = sorted({lo,hi}|{a for a in boundaries if lo<a<hi})
    assert all(connected_after_cut(a)==0 for a in samples)
    assert all(connected_after_cut((a+b)/2)==0 for a,b in zip(samples,samples[1:]))
    print("all occupied cell interiors connect to the central band for 5/8 <= intercept <= 13/20")
    for offset in (F(3,5)*WIDTH,F(5,8)*WIDTH,F(13,20)*WIDTH):
        print("test intercept",offset/WIDTH,"unattached cells",connected_after_cut(offset))


if __name__ == "__main__":
    if len(sys.argv)>1:
        check_raster(sys.argv[1])
    local_gluings()
    classify_cuts()
