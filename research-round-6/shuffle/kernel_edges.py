"""Generate Lean obligations for every edge from the reconstructed invariant rows."""
from pathlib import Path
import sys


def literal(items):
    return "["+",".join(map(str,items))+"]"


def build(graphfile, rowsfile, outfile, width, depth):
    lines=Path(graphfile).read_text().splitlines()
    n,m=map(int,lines[0].split())
    edges=[tuple(map(int,line.split())) for line in lines[1:]]
    assert len(edges)==m
    g=[[] for _ in range(n)]
    for u,v,c,d in edges:
        g[u].append((v,c,d))
    lines=Path(rowsfile).read_text().splitlines()
    fmt,w,h,nv=lines[0].split()
    assert (fmt,int(w),int(h),int(nv))==("fifo-short-v1",width,min(width,depth+1),n)
    rows=[list(map(int,line.split())) for line in lines[1:]]
    assert len(rows)==n and all(row[0]==len(row)-1 for row in rows)

    def paths(v,frame,left):
        if not left:
            yield []
            return
        for t,c,d in g[v]:
            for suffix in paths(t,(frame+d)%4,left-1):
                yield [(frame+c)%4]+suffix

    prune=width==depth
    with Path(outfile).open("w") as f:
        f.write("import LeanCutCheck\nopen Shuffle.CutCheck\n")
        f.write("set_option maxRecDepth 150000\nset_option maxHeartbeats 0\n")
        for u,(count,*words) in enumerate(rows):
            right=literal(literal(p) for p in paths(u,0,2*width-1)) if prune else "[]"
            f.write(f"def row{u} : Row := ⟨{literal(words)},{right}⟩\n")
        groups=[]
        for i in range(0,m,16):
            terms=[
                f"checkArc {width} {depth} {str(prune).lower()} {c} {d} row{u} row{v}"
                for u,v,c,d in edges[i:i+16]
            ]
            name=f"checks{i}"
            f.write(f"def {name} : Bool := {literal(terms)}.all id\n")
            f.write(f"theorem valid{i} : {name} = true := by decide +kernel\n")
            groups.append((name,f"valid{i}"))
        f.write(f"def allEdges := {literal(v for v,_ in groups)}.all id\n")
        f.write("theorem verified : allEdges = true := by\n")
        f.write("  simp only [allEdges,"+",".join(p for _,p in groups)+"]\n  decide\n")
        f.write("#print axioms verified\n")


if __name__=="__main__":
    build(*sys.argv[1:4],*map(int,sys.argv[4:]))
