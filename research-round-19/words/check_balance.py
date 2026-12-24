"""Independent breadth-first verification using all balanced indicator words and literal half-sorting."""
from pathlib import Path
here=Path(__file__).resolve().parent

def balanced_masks(n):
    levels=[{""}]
    for m in range(1,n+1):
        new=set()
        for w in levels[-1]:
            for b in "01":
                v=w+b
                if v[1:] not in levels[-1]:
                    continue
                # A violating pair not wholly in the prefix or suffix must
                # consist of a prefix and a suffix of the same length.
                if all(abs(v[:h].count("1")-v[-h:].count("1"))<=1 for h in range(1,m)):
                    new.add(v)
        levels.append(new)
    return levels

ref=[int(line.split()[1]) for line in (here/"balance.log").read_text().splitlines()]
masks=balanced_masks(len(ref))
layer=[("","")]
for m,want in enumerate(ref,1):
    new=[]
    for w,mask in layer:
        for c in "012":
            u=w+c
            projection=mask+("1" if c=="2" else "0")
            if projection not in masks[m]:
                continue
            if all(sorted(u[-2*h:-h])!=sorted(u[-h:]) for h in range(2,m//2+1)):
                new.append((u,projection))
    assert len(new)==want
    if m==37:
        for u,_ in new:
            print(u)
    layer=new
print("all 38 layers match, total nonempty accepted words",sum(ref))
