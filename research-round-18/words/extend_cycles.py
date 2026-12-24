"""Search larger seeds for the primitive projections not decided on the first pass."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys

from lift_graph import graph

def attempt(args):
    d,e,r,g,h=args
    return graph(d,e,r,g,h)

if __name__=="__main__":
    out=Path(sys.argv[1])
    done=set()
    for source in [*map(Path,sys.argv[2:]),out]:
        if source.exists():
            for line in source.read_text().splitlines():
                r=json.loads(line)
                done.add((r["d"],r["e"]))
    wanted={(d,e) for d,e in product(range(9),range(-8,9))
            if (d,e)>(0,0) and gcd(d,e)==1 and max(0,d,e)-min(0,d,e)<=8}
    for radius,g,h in [(36,8,550),(64,8,850),(88,8,1150)]:
        with ProcessPoolExecutor(max_workers=3) as pool:
            jobs=[pool.submit(attempt,(*de,radius,g,h)) for de in sorted(wanted-done)]
            for task in as_completed(jobs):
                row=task.result()
                if "cycle" in row:
                    with out.open("a") as f: print(json.dumps(row,separators=(",",":")),file=f)
                    done.add((row["d"],row["e"]))
                    print("certified",row["d"],row["e"],"count",len(done),flush=True)
        print("finished",radius,g,h,"covered",len(done),flush=True)
