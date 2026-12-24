"""Find one pumpable certificate per primitive weight direction of span at most 8."""
import json
from math import gcd
from pathlib import Path
import sys
from lift_graph import graph
out=Path(sys.argv[1])
done=set()
if out.exists():
    done={(r["d"],r["e"]) for line in out.read_text().splitlines() if (r:=json.loads(line))}
for radius,g,h in ((1,5,35),(3,6,48),(4,6,55),(8,6,80),(16,7,128),(24,7,128),(36,7,180),(48,7,240),(64,7,280)):
    for d in range(9):
        for e in range(-8,9):
            if gcd(d,e)!=1 or (not d and e<=0) or max(0,d,e)-min(0,d,e)>8 or (d,e) in done:continue
            result=graph(d,e,radius,g,h)
            if "cycle" in result:
                with out.open("a") as f:print(json.dumps(result,separators=(",",":")),file=f)
                done.add((d,e))
    print("radius",radius,"generation",g,"max period",h,"cumulative directions",len(done),flush=True)
