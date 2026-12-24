"""Continue the earlier single-step search for the three missing length-seven directions."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/"research-round-18/words"))
from lift_graph import graph

def one(de):
    d,e=de
    for R,g,h in [(88,8,1150),(120,8,1750),(160,8,2200),(88,9,1800)]:
        row=graph(d,e,R,g,h)
        print(d,e,R,g,h,"origins",row["origin_states"],"cycle","cycle" in row,flush=True)
        if "cycle" in row:
            return row

if __name__=="__main__":
    directions=[(1,7),(6,-1),(7,1)]
    if "--eight" in sys.argv:
        directions=[(1,-7),(1,8),(3,8),(5,8),(7,-1),(7,8),(8,1),(8,3),(8,5),(8,7)]
    with ProcessPoolExecutor(max_workers=3) as pool:
        jobs=[pool.submit(one,de) for de in directions]
        for job in as_completed(jobs):
            row=job.result()
            if row:print("CERT",json.dumps(row),flush=True)
