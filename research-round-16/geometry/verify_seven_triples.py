"""Rebuild the seven-new-point support classification and check each stage's counts."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from seven_triple_placements import run


HERE=Path(__file__).resolve().parent
# Deletions, patterns, covers, incidence bound, support choices, templates,
# pivot survivors, shortlisted support choices/templates, old-line survivors.
RESULTS={
    17:(45,2,82425,0,0,0,0,0,0,0),
    15:(693,6,35940503,0,0,0,0,0,0,0),
    13:(2574,13,488715925,33,21,69,0,0,0,0),
    11:(2673,24,759164766,577662,358188,2135289,972,252,2508,339),
}


def replay(directory, full):
    for name in ("covers","pivots"):
        subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra",
                        HERE/f"seven_triple_{name}.cpp","-o",directory/name],check=True)
    print("hard deletions patterns covers incidence choices templates pivot shortlists shortlisted-templates old-lines determined-lines",flush=True)
    for size,expected in RESULTS.items():
        data=directory/f"input-{size}"
        coords=directory/f"coordinates-{size}"
        choices=directory/f"choices-{size}"
        shortlist=directory/f"shortlist-{size}"
        with (directory/f"types-{size}.log").open("w") as log:
            subprocess.run([sys.executable,"-B",HERE/"seven_triple_types.py",str(size),
                            "--export",data,"--coordinates",coords],stdout=log,check=True)
        result=subprocess.check_output([directory/"covers",data,choices],text=True)
        (directory/f"covers-{size}.log").write_text(result)
        report=result.splitlines()
        assert report[0].split()==["deletions",str(expected[0])]
        rows=[list(map(int,line.split())) for line in report[2:]]
        cover_counts=tuple(sum(row[column] for row in rows) for column in (3,4,5))
        assert (len(rows),*cover_counts)==expected[1:5],(size,cover_counts)
        result=subprocess.check_output([directory/"pivots",data,coords,choices,shortlist],text=True)
        (directory/f"pivots-{size}.log").write_text(result)
        totals=tuple(map(int,re.findall(r"\d+",result)))
        assert totals==expected[4:7],(size,totals)
        terminal=run(shortlist)
        columns=("support choices","placements","pivot survivors","old-line survivors",
                 "determined-line survivors")
        assert tuple(terminal[c] for c in columns)==(*expected[7:9],expected[6],expected[9],0)
        print(size,*expected,0,flush=True)
        if full:
            independent=run(choices)
            outcome=tuple(independent[c] for c in columns)
            assert outcome==(*expected[4:7],expected[9],0),(size,outcome)
            print("full Python",size,*outcome,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep",type=Path,help="save intermediate files in this directory")
    parser.add_argument("--full-python",action="store_true",help="repeat all pivot and placement tests in Python")
    args=parser.parse_args()
    if args.keep:
        args.keep.mkdir(parents=True,exist_ok=True)
        replay(args.keep.resolve(),args.full_python)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp),args.full_python)
