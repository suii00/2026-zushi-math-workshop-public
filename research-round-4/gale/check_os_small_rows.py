"""Check the literal B=15 row array against independent one-pile reductions."""
from math import comb
from pathlib import Path
import re
import sys
from zipfile import ZipFile
from rebuild_os_round4 import ARCHIVE, R4

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-3/gale'))
from check_box17 import losing_table


def rank(a,b,c):
    return comb(c+1,3) + comb(b,2) + a-1


def main():
    with ZipFile(ARCHIVE) as z:
        source=z.read(R4+'RowArray15.lean').decode()
    literal=re.search(r'def rowData15 : Array Nat :=\s*#\[([0-9,\s]+)\]',source)
    rows=[int(v) for v in literal.group(1).split(',')]
    assert len(rows)==comb(17,3)
    states=losing_table(15)
    for (a,b,c,d),expected in states.items():
        if c==0:actual=True
        elif b==0:actual=False
        elif a==0:actual=rows[rank(b,c,d)]==1
        else:actual=rows[rank(a,b,c)]==d+2
        assert expected==actual,(a,b,c,d)
    print(f'All {len(rows)} row entries decoded. All {len(states)} sorted positions agree with an independent enumeration of all legal one-pile reductions.')

if __name__=='__main__':main()
