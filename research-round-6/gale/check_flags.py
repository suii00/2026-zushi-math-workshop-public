"""Check the archived B=31 table flags, the committed mask, and all target cells."""
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
from zipfile import ZipFile
import hashlib
import re

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[1] / "research-round-4/gale/gale-round4.zip"


@cache
def losing(piles):
    if len(piles) <= 1:
        return True
    for i, n in enumerate(piles):
        for h in range(n):
            result = piles[:i] + piles[i+1:] + ((h,) if h else ())
            if losing(tuple(sorted(result))):
                return False
    return True


def main():
    assert hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == "4cc7365ed09a54cb1531bb144956c5bf42940db93a595dec36de088e1c63d8c5"
    with ZipFile(ARCHIVE) as archive:
        table = archive.read(next(n for n in archive.namelist() if n.endswith("/RowArray31.lean"))).decode()
    rows = [int(s) for s in re.search(r"#\[(.*?)\]", table, re.S).group(1).replace(","," ").split()]
    mask = int(re.search(r"0x[0-9a-f]+", (HERE/"Flags31.lean").read_text()).group(), 16)
    assert sum((n==1) << k for k,n in enumerate(rows)) == mask
    ranks=set()
    for x,y,z in combinations_with_replacement(range(1,32),3):
        rank = (z-1)*z*(z+1)//6+(y-1)*y//2+x-1
        ranks.add(rank)
        flag = rows[rank] == 1
        assert flag == losing((x,y,z)) == (((x-1)^(y-1)^(z-1)) == 0)
    assert ranks == set(range(len(rows)))
    target=[(15,c,d) for c in range(15,32) for d in range(c,32)]
    print("archive",ARCHIVE.name,"array entries",len(rows),"positive flags",bin(mask).count("1"))
    print("all sorted positive triples agree with independently computed game and shifted XOR")
    print("target tile positions",len(target),"losing",sum(losing(p) for p in target))


if __name__ == "__main__":
    main()
