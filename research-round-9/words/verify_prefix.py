"""Recover an actual pair code from the shorter survivor and check its output."""
from pathlib import Path
import re

here=Path(__file__).resolve().parent
seed="abcacdcbcdcadcdbdaba" "cabadbabcbdbcbacbcdcacbabd" "abacadcbcdcac" "dbcbacbcdcacdcbdcdadbdcbca"
n,w=re.fullmatch(r'prefix edges (\d+) survivor (\w+)',(here/'short-code.log').read_text().splitlines()[0]).groups()
n=int(n)
assert all(sorted(w[s:s+h])!=sorted(w[s+h:s+2*h]) for s in range(len(w))
           for h in range(2,(len(w)-s)//2+1))
def recover(i,j,table):
    if i==n:return table if j==len(w) else None
    key=seed[i:i+2]
    options=(table[key],) if key in table else (w[j:j+k] for k in range(1,4) if j+k<=len(w))
    for image in options:
        if not w.startswith(image,j):continue
        found=recover(i+1,j+len(image),dict(table,**{key:image}))
        if found is not None:return found
    return None
code=recover(0,0,{})
assert code is not None and ''.join(code[seed[i:i+2]] for i in range(n))==w
print('edges',n,'output',len(w),'verified',*sorted(code.items()))
