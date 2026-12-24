"""Recover a complete assignment on the factor and check every square literally."""
from pathlib import Path
here=Path(__file__).resolve().parent
seed="abcacdcbcdcadcdbdabacabadbabcbdbcbacbcdcacbabdabacadcbcdcacdbcbacbcdcacdcbdcdadbdcbca"
for line in (here/"pair-witnesses.log").read_text().splitlines():
    si,word=line.split()
    start=int(si)
    pairs=[seed[i:i+2] for i in range(start,start+32)]
    def recover(i,j,table):
        if i==len(pairs):
            return table if j==len(word) else None
        key=pairs[i]
        for v in ([table[key]] if key in table else [word[j:j+l] for l in (1,2,3) if j+l<=len(word)]):
            if word.startswith(v,j):
                found=recover(i+1,j+len(v),dict(table,**{key:v}))
                if found is not None:return found
        return None
    table=recover(0,0,{})
    assert table is not None and ''.join(table[k] for k in pairs)==word
    assert all(sorted(word[i:i+h])!=sorted(word[i+h:i+2*h])
               for i in range(len(word)) for h in range(2,(len(word)-i)//2+1))
    print("verified start",start,"edges",len(pairs),"output length",len(word),"code",sorted(table.items()))
