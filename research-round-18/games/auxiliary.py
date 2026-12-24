"""Certify each offset row against the combined periods of the lower rows."""
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'problems/01-circular-nim'))
from auxiliary_nim import grundy_columns

def classify(bmax, horizon):
    if not 0<=bmax<=125 or horizon<600:
        raise ValueError('use 0 <= endpoint <= 125 and at least 600 columns')
    rows=[]; clocks=[1]; starts=[0]
    reference=iter(grundy_columns(min(bmax,30)))
    baseline=list(zip(*(next(reference) for _ in range(600))))
    for b in range(bmax+1):
        used=bytearray(horizon+b+2)
        row=bytearray()
        clock=lcm(1<<b.bit_length(),*clocks)
        width=max(1,2*b)
        seen={}; repeat=None
        for c in range(horizon):
            same={v[c]-127+c for v in rows}
            g=1+(b^c)
            while used[g] or (g^b)<=c or (g^c)<=b or g in same: g+=1
            assert g<=c+b+1
            used[g]=1;row.append(127+g-c)
            if c<600 and b<len(baseline): assert g==baseline[b][c]
            if repeat is None and c>=max(starts)+width:
                state=(c%clock,bytes(row[-width:]))
                if state in seen: repeat=seen[state]+1,c+1
                else: seen[state]=c
        if repeat is None:
            print('uncertified endpoint',b,'clock',clock,'horizon',horizon)
            return
        lo,hi=repeat
        word=row[lo:hi]
        p=next(p for p in range(1,len(word)+1) if len(word)%p==0 and word==word[p:]+word[:p])
        onset=max((n+1 for n in range(lo) if row[n]!=row[n+p]),default=0)
        assert all(row[i]==row[i+p] for i in range(onset,horizon-p))
        print('b',b,'lower clock',clock,'period',p,'onset',onset,'block rotation',len(word)//clock)
        if b>24:
            m=1<<b.bit_length()
            stable=max(max(starts),onset)+width
            boundary=(stable+m-1)//m*m
            assert boundary+3*m<=horizon
            changing=0
            essential=[]
            for r in range(m):
                copies=[boundary+r+k*m for k in range(3)]
                varying=len({rows[24][c] for c in copies})>1
                changing+=varying
                changes=[]
                for c in copies:
                    taken={v[c]-127+c for i,v in enumerate(rows) if i!=24}
                    taken.update(row[z]-127+z for z in range(c-width,c))
                    g=1+(b^c)
                    while g in taken or (g^b)<=c or (g^c)<=b:g+=1
                    changes.append(g!=row[c]-127+c)
                assert len(set(changes))==1 and not(varying and changes[0])
                if changes[0]:essential.append(r)
            print('  omitted row24: phase-dependent cells',changing,
                  'indispensable phase-independent residues',essential,'mod',m)
        rows.append(row);clocks.append(p);starts.append(onset)
if __name__=='__main__':classify(*map(int,sys.argv[1:]))
