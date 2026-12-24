"""Check the worst local edit at each replacement size by scanning the *whole* word."""
from hashlib import sha256
from pathlib import Path

here=Path(__file__).resolve().parent
seed=(here.parents[1]/"research-round-1/05-08/08-word-3749.txt").read_text().strip()
assert sha256(seed.encode()).hexdigest()=="7db47121a2cae5ea53b126500929c749fa351721082d28938a4fad8b84466147"
total=0
for line in (here/"splice.log").read_text().splitlines():
    fields=line.split()
    r,l,attempts,live,worst,pos,code=map(int,fields[1::2])
    assert attempts==(len(seed)-r+1)*2**l and live==0
    total+=attempts
    word=seed[:pos]+''.join("ab"[(code>>j)&1] for j in range(l))+seed[pos+r:]
    for h in range(3,len(word)//3+1):
        blocks=[word[i*h:(i+1)*h].count('b') for i in range(3)]
        for start in range(len(word)-3*h+1):
            if blocks[0]==blocks[1]==blocks[2]:break
            if start+3*h<len(word):
                for j in range(3):
                    blocks[j]+=(word[start+(j+1)*h]=='b')-(word[start+j*h]=='b')
        else:
            continue
        break
    assert h==worst and len(word)==3750
    print("r",r,"least forbidden period",h,"first position",start)
print("all attempted edits, with repetitions across positions/sizes",total)
