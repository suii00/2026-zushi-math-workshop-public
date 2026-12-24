"""Generate the untrusted six-bit integer. Lean compares it to the archived array."""
from pathlib import Path
from zipfile import ZipFile
import re
root=Path(__file__).resolve().parents[2]
with ZipFile(root/'research-round-4/gale/gale-round4.zip') as z:
    source=z.read(next(n for n in z.namelist() if n.endswith('/RowArray31.lean'))).decode()
codes=list(map(int,re.search(r'#\[(.*?)\]',source,re.S).group(1).replace(',',' ').split()))
assert len(codes)==5456 and max(codes)<64
literal=sum(x<<(6*i) for i,x in enumerate(codes))
print('import PackedRows\nnamespace Gale\ndef packedCodes31 : Nat :=',hex(literal),'\nend Gale')
