"""Locate the first prefix that defeats every code of image lengths 1, 2, or 3."""
import subprocess
import sys
binary=sys.argv[1]
lo,hi=0,84
while lo+1<hi:
    mid=(lo+hi)//2
    out=subprocess.check_output([binary,'all','0',str(mid),'1'],text=True).strip()
    if out.startswith('survivor'):
        lo=mid
    else:
        hi=mid
for n in (lo,hi):
    out=subprocess.check_output([binary,'all','0',str(n),'1'],text=True).strip()
    print('prefix edges',n,out)
