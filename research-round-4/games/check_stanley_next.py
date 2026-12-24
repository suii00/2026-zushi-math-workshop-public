"""Check transfer tests by exact arithmetic against the earlier independent implementation."""
from fractions import Fraction
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/'research-round-2/games-sequences'))
from stanley_doubling import sample


def main():
    _, counts=sample(8192)
    path=HERE/'stanley-next.log'
    previous=None
    for record in path.read_text().splitlines()[1:]:
        k,ak,aa,h,hh,p,pp,old_upper,new_lower=map(int,record.split())
        assert (ak-k-3,aa-2*k-3)==(h,hh)
        if 2*k in counts:
            assert counts[k][:2]==(h,p) and counts[2*k][:2]==(hh,pp)
        lower=Fraction(new_lower,hh)-Fraction(old_upper,h)
        delta=Fraction(pp,hh)-Fraction(p,h)
        assert Fraction(607,9990)<=lower<=delta
        if k>=4096:
            print(k,'exact',delta,'lower',lower,'at least previous increase',delta>=previous)
        previous=delta


if __name__=='__main__':main()
