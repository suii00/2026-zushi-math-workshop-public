"""Check all selected 137116 words against the independent sorted-triple move DP."""
import hashlib
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-2/games-sequences'))
from pass_states import independent_masks
from make_certificate import pass_table
from large_witnesses import representatives


def reverse_lanes(mask, radix):
    """Convert the DP's increasing (a,b,c) bit numbering to the Lean fold order."""
    field = (1 << radix)-1
    result = 0
    for _ in range(radix*radix):
        result = (result << radix) | (mask & field)
        mask >>= radix
    assert not mask
    return result


def main():
    items, split = representatives(pass_table(1024))
    split = set(split)
    sources = [independent_masks(256,1),independent_masks(512,2),
               independent_masks(1024,4),independent_masks(1024,8)]
    # Only the value of a mask matters when its bit convention is converted.
    converted = [{m:reverse_lanes(m,2**d) for m in set(src.values())|{0}}
                 for d,src in enumerate(sources)]
    digest = hashlib.sha256()
    refined = 0
    last = -1
    for short,long,code in items:
        q=(code//65536,code//256%256,code%256)
        low=[converted[d][sources[d].get(q,0)] for d in range(3)]
        assert short == low[0]+2*low[1]+512*low[2]
        if short in split:
            assert max(q)<128 and long==converted[3][sources[3].get(q,0)]
            refined += 1
        else:
            assert long==0
        rank=short*(1<<512)+long
        assert last<rank
        last=rank
        digest.update(code.to_bytes(3,'little'))
        digest.update(short.to_bytes(10,'little'))
        digest.update(long.to_bytes(64,'little'))
    print(f'{len(items)} selected words; {refined} refined words; {len(split)} split short profiles')
    print(f'{len(items)*73+refined*512} individual outcomes checked by the independent implementation')
    print('sha256 of (3-byte word, 10-byte short profile, 64-byte long profile):',digest.hexdigest())


if __name__=='__main__':
    main()
