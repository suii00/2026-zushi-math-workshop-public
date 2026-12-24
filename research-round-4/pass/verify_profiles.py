"""Check the 14,286 witnesses by an independent sorted-triple calculation."""
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "research-round-2/games-sequences"))
from pass_states import independent_masks
from make_certificate import pass_table
from make_witnesses import representatives


def main():
    representatives_sorted = representatives(pass_table(332))
    suffix_maps = [independent_masks(83*r,r) for r in (1,2,4)]
    digest = hashlib.sha256()
    for expected, code in representatives_sorted:
        prefix = code // 16384, (code // 128) % 128, code % 128
        value = 0
        for d, masks in enumerate(suffix_maps):
            mask = masks.get(prefix,0)
            for j in range(8**d):
                value = 2*value + ((mask >> j)&1)
        if value != expected:
            raise ValueError((prefix,value,expected))
        digest.update(code.to_bytes(3,'little') + expected.to_bytes(10,'little'))
    print(json.dumps({"distinct_profiles":len(representatives_sorted),
                      "suffixes":73,
                      "answers_checked":73*len(representatives_sorted),
                      "ordered_13_byte_records_sha256":digest.hexdigest()},indent=2))


if __name__=="__main__":
    main()
