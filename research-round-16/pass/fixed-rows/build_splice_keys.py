"""Convert the audited prefix-family results to the natural 73-bit splice table."""

import argparse
from pathlib import Path
import re
from tempfile import NamedTemporaryFile

FAMILIES = (
    ["equal-min0-row76"]*3
    + ["adjacent-min0-even-row76"]*6
    + ["adjacent-min0-odd-row76"]*6
    + ["equal-min1-even-rows64-76"]*3
    + ["equal-min1-odd-rows64-76"]*3
    + ["adjacent-min1-even-rows64-76"]*6
    + ["adjacent-min1-odd-rows64-76"]*6
)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=Path, default=here/"all-prefix-keys76.log")
    parser.add_argument("--second", type=Path, default=here/"high-two-keys76.log")
    parser.add_argument("--third", type=Path)
    parser.add_argument("--output", type=Path, default=here/"splice-keys.tsv")
    args = parser.parse_args()
    first = re.findall(r"^arm (\d+): natural ([0-9a-f]{19}),.* replacement (\d+)$",
                       args.first.read_text(), flags=re.M)
    if [int(i) for i, _, _ in first] != list(range(len(FAMILIES))):
        raise ValueError("missing or unordered diagonal key records")
    second = re.findall(r"^([0-9a-f]{19}) (\d+) \d+ (min2-gap[0-3]-rows64-76)$",
                        args.second.read_text(), flags=re.M)
    if not second:
        raise ValueError("missing width-32 key records")
    third = []
    if args.third:
        third = re.findall(r"^([0-9a-f]{19}) (\d+) \d+ (min3-gap[0-4]-rows48-63)$",
                           args.third.read_text(), flags=re.M)
        if not third:
            raise ValueError("missing width-16 key records")
    keys = {}
    candidates = [(mask, count, FAMILIES[int(i)]) for i, mask, count in first]+second+third
    for mask, count, family in candidates:
        key, count = int(mask,16), int(count)
        if not 0 <= key < 2**73 or count < 1:
            raise ValueError("invalid splice key or state count")
        if count > keys.get(key, (0, ""))[0]:
            keys[key] = count, family
    with NamedTemporaryFile(mode="w", encoding="ascii", dir=args.output.parent, delete=False) as destination:
        destination.write("lo64\thi9\tcount\tfamily\n")
        for key, (count,family) in sorted(keys.items()):
            destination.write(f"{key&(2**64-1)}\t{key>>64}\t{count}\t{family}\n")
    Path(destination.name).replace(args.output)
    print(f"{len(keys)} keys, {sum(count for count, _ in keys.values())} counted states")


if __name__ == "__main__":
    main()
