"""Independent audit using bytes.count on each literal interval.

No data or methods from the searcher are used. On the two-letter alphabet equal
periods and equal numbers of b's imply equality of both letter counts.
"""
import argparse
import hashlib
import json
from pathlib import Path


def inspect(word):
    if not word or set(word)-set(b'ab'):
        raise ValueError('word must be nonempty and use only a and b')
    count = 0
    violations = 0
    first = None
    for p in range(3, len(word)//3+1):
        for i in range(len(word)-3*p+1):
            count += 1
            j, k, end = i+p, i+2*p, i+3*p
            if word.count(b'b',i,j)==word.count(b'b',j,k)==word.count(b'b',k,end):
                violations += 1
                if first is None:
                    first = (i,p)
    return count, violations, first


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('path',type=Path,nargs='?',default=Path(__file__).with_name('08-word-3218.txt'))
    args=parser.parse_args()
    # The forbidden period-3 factor in the third control ends at the last byte.
    controls=[(b'ababab',0),(b'ababaabab',0),(b'aabbabbabb',1),(b'abbabbabb',1)]
    for control, expected in controls:
        if inspect(control)[1] != expected:
            raise ValueError(('control failure', control, inspect(control)))
    raw=args.path.read_bytes()
    word=raw.removesuffix(b'\n')
    count,violations,first=inspect(word)
    print(json.dumps(dict(length=len(word),period_min=3,period_max=len(word)//3,
                          start_period_pairs=count,violations=violations,first=first,
                          sha256_file=hashlib.sha256(raw).hexdigest(),
                          sha256_word=hashlib.sha256(word).hexdigest()), indent=2))
    raise SystemExit(int(violations>0))
