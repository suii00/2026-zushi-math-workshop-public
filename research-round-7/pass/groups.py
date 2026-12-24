"""Recover representatives of every strict four-column refinement."""
from collections import defaultdict
from pathlib import Path
import sys
import gzip

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-6/pass'))
from four_columns import pass_table, representatives, signatures


def refined_representatives():
    table = pass_table(1024)
    old, split = representatives(table)
    old_index = {(s,t):i for i,(s,t,q) in enumerate(old)}
    split = set(split)
    sig = [signatures(table,d) for d in range(5)]
    groups = defaultdict(dict)
    for a in range(64):
        for b in range(64):
            for c in range(64):
                q = a*65536 + b*256 + c
                s = sig[0].get(q,0) + 2*sig[1].get(q,0) + 512*sig[2].get(q,0)
                t = sig[3].get(q,0) if s in split else 0
                groups[old_index[s,t]].setdefault(sig[4].get(q,0),q)
    return [(k, sorted(v.items())) for k,v in sorted(groups.items()) if len(v)>1]


if __name__ == '__main__':
    groups = refined_representatives()
    records=[]
    for k, pairs in groups:
        for value, code in pairs:
            records.append(f'{k}\t{code}\t{hex(value)}\n')
    Path(__file__).with_name('groups.tsv.gz').write_bytes(gzip.compress(''.join(records).encode(),mtime=0))

    print('split groups',len(groups),'replacement prefixes',sum(len(p) for _,p in groups))
    print('group sizes',sorted({len(p) for _,p in groups}))
