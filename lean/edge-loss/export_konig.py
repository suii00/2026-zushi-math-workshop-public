"""Add an export of untrusted profiles to either finite checker."""
from pathlib import Path
import sys

src = Path(sys.argv[1]).read_text()
marker = "    roots();"
if src.count(marker) != 1:
    raise ValueError("expected roots()")
bits = "p.flags" if "int tag,flags=0;" in src else "0"
extra = r'''
    size_t total=0;
    for(const auto& g:P)total+=g.size();
    cerr<<(sizeof P / sizeof P[0])<<" "<<total<<'\n';
    for(const auto& g:P)for(int i:g){
        const auto& p=T[i];
        cerr<<p.tag<<" "<<KEY;
        for(int v:p.cells)cerr<<" "<<v;
        cerr<<'\n';
    }
'''
print(src.replace(marker, marker + extra.replace("KEY", bits)))
