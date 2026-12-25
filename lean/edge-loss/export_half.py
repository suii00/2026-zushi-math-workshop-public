"""Emit a checker variant exporting profiles to stderr."""
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
marker = '    // A leaf in A is the initial hole'
if source.count(marker) != 1:
    raise ValueError(marker)
extra = r'''
    int count=0;
    for(const auto& group:P)count+=group.size();
    cerr<<count<<'\n';
    for(const auto& group:P)for(int idx:group){
        const auto& p=T[idx];
        cerr<<p.tag<<' '<<p.flags;
        for(int v:p.cells)cerr<<' '<<v;
        cerr<<'\n';
    }
'''
print(source.replace(marker, extra+marker))
