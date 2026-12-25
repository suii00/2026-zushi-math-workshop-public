from pathlib import Path

src = Path('check_one_gap.cpp').read_text()
mark = '    roots();'
assert src.count(mark) == 1
print(src.replace(mark, r"""
    int n=0;
    for(auto& v:P)n+=int(v.size());
    cerr<<types<<" "<<n<<'\n';
    for(auto& v:P)for(int i:v){
        auto& p=T[i];cerr<<p.tag<<" "<<p.flag;
        for(int z:p.cells)cerr<<" "<<z;
        cerr<<'\n';
    }
"""))
