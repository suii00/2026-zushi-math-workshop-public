"""Four.md. Two attachment vertices at distance three in a component."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_three import adjacent, component, instrument, three


EXTRA = r"""
// Eight vertices, path 0,1,2,3 and independent set 0,2,4,5.
void eight() {
    vector<pair<int,int>> free_edges;
    int target=1+4+16+32;
    for (int i=1;i<=128;i*=2) for(int j=1;j<i;j*=2) {
        if ((i&target) && (j&target)) continue;
        if (j<=4 && i==2*j) continue;
        free_edges.push_back({i,j});
    }
    assert(free_edges.size()==19);
    int total=0;
    for(int mask=0;mask<(1<<19);++mask) {
        int adj[256]={};
        auto edge=[&](int i,int j){adj[i]|=j;adj[j]|=i;};
        edge(1,2); edge(2,4); edge(4,8);
        for(int k=0;k<19;++k) if(mask&(1<<k))
            edge(free_edges[k].first,free_edges[k].second);
        int seen=15;
        for(int k=0;k<4;++k)
            for(int i=1;i<=128;i*=2) if(i&seen) seen|=adj[i];
        if(seen!=255) continue;
        ++total;
        auto two=[&](auto& rec,int p)->bool {
            if(!(p&(p-1))) return false;
            bool independent=true;
            for(int q=p;q;q&=q-1) {
                int b=q&-q;
                if(adj[b]&p) independent=false;
                for(int r=adj[b]&p;r;r&=r-1) for(int s=adj[b]&~p;s;s&=s-1)
                    if(rec(rec,p^b^(r&-r)^(s&-s))) return true;
            }
            return independent;
        };
        assert(two(two,255^7));
    }
    cout<<"eight "<<(1<<19)<<" "<<total<<endl;
}
// Masks mark holes, in order a,b,c. d belongs to the child table.
int toggle(int p, int t, char op) {
    if (op=='C') return p&t ? p^t : -1;
    if (p&t) return -1;
    if (op=='D') return p^t;
    if ((op=='L') != bool(p&2)) return -1;
    assert(op=='L' || op=='U');
    return p^t^2;
}
set<int> holes(const string& a,const string& d) {
    set<int> ends;
    set<Triple> seen;
    vector<Triple> todo{{0,0,0}};
    while (!todo.empty()) {
        auto s=todo.back();
        todo.pop_back();
        if (!seen.insert(s).second) continue;
        auto [p,i,j]=s;
        if (p==1 || p==4) todo.push_back({p^7,i,j});
        if (i<int(a.size())) {
            int q=toggle(p,1,a[i]);
            if(q>=0) todo.push_back({q,i+1,j});
        }
        if (j<int(d.size())) {
            char op=d[j]=='C'?'U':d[j]=='U'?'C':d[j]=='D'?'L':'D';
            int q=toggle(p,4,op);
            if(q>=0) todo.push_back({q,i,j+1});
        }
        if (i==int(a.size()) && j==int(d.size())) ends.insert(p);
    }
    return ends;
}
int value(int p,int low) {
    int h=0;
    for(int i=p;i;i&=i-1) ++h;
    if (!h) return missing;
    if (low<0) return h<=2 || p==7 ? 0 : -4;
    if (h==1) return (p&low)?-2:2;
    if (h==2) return (p&low)?2:-2;
    return -2;
}
using Scores=array<array<array<int,2>,W>,W>;
vector<Scores> make_scores() {
    vector<Scores> all;
    eight();
    for(int low:{-1,0,1,2,4,8,9}) {
        Scores f;
        for(int u=0;u<W;++u) for(int v=0;v<W;++v) {
            f[u][v].fill(missing);
            for(const string& d:expand(words[v],6))
                for(int p:holes(words[u],d)) for(int i:{0,1})
                    f[u][v][i]=max(f[u][v][i],value(p+8*i,low));
        }
        all.push_back(f);
    }
    return all;
}
Table corridor(const Choice& p,const Scores& f) {
    Table z;
    z.fill(missing);
    for(int u=0;u<W;++u) for(int v=0;v<W;++v)
        for(int i:{0,1}) z[u]=max(z[u],both(f[u][v][i],(i?p.y:p.x)[v]));
    for(int j=W;j<N;++j) {
        auto [u,w]=slots[j-W];
        for(int k=0;k<R;++k) {
            auto [v,t]=indices[k];
            for(int i:{0,1}) for(int l:{0,1}) {
                int sub=missing;
                if(i!=l) sub=p.mix[i?ord[t][v]:k];
                else if(k>=W) sub=(i?p.y:p.x)[unordered_slot(k)];
                z[j]=max(z[j],both(sub,both(f[u][v][i],f[w][t][l])));
            }
        }
    }
    clip(z);
    return z;
}
"""

RULE = r"""
    static const auto gains=make_scores();
    for (const auto& [p,h]:part[I].members)
        if (p.x[0]==missing && (g<0 || h==g-1))
            for (const auto& f:gains) put(PATH,corridor(p,f));"""


def example():
    # Direct play on the seven-vertex tree, without the external words.
    from functools import cache
    from itertools import combinations, permutations

    edges = ("ab", "bc", "cd", "dg", "be", "ef")
    vertices = frozenset("abcdefg")

    def adjacent(u, v):
        return u+v in edges or v+u in edges

    paths = [(u, v, w) for u, v, w in permutations(vertices, 3)
             if adjacent(u, v) and adjacent(v, w)]

    @cache
    def score(p):
        return max((score((p-{u, v}) | {w}) for u, v, w in paths
                    if u in p and v in p and w not in p), default=len(p))

    alpha = max(k for k in range(8) for a in combinations(vertices, k)
                if all(not adjacent(u, v) for u, v in combinations(a, 2)))
    print("tree", alpha, *(score(vertices-{v for j, v in enumerate("abcd")
                                            if mask & (1 << j)})
                           for mask in range(1, 16)), flush=True)


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    source = three(adjacent(component(instrument(
        (folder / "check_general.cpp").read_text(encoding="utf-8"),
        previous.read_text(encoding="utf-8"),
    ))))
    for anchor, insert in (("bool step(int g) {", EXTRA),
                            ("put(G,p.close(b,r,0,4));", RULE)):
        if source.count(anchor) != 1:
            raise ValueError(anchor)
    source = source.replace("bool step(int g) {", EXTRA+"bool step(int g) {")
    source = source.replace("put(G,p.close(b,r,0,4));", "put(G,p.close(b,r,0,4));"+RULE)
    with TemporaryDirectory() as name:
        driver = Path(name) / "four.cpp"
        driver.write_text(source, encoding="utf-8")
        exe = driver.with_suffix("")
        flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
        run(["c++", *flags, driver, "-o", exe], check=True)
        run([exe], check=True)


if __name__ == "__main__":
    example()
    main()
