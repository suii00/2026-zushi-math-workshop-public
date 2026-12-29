"""Close the two sides of a prescribed edge in SpecialPairs and General."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_special import special


AUDIT = r"""
    // The initial move is D on the left, D on the right, or D on both.
    // Every subsequent synchronized pair must be an ordinary jump.
    using Rules=set<pair<int,int>>;
    array<Rules,3> starts;
    vector<set<string>> expanded;
    for (const auto& w:words) expanded.push_back(expand(w,6));
    auto jump=[](char a,char b) {
        return (a=='C' && b=='U') || (a=='U' && b=='C') ||
               (a=='D' && b=='L') || (a=='L' && b=='D');
    };
    for (int g=0; g<3; ++g) {
        const size_t l=g!=1, r=g!=0;
        for (int i=0; i<W; ++i) for (int j=0; j<W; ++j)
            for (const auto& a:expanded[i]) for (const auto& b:expanded[j]) {
                if (l && (a.empty() || a.front()!='D')) continue;
                if (r && (b.empty() || b.front()!='D')) continue;
                if (a.size()-l!=b.size()-r) continue;
                size_t k=0;
                while (k<a.size()-l && jump(a[l+k],b[r+k])) ++k;
                if (k==a.size()-l) starts[g].emplace(i,j);
            }
        assert(!starts[g].empty());
    }
    // A side is either the target (choice 0) or required empty (choice 1).
    auto bound=[](const Choice& p,int a,int b,int i,int j) {
        if (a>b) { swap(a,b); swap(i,j); }
        int h=ord[i][j];
        if (a==b) {
            const auto& t=a?p.y:p.x;
            int w=both(t[i],t[j]);
            return h<W?w:max(w,t[unordered_slot(h)]);
        }
        return max(both(p.x[i],p.y[j]),h<0?missing:p.mix[h]);
    };
    auto score=[&](const Choice& p,const Choice& q,const Rules& x,const Rules& y) {
        int best=missing;
        for (auto [i,j]:x) for (auto [k,l]:y)
            for (int a:{0,1}) for (int b:{0,1})
                best=max(best,both(bound(p,a,b,i,k),bound(q,1-a,1-b,j,l)));
        return best;
    };
    const auto& sides=paired[II].members;
    assert(!sides.empty());
    array<int,3> low;
    low.fill(1000000);
    for (const auto& left:sides) for (const auto& right:sides) {
        const auto& p=left.t;
        const auto& q=right.t;
        int k=0;
        for (int i=0; i<3; ++i) for (int j=i+1; j<3; ++j) {
            int v=score(p,q,starts[i],starts[j]);
            assert(v>=-4);
            low[k]=min(low[k],v);
            ++k;
        }
    }
    cout<<"starts";
    for (const auto& x:starts) cout<<" "<<x.size();
    cout<<", products "<<sides.size()*sides.size()<<", minima";
    for (int v:low) cout<<" "<<v;
    cout<<"\n";
"""


def main():
    folder = Path(__file__).resolve().parent
    previous = folder.parents[1] / "research-round-31/matching/check_quarter.cpp"
    general = (folder / "check_general.cpp").read_text(encoding="utf-8")
    if general.count("goal=6") != 1:
        raise ValueError("Unexpected threshold")
    sources = {
        "special": special(previous.read_text(encoding="utf-8")),
        "general": general.replace("goal=6", "goal=12"),
    }
    anchor = "    assert(!step(-1));"
    with TemporaryDirectory() as name:
        for kind, source in sources.items():
            if source.count(anchor) != 1:
                raise ValueError("Unexpected verifier for " + kind)
            driver = Path(name) / (kind + ".cpp")
            driver.write_text(source.replace(anchor, anchor + AUDIT), encoding="utf-8")
            exe = driver.with_suffix("")
            flags = "-std=c++20 -O3 -Wall -Wextra -Werror -pedantic".split()
            run(["c++", *flags, driver, "-o", exe], check=True)
            run([exe], check=True)


if __name__ == "__main__":
    main()
