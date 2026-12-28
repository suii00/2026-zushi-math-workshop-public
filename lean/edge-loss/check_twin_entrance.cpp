// TwinEntrance.md. Outer square at a leaf root, rank five.
#include "twin_entrance.hpp"

namespace {
int price(const P &t,const P &s,bool cut) {
    auto z=M(t,s);
    return cut?square(one_step(z),true):square(z);
}

void easy(const TwinInput &g) {
    for (const auto &p:g.three) assert(square(M(p,leaf()),true)>=0);
    cout<<"third leaf "<<g.three.size()<<endl;
    for (int r:{2,3}) {
        long count=0;
        for (const auto &y:g.at(4-r)) for (const auto &s:g.at(r)) if (large(s)) {
            ++count;
            assert(price(y,s,false)>=0);
        }
        cout<<"contribution "<<r<<" bridge "<<count<<endl;
    }
}

// A covered tree row need not be realized by that small tree. Check every
// production with this output before attributing a path shape to a failure.
void refine(const F &trees,const map<int,F> &weak) {
    const auto e=leaf();
    int examined=0;
    for (auto [i,rows]:weak) {
        if (i==0) continue;
        assert(i==1 || i==4);
        for (int depth=0;depth<=(i==1?0:2);++depth) {
            int k=depth?3-depth:i;
            for (const auto &p:trees) for (const auto &q:trees) {
                auto t=M(p,q);
                if (!weaker(trees[k],t)) continue;
                for (int j=0;j<depth;++j) t=M(e,t);
                for (const auto &s:rows) {
                    ++examined;
                    if (price(t,s,true)>=0) continue;
                    if (depth==0) {
                        auto z=M(t,s);
                        auto w=max_v(z,M(M(p,s),q),z.t);
                        if (square(one_step(w),large(q))>=0) continue;
                    }
                    assert(i==4 && !large(p) && &q==&trees[2-depth]);
                }
            }
        }
    }
    cout<<"tree refinements "<<examined<<endl;
}

void largest(const TwinInput &g,bool cut) {
    map<int,F> weak;
    int count=0;
    for (size_t i=0;i<g.zero.size();++i) for (const auto &s:g.at(cut?3:4)) {
        ++count;
        if (price(g.zero[i],s,cut)<0) weak[i].push_back(s);
    }
    cout<<"four cut "<<cut<<" tried "<<count<<" misses";
    for (auto [i,rows]:weak) cout<<" "<<i<<"/"<<rows.size();
    cout<<endl;
    if (cut) {
        refine(g.zero,weak);
        return;
    }
    for (const auto &[i,rows]:weak) {
        assert(i==4);
        for (const auto &s:rows) assert(s.t);
    }
    const auto &t=g.zero[4];
    long bridges=0,cuts=0;
    for (int i=0;i<=4;++i) for (const auto &p:g.at(i)) if (p.t)
        for (const auto &q:g.at(4-i)) if (!q.t) {
            ++bridges;
            assert(price(t,M(p,q),false)>=0);
        }
    for (int j:{0,1}) for (const auto &p:g.at(3-j)) if (p.t && large(p))
        for (const auto &q:g.at(j)) {
            ++cuts;
            assert(price(t,obligatory(p,q),false)>=0);
        }
    cout<<"mandatory bridge "<<bridges<<" cuts "<<cuts<<endl;
}

void avoidable(const TwinInput &g) {
    long count=0;
    const auto e=leaf();
    for (int i:{0,4}) {
        const auto &t=g.zero[i];
        for (const auto &p:g.three) assert(price(t,M(p,e),true)>=0);
        for (int j=0;j<=3;++j) {
            F left;
            for (const auto &u:g.at(j)) add_ac(left,reserve(u));
            for (const auto &u:left) for (const auto &v:g.at(3-j)) if (large(v)) {
                ++count;
                auto z=M(M(t,u),v),w=M(M(t,v),u);
                assert(square(max_v(z,w,z.t))+5*u.t>=0);
            }
        }
    }
    cout<<"last edge "<<2*g.three.size()<<" avoidable "<<count<<endl;
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    TwinInput g(argv[1]);
    easy(g);
    largest(g,false);
    largest(g,true);
    avoidable(g);
}
