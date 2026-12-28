// RankFiveCore.md. Distinguish the last two bridge joins before weakening.
#define CHECK_CACTUS_EARS
#include "check_unicyclic_sharp.cpp"

#ifdef NDEBUG
#error "Assertions required"
#endif

namespace {
int field(const Profile &a, const string &w) { return a.v[index_of(w)]; }

array<int, 2> boundary(const Profile &a) {
    auto f=[&](const string &w) { return field(a,w+"_"); };
    int b=max({f("D"),f("U"),f("DD"),f("DL")-5,f("DU")+5,
               f("UC")-5,f("UL")});
    return {b,max({b,f("D")+5,f("DD")+5,f("DL")})};
}

array<int, 3> compulsory_c(const Profile &a) {
    int b=max({field(a,"D_"),field(a,"DD_"),field(a,"U_")-5});
    int u=max({field(a,"U_"),field(a,"U")-5,field(a,"UL")-5});
    return {b,max(b,field(a,"DD_")+5),u};
}
}

int main() {
    build_rules();
    const auto trees=find_tree_family();
    assert(trees.size()==222);
    const auto e=leaf();
    assert(weaker(trees[0],e) && weaker(e,trees[0]));
    array<array<int, 5>, 2> low;
    for (auto &r:low) r.fill(100);
    array<int, 2> count{};
    array<int, 2> weak{};
    for (int i=0; i<(int)trees.size(); ++i) {
        const auto &a=trees[i];
        assert((field(a,"")!=missing)==(i==0));
        auto [d,h,u]=compulsory_c(a);
        auto &r=low[a.t];
        r[2]=min(r[2],d);
        r[3]=min(r[3],h);
        if (a.t==0) r[4]=min(r[4],u);
        if (i!=0) {
            ++count[a.t];
            auto [b,q]=boundary(a);
            r[0]=min(r[0],b);
            r[1]=min(r[1],q);
        }
        for (int j=0; j<(int)trees.size(); ++j) {
            auto p=merge_at_root(a,trees[j]);
            assert(covers(trees,p));
            if (p.t && boundary(p)[1]<=-2) {
                assert(i==0 && j==1);
                ++weak[0];
            }
            auto q=merge_at_root(e,p);
            if (q.t && boundary(q)[1]<=-2) {
                assert(i==0 && j==0);
                ++weak[1];
            }
        }
    }
    assert(weak[0]==1 && weak[1]==1);
    assert((low[0]==array<int, 5>{-1,2,-3,0,-3}));
    assert((low[1]==array<int, 5>{-4,-2,-7,-4,100}));
    cout<<"trees "<<trees.size()<<" pairs "<<trees.size()*trees.size()
        <<" weak "<<weak[0]<<" "<<weak[1]<<"\n";
    for (int t:{0,1}) {
        cout<<"bit "<<t<<" nonsingletons "<<count[t]<<" minima";
        for (int v:low[t]) if (v<100) cout<<" "<<v;
        cout<<"\n";
    }
}
