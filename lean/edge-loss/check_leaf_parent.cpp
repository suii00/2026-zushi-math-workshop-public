// LeafParent.md. A leaf x, its parent p, one large component H and
// possibly other rooted trees at p. Always finish with p empty.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
using Costs=array<int,S>;
int score(const Profile &z,const Costs &c) {
    int best=missing;
    for (int i=0;i<S;++i) if (z.v[i]!=missing)
        best=max(best,z.v[i]+c[i]);
    for (int i=S;i<N;++i) if (z.v[i]!=missing) {
        auto [a,b]=slots[i-S];
        int v=z.v[i]+c[a]+c[b];
        best=max(best,(v+(v>0))/2); // ceil(v/2) for both signs
    }
    return best;
}

// Project to H at a single neighbour of p. Charge all extra hands.
Costs two_vertices() {
    Costs c;
    for (int i=0;i<W;++i) {
        int x=1,p=1,s=0;
        for (char ch:words[i]) {
            if (ch=='U') {
                if (p) { ++s; x=0; }
                p=1;
                continue;
            }
            if (!p) { ++s; x=0; }
            if (ch=='D') { s+=x; x=1; }
            if (ch=='C') { ++s; x=0; }
            p=0;
        }
        s+=p;
        c[2*i]=c[2*i+1]=5*(1-s)-fee[i];
    }
    return c;
}

// Project to p. Its last bit is charged one hand if not forced empty.
Costs one_vertex() {
    Costs c;
    for (int i=0;i<W;++i) {
        int x=1,s=0;
        for (char ch:words[i]) {
            if (ch=='U') { s+=x; x=1; }
            else { s+=(ch=='C'); x=0; }
        }
        c[2*i+1]=1-5*s-fee[i];
        c[2*i]=c[2*i+1]-5;
    }
    return c;
}

Family collect(const string &dir) {
    set<array<int,41>> data;
    auto load=[&](string name,initializer_list<size_t> sizes) {
        ifstream in(dir+"/"+name+".rows");
        assert(in);
        for (size_t n:sizes) {
            Family f;
            rank_three::read(in,f,n);
            for (const auto &v:rank_three::pack(f)) if (v[1]==missing)
                data.insert(v);
        }
        in>>ws;
        assert(in.eof());
    };
    load("chain",{12172});
    load("products",{4168});
    load("leaf_theta_contacts",{14094});
    load("leaf_mandatory_entry",{13949});
    load("leaf_optional_entry",{17751});
    load("split_pair",{11811});
    load("mixed_leaf",{11599});
    load("cycle_pair",{11649});
    load("leaf_parents",{11770});
    load("leaf_twins",{11687});
    load("paired_contacts",{1679});
    load("contact_sets",{487,4249});
    load("peel_contact",{549,205});
    load("wide_contacts",{549,1786});
    load("three_contacts",{487,2417});
    load("tricyclic_contact",{487,1258});
    auto all=rank_three::unpack<Family>({data.begin(),data.end()});
    Family kept;
    for (const auto &z:all) add_ac(kept,z);
    for (const auto &z:all) assert(covers(kept,z));
    cout<<"distinct "<<all.size()<<" retained "<<kept.size()<<endl;
    return kept;
}

void verify(const Family &h,const Family &trees) {
    auto a=two_vertices(),b=one_vertex();
    int j[2]={100,100},weak=0;
    for (const auto &v:h) {
        assert(good(v));
        int k=score(v,a);
        j[v.t]=min(j[v.t],k);
        assert(k>=-2-v.t);
        weak+=(k< -2);
    }
    cout<<"minimum J "<<j[0]<<" "<<j[1]<<" below -2 "<<weak<<endl;

    auto enough=[&](const Profile &z) { return score(z,b)+5*z.t>=0; };
    vector<Family> need(trees.size());
    int tests=0,fail=0;
    for (size_t i=0;i<trees.size();++i) if (trees[i].v[0]==missing) {
        for (const auto &v:h) {
            ++tests;
            if (!enough(merge_at_root(trees[i],v))) {
                ++fail;
                need[i].push_back(v);
            }
        }
    }
    cout<<"trees x H "<<tests<<" revisit "<<fail<<endl;
    int parts=0,refined=0;
    for (const auto &p:trees) for (const auto &q:trees) if (q.v[0]==missing) {
        ++parts;
        auto t=merge_at_root(p,q);
        size_t i=0;
        while (i<trees.size() && !weaker(trees[i],t)) ++i;
        assert(i<trees.size() && trees[i].v[0]==missing);
        for (const auto &v:need[i]) {
            ++refined;
            assert(enough(merge_at_root(t,v)));
        }
    }
    cout<<"decompositions "<<parts<<" refined "<<refined<<endl;
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==3);
    build_rules();
    auto trees=find_tree_family();
    assert(trees.size()==222);
    positive_limit=12;
    auto h=collect(argv[1]);
    verify(h,trees);
    ofstream out(argv[2]);
    rank_three::write(out,h);
    out.close();
    assert(out);
}
