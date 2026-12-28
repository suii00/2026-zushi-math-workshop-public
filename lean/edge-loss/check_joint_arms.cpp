// The two sides can have different ranks, sizes and profiles.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "arm_pair_scores.hpp"

namespace {
// RestoredNeighbor.md, Section 3. If this test passes on one side,
// take the centre and the opposite side for X.
bool serves(const Profile &y) {
    const auto &v=y.v;
    assert(words[1]=="D" && words[2]=="U" && words[4]=="DD" && words[5]=="DL");
    assert(words[6]=="DU" && words[7]=="UC" && words[9]=="UL");
    int b=max({v[3],v[4],v[5],v[9],v[11]-5,v[13]+5,v[15]-5,v[19]});
    int a=max({b,v[3]+5,v[9]+5,v[11]});
    if (!y.t) return b>=-2 && a>=0;
    int p=max(v[2],v[8]),q=v[12]+5;
    int l=max({a,p+5,q}),m=max({a,p,q}),h=max({b,p,q-5});
    return b>=-6 && a>=-4 && l>=-1 && m>=-3 && h>=-4 && (l>=0 || b>=-5);
}

Family read_arms(const string &base,bool refine) {
    set<array<int,41>> weak;
    auto input=[&](const string &name,initializer_list<size_t> groups) {
        ifstream in(base+"/"+name+".rows");
        assert(in);
        for (size_t n:groups) {
            Family f;
            rank_three::read(in,f,n);
            for (const auto &z:f) {
                assert(good(z));
                if (z.v[0]==missing && !serves(z)) {
                    array<int,41> row;
                    row[0]=z.t;
                    copy(z.v.begin(),z.v.end(),row.begin()+1);
                    weak.insert(row);
                }
            }
        }
        in >> ws;
        assert(in.eof());
    };
    input("chain",{12172});
    input("products",{4168});
    if (refine) {
        input("joint_theta_contacts",{14922});
        input("joint_mandatory_entry",{14096});
    } else {
        input("theta_contacts",{14499});
        input("mandatory_entry",{14036});
    }
    input("optional_entry",{17208});
    input("split_pair",{11811});
    input("mixed_leaf",{11599});
    input("cycle_pair",{11649});
    input("leaf_parents",{11770});
    input("leaf_twins",{11687});
    input("paired_contacts",{1679});
    input("contact_sets",{487,4249});
    input("peel_contact",{549,205});
    input("wide_contacts",{549,1786});
    input("three_contacts",{487,2417});
    input("tricyclic_contact",{487,1258});
    return rank_three::unpack<Family>({weak.begin(),weak.end()});
}

Profile join_arms(const Profile &p,const Profile &q) {
    auto first=merge_at_root(merge_at_root(leaf(),p),q);
    auto second=merge_at_root(merge_at_root(leaf(),q),p);
    assert(first.t==second.t && first.t==(1-p.t)*(1-q.t));
    return max_v(first,second,first.t);
}

int verify(const Family &arms) {
    int tests=0,raw=0,failures=0;
    for (size_t i=0;i<arms.size();++i) for (size_t j=i;j<arms.size();++j) {
        ++tests;
        if (good(join_arms(arms[i],arms[j]))) continue;
        ++raw;
        for (int r=0;r<5;++r) for (int s=0;s<5;++s) {
            auto a=arm_round(arms[i],r),b=arm_round(arms[j],s);
            auto z=arm_round(join_arms(a,b),(1+r+s)%5);
            if (!good(z)) {
                assert(!arms[i].t && !arms[j].t && r==4 && s==4);
                ++failures;
            }
        }
    }
    cout<<"remaining "<<arms.size()<<" pairs "<<tests<<" raw "<<raw
        <<" after residues "<<failures<<endl;
    return failures;
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    positive_limit=14;
    auto first=read_arms(argv[1],false),second=read_arms(argv[1],true);
    assert(verify(first)>0);
    assert(verify(second)==0);
}
