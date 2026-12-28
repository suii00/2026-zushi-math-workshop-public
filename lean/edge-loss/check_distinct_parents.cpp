// DistinctParents.md. Use the parent-empty side of LeafParent.md so that
// every omitted edge at a can be repaired with at most one final jump.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"

namespace {
Family rows(const string &name,size_t expected) {
    ifstream in(name);
    Family f;
    rank_three::read(in,f,expected);
    in>>ws;
    assert(in.eof());
    return f;
}

// The final leaf x can insert a free C before every consuming action.
bool enough(const Profile &z) {
    assert(!z.t);
    array<int,S> credit;
    for (int i=0;i<W;++i) {
        int held=1,s=0;
        for (char c:words[i]) {
            if (c=='U') { s+=held; held=1; }
            else { s+=(c=='C'); held=0; }
        }
        credit[2*i+1]=1-fee[i]-5*s;
        credit[2*i]=credit[2*i+1]-5;
        for (int j=2*i;j<=2*i+1;++j) if (z.v[j]+credit[j]>=0) return true;
    }
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        if (z.v[i]+credit[a]+credit[b]>=-1) return true;
    }
    return false;
}

bool join(const Profile &u,const Profile &v) {
    assert(u.t && v.t);
    auto x=merge_at_root(merge_at_root(leaf(),u),v);
    auto y=merge_at_root(merge_at_root(leaf(),v),u);
    assert(!x.t && !y.t);
    return enough(max_v(x,y,0));
}

long parts(const Family &ys,const Family &ss) {
    Family u,v;
    for (const auto &y:ys) if (large(y))
        add_ac(u,merge_at_root(leaf(),one_step(y)));
    for (const auto &s:ss) if (!s.t) add_ac(v,merge_at_root(leaf(),s));
    for (const auto &a:u) for (const auto &b:v) assert(join(a,b));
    return static_cast<long>(u.size())*v.size();
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    const string dir=string(argv[1])+"/";
    auto two=rows(dir+"products.rows",4168),four=rows(dir+"parent.rows",19705);
    Family trees,cacti,small,three;
    ifstream in(dir+"three.rows");
    int rank,word_count,fields,no_value;
    assert(in>>rank>>word_count>>fields>>no_value);
    assert(rank==3 && word_count==W && fields==N && no_value==missing);
    rank_three::read(in,cacti,487);
    rank_three::read(in,trees,222);
    rank_three::read(in,small,8969);
    rank_three::read(in,three,11657);
    in>>ws;
    assert(in.eof());
    positive_limit=12;
    cout<<"nontrivial "<<parts(trees,four)<<" "<<parts(cacti,three)<<" "
        <<parts(two,two)<<" "<<parts(three,cacti)<<" "<<parts(four,trees)<<endl;
    auto e=leaf(),u=merge_at_root(e,one_step(e));
    int raw=0,low=0,pair=0;
    for (const auto &s:four) if (!s.t && !join(u,merge_at_root(e,s))) ++raw;
    for (const auto &s:three) if (!s.t) {
        ++low;
        assert(join(u,merge_at_root(e,s)));
    }
    for (const auto &w:four) if (w.t) {
        ++pair;
        assert(join(u,merge_at_root(e,merge_at_root(e,w))));
    }
    cout<<"raw misses "<<raw<<" rank three "<<low<<" two leaves "<<pair<<endl;
}
