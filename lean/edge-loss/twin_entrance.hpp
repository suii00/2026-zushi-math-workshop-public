#pragma once
// TwinEntrance.md. Prices at the exterior of a square, and the previously
// verified bases. Keep the single-vertex row when the board is a singleton.
#include "rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
#include "stem_groups.hpp"
#include "arm_pair_scores.hpp"

namespace {
using P=Profile;
using F=Family;
using Credits=array<int,S>;
constexpr Credits open_square={
    -11,4,-1,-1,-16,4,-6,-6,-1,-1,-1,-1,-6,4,-21,-11,-6,-1,
    -11,-1,-21,-21,-26,-26,-11,-11,-16,-16,-26,-6,-31,-21,-6,-1};
constexpr Credits empty_square={
    -11,4,-1,-1,-16,4,-6,-6,-1,-1,-6,-6,-6,4,-21,-11,-6,-1,
    -11,-1,-21,-21,-26,-26,-16,-11,-16,-16,-26,-6,-31,-21,-6,-1};

int bound(const P &z,const Credits &cost,int residue) {
    auto v=arm_round(z,residue);
    int best=missing;
    for (int i=0;i<S;++i) if (v.v[i]!=missing) best=max(best,v.v[i]+cost[i]);
    for (int i=S;i<N;++i) if (v.v[i]!=missing) {
        auto [a,b]=slots[i-S];
        int sum=v.v[i]+cost[a]+cost[b];
        best=max(best,(sum+(sum>0))/2);
    }
    return best;
}

P M(const P &p,const P &q) { return merge_at_root(p,q); }
P obligatory(const P &p,const P &q) {
    assert(p.t && large(p));
    auto z=M(p,reserve(q));
    z.t=1;
    return z;
}
[[maybe_unused]] int square(const P &z,bool empty=false) {
    return bound(z,empty?empty_square:open_square,0)+5*z.t;
}

struct TwinInput {
    F zero,one,two,small,three,four;
    static void read_file(const string &path,F &rows,size_t n) {
        ifstream in(path);
        rank_three::read(in,rows,n);
        in>>ws;
        assert(in.eof());
    }
    explicit TwinInput(const string &dir) {
        build_rules();
        ifstream in(dir+"/three.rows");
        int rank,word_count,fields,no_value;
        assert(in>>rank>>word_count>>fields>>no_value);
        assert(rank==3 && word_count==W && fields==N && no_value==missing);
        rank_three::read(in,one,487);
        rank_three::read(in,zero,222);
        rank_three::read(in,small,8969);
        rank_three::read(in,three,11657);
        in>>ws;
        assert(in.eof());
        read_file(dir+"/products.rows",two,4168);
        read_file(dir+"/parent.rows",four,19705);
        positive_limit=12;
        assert(weaker(leaf(),zero[0]) && weaker(zero[0],leaf()));
        for (size_t i=1;i<zero.size();++i) assert(large(zero[i]));
    }
    const F &at(int r) const {
        assert(0<=r && r<=4);
        return r==0?zero:r==1?one:r==2?two:r==3?three:four;
    }
};
} // namespace
