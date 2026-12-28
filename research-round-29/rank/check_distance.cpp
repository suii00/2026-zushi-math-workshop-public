// Distance.md. Every fourth extension reduces the claimed score by one.
// Generate four finite sets of prices and then recheck every transition.
#include "../../lean/edge-loss/rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"
#include "../../lean/edge-loss/Rank29Prices.hpp"

namespace {
using namespace rank29;
using Pair=array<int,2>;

Price adjust(Price p,int phase) {
    if (!phase) {
        for (auto &x:p.d) x=Price::clip(x-1,cap);
        for (auto &r:p.h) for (auto &x:r) x=Price::clip(x-2,2*cap);
    }
    return p;
}

struct Stems {
    array<Prices,4> prices;
    explicit Stems(const Rows &trees) {
        Wires w;
        vector<Bridge> maps;
        for (const auto &p:trees) maps.emplace_back(p);
        const Prices start={Price::base(0),Price::base(1)};
        prices[0]=start;
        auto active=prices;
        int steps=0;
        for (int i=0;!active[i].empty();i=(i+1)%4) {
            int j=(i+1)%4;
            Prices next=prices[j];
            for (const auto &c:active[i]) {
                Source src(w,c);
                Prices candidates;
                for (const auto &m:maps) for (int b:{0,1}) if (m.output(b)==c.t)
                    insert_price(candidates,adjust(m.apply(src,b),j));
                for (const auto &z:candidates) insert_price(next,z);
            }
            active[i].clear();
            for (const auto &z:next)
                if (!covers_price(prices[j],z)) active[j].push_back(z);
            prices[j].swap(next);
            ++steps;
        }
        for (const auto &p:start) assert(covers_price(prices[0],p));
        long count=0;
        for (int i=0;i<4;++i) {
            int j=(i+1)%4;
            for (const auto &p:prices[i]) {
                Source src(w,p);
                for (const auto &m:maps) for (int b:{0,1}) if (m.output(b)==p.t) {
                    assert(covers_price(prices[j],adjust(m.apply(src,b),j)));
                    ++count;
                }
            }
        }
        cout<<"steps "<<steps<<" transitions "<<count<<endl;
    }
};

int half(int x) { return (x+(x>0))/2; }

int value(const Price &p,const Profile &q,int current) {
    if (q.v[2]+p.d[2]>=current) return current;
    int best=missing;
    for (int i=0;i<S;++i) {
        best=max(best,q.v[i]+p.d[i]);
        if (best>=current) return current;
    }
    for (int i=S;i<N;++i) {
        auto [a,b]=slots[i-S];
        best=max(best,half(q.v[i]+p.total(a,b)));
        if (best>=current) return current;
    }
    for (int i:anchor) for (int j=0;j<S;++j)
        best=max(best,half(q.total(i,j)+p.total(i,j)));
    assert(best>-100);
    return min(current,best);
}

// Delete some edges at the root. Use the old board's empty-root
// certificate or lose two pegs. Keep even very negative finite bounds.
Profile repair(const Profile &v,int bit) {
    auto q=v;
    q.t=bit;
    int shift=5*(v.t-bit);
    for (int i=0;i<S;++i) if (v.v[i]!=missing) {
        if (!(i&1)) q.v[i]=max(v.v[i]-10,v.v[i+1]);
        q.v[i]+=shift;
    }
    for (int i=S;i<N;++i) if (v.v[i]!=missing) {
        auto [a,b]=slots[i-S];
        q.v[i]+=2*shift-10*((!(a&1))+(!(b&1)));
        q.v[i]=max(q.v[i],q.total(a,b));
    }
    return q;
}

void check(const Stems &stems,const Rows &rows,int j) {
    const auto &prices=stems.prices[j];
    const int w[]={index_of("D"),index_of("U"),index_of("DD"),
                   index_of("DU"),index_of("UD")};
    Pair opening{999,999},raw=opening,lost=opening;
    for (const auto &p:prices) {
        int best=missing;
        for (int a:w) for (int b:w) best=max(best,half(p.total(a,b)));
        opening[p.t]=min(opening[p.t],best);
    }
    const auto point=leaf();
    int single=999;
    for (const auto &p:prices) if (p.t==point.t) single=value(p,point,single);
    assert((single>=array<int,4>{-1,0,0,1}[j]));
    for (const auto &v:rows) {
        for (const auto &p:prices) if (p.t==v.t)
            raw[p.t]=value(p,v,raw[p.t]);
        for (int bit=0;bit<=v.t;++bit) {
            auto q=repair(v,bit);
            for (const auto &p:prices) if (p.t==bit)
                lost[bit]=value(p,q,lost[bit]);
        }
    }
    cout<<"phase "<<j<<" prices "<<prices.size()<<" opening "<<opening[0]<<" "<<opening[1]
        <<" single "<<single<<" raw "<<raw[0]<<" "<<raw[1]<<" repaired "<<lost[0]<<" "<<lost[1]<<endl;
    assert(opening[0]>=-2 && opening[1]>=3);
    for (int a:{0,1}) {
        assert(raw[a]>=-3);
        assert(lost[a]>=-9+(j==3));
    }
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    Family cactus,trees,four;
    ifstream input(string(argv[1])+"/three.rows");
    int rank,w,n,m;
    assert(input>>rank>>w>>n>>m);
    assert(rank==3 && w==W && n==N && m==missing);
    rank_three::read(input,cactus,487);
    rank_three::read(input,trees,222);
    ifstream in(string(argv[1])+"/four.rows");
    rank_three::read(in,four,19916);
    in>>ws;
    assert(in.eof());
    Stems proof(trees);
    for (int j=0;j<4;++j) check(proof,four,j);
}
