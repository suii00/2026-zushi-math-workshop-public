// Exterior.md. Verify the fixed point, the five-word bound and the
// contractions against a direct Cartesian product of bridge rules.
#include "../../lean/edge-loss/rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"
#include "../../lean/edge-loss/Rank29Prices.hpp"

namespace {
using namespace rank29;

void direct(const Profile &p,const Price &c,int bit) {
    // Do not factor the maximum through the two special rows.
    Table v,g;
    for (auto &r:v) r.fill(missing);
    for (int i=0;i<S;++i) for (int j=0;j<S;++j) g[i][j]=p.total(i,j);
    for (int n=S;n<N;++n) {
        auto [a,b]=slots[n-S];
        g[a][b]=g[b][a]=max(g[a][b],p.v[n]);
    }
    for (auto [k,r,i]:single_rules) for (auto [l,s,j]:single_rules) {
        if (g[r][s]==missing) continue;
        int z=c.d[k]+c.d[l];
        for (int a:{0,1}) {
            if (k==anchor[a]) z=max(z,c.h[a][l]);
            if (l==anchor[a]) z=max(z,c.h[a][k]);
        }
        v[i][j]=max(v[i][j],z+g[r][s]+10*p.t*bit);
    }
    Wires w;
    auto q=Bridge(p).apply(Source(w,c),bit);
    assert(q.t==bit);
    for (int i=1;i<S;i+=2) for (int j=0;j<S;++j)
        v[i][j]=max(v[i][j],v[i-1][j]);
    for (int j=1;j<S;j+=2) for (int i=0;i<S;++i)
        v[i][j]=max(v[i][j],v[i][j-1]);
    Line d;
    for (int i=0;i<S;++i) {
        d[i]=(v[i][i]+2001)/2-1000;
        assert(q.d[i]==(d[i] < -cap ? missing : min(cap,d[i])));
    }
    for (int a:{0,1}) for (int j=0;j<S;++j) {
        int i=anchor[a];
        int h=max(v[i][j],d[i]+d[j]);
        assert(q.h[a][j]==(h < -2*cap ? missing : min(2*cap,h)));
    }
}

void check(const Rows &outer,const Rows &test) {
    Certificate book(outer);
    book.report();
    int count=0;
    for (int i=0;i<48;++i) {
        auto &p=outer[(137*i)%outer.size()];
        auto &c=book.prices[(241*i)%book.prices.size()];
        for (int t:{0,1}) if (p.t*(1-t)==c.t) {
            direct(p,c,t);
            ++count;
        }
    }
    assert(count>0);
    const array<int,5> words5={index_of("D"),index_of("U"),index_of("DD"),
                               index_of("DU"),index_of("UD")};
    array<int,2> low={999,999};
    for (const auto &p:book.prices) {
        int best=missing;
        for (int i:words5) for (int j:words5) {
            int a=p.total(i,j);
            best=max(best,(a+(a>0))/2);
        }
        low[p.t]=min(low[p.t],best);
    }
    for (const auto &p:test) assert(book.accepts(p));
    assert(low[0]>=-1 && low[1]>=3);
    cout<<"direct "<<count<<" five words "<<low[0]<<" "<<low[1]
        <<" input rows "<<test.size()<<endl;
}
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    Family cactus,trees,small,three,four;
    ifstream input(string(argv[1])+"/three.rows");
    int rank,w,n,m;
    assert(input>>rank>>w>>n>>m);
    assert(rank==3 && w==W && n==N && m==missing);
    rank_three::read(input,cactus,487);
    rank_three::read(input,trees,222);
    rank_three::read(input,small,8969);
    rank_three::read(input,three,11657);
    input>>ws;
    assert(input.eof());
    ifstream in(string(argv[1])+"/four.rows");
    rank_three::read(in,four,19916);
    in>>ws;
    assert(in.eof());
    check(trees,four);
    check(cactus,three);
}
