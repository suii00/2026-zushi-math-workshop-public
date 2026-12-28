// Parallel.md. Move the root to the other side of K(2,k). Arbitrarily
// many intervening tree bridges, in both orders, are included.
#include "../../lean/edge-loss/rank_three_rows.hpp"
#define CHECK_CACTUS_ALL
#include "../../lean/edge-loss/check_cactus_ears.cpp"
#include "../../lean/edge-loss/stem_groups.hpp"
#include "../../lean/edge-loss/root_patch.hpp"
#include "../../lean/edge-loss/Rank29Crown.hpp"

namespace {
using namespace rank29;
struct Crossing {
    int k;
    bool edge;
    RootPatch local;
    vector<pair<int,int>> terms[S];

    static RootPatch make(int k,bool edge) {
        vector<pair<int,int>> edges;
        vector<int> ports;
        for (int i=1;i<=k;++i) {
            edges.emplace_back(0,i);
            ports.push_back(i);
        }
        if (edge) ports.push_back(0);
        RootPatch patch(k+1,0,edges,ports);
        if (k==7) {
            assert(!edge);
            // Require both shores empty, even in the unstarred output.
            for (int i=0;i<S;++i) for (int j=0;j<S;++j)
                patch.tab[i][j]=j%2 ? patch.tab[i|1][j] : missing;
        }
        return patch;
    }

    Crossing(int s,bool e):k(s),edge(e),local(make(k,edge)) {
        for (int i=0;i<S;++i) for (int j=0;j<S;++j)
            if (local.tab[i][j]!=missing)
                terms[j].emplace_back(i,local.tab[i][j]);
    }

    // Use the two-column rule directly. Both input fields of a joint
    // lower bound refer to the same inner graph.
    Price through(const Price &p,int b) const {
        assert(p.t==0);
        Table v;
        auto cell=[&](int i,int j) {
            int best=missing;
            for (auto [a,x]:terms[i]) for (auto [c,y]:terms[j]) {
                int h=p.total(a,c);
                if (h>=-2*cap) best=max(best,h+x+y);
            }
            v[i][j]=v[j][i]=best;
        };
        for (int i=0;i<S;++i) cell(i,i);
        for (int i=1;i<S;i+=2) cell(i-1,i);
        for (int i:{2,4,5}) for (int j=0;j<S;++j) cell(i,j);
        return Price::compress(v,b,-5*(k-b));
    }

    // The extra edge, or at least seven shared neighbours, works
    // also as the only crossing, at all distances.
    bool all_distances() const { return edge || k==7; }
};

struct Proof {
    Rows rows[5];
    vector<Crossing> links;
    const Profile e=leaf();

    explicit Proof(const string &dir) {
        ifstream a(dir+"/three.rows"),b(dir+"/products.rows"),c(dir+"/four.rows");
        int rank,w,n,none;
        assert(a>>rank>>w>>n>>none);
        assert(rank==3 && w==W && n==N && none==missing);
        Rows extra;
        rank_three::read(a,rows[1],487);
        rank_three::read(a,rows[0],222);
        rank_three::read(a,extra,8969);
        rank_three::read(a,rows[3],11657);
        rank_three::read(b,rows[2],4168);
        rank_three::read(c,rows[4],19916);
        a>>ws;
        b>>ws;
        c>>ws;
        assert(a.eof() && b.eof() && c.eof());
        for (int k=2;k<=7;++k) {
            links.emplace_back(k,false);
            if (k<7) links.emplace_back(k,true);
        }
    }

    Prices extend(const Prices &far,const Prices &all) const {
        Wires w[2]={Wires(false),Wires(true)};
        vector<Bridge> maps[2];
        for (int s:{0,1}) for (const auto &p:rows[0]) maps[s].emplace_back(p,s);
        Prices result=far;
        long count=0;
        auto extensions=[&](const Prices &in,Prices &out,bool trees,bool audit) {
            auto put=[&](const Price &p) {
                if (audit) {
                    assert(covers_price(out,p));
                    ++count;
                } else insert_price(out,p);
            };
            for (const auto &c:in) {
                if (!c.t) for (const auto &u:links)
                    for (int t:{0,1}) put(u.through(c,t));
                if (!trees) continue;
                for (int s:{0,1}) {
                    Source src(w[s],c);
                    for (const auto &m:maps[s]) for (int t:{0,1})
                        if (m.output(t)==c.t) put(m.apply(src,t));
                }
            }
        };
        extensions(all,result,false,false);
        Prices added=result;
        int steps=0;
        while (!added.empty()) {
            Prices next=result;
            extensions(added,next,true,false);
            added.clear();
            for (const auto &c:next) if (!covers_price(result,c)) added.push_back(c);
            result.swap(next);
            ++steps;
        }
        for (const auto &p:far) assert(covers_price(result,p));
        extensions(all,result,false,true);
        extensions(result,result,true,true);
        cout<<"extension rounds "<<steps<<" prices "<<result.size()
            <<" transitions "<<count<<endl;
        return result;
    }

    // A failing charge might correspond to an optional root u on
    // the rank-four side. Rebuild at u using its incident edges.
    void recut(const Requirements &req) const {
        long leaves=0,bridges=0,cuts=0;
        assert(req.pass(merge_at_root(e,e)));
        for (const auto &q:rows[4]) if (q.t) {
            assert(req.pass(merge_at_root(e,q)));
            ++leaves;
        }
        for (int i=0;i<=4;++i)
            for (const auto &p:rows[i]) if (large(p))
                for (const auto &q:rows[4-i]) if (!p.t || q.t) {
                    assert(req.pass(merge_at_root(p,q)));
                    ++bridges;
                }
        for (int i=0;i<=3;++i)
            for (const auto &p:rows[i])
                for (const auto &q:rows[3-i]) if (large(q)) {
                    auto z=merge_at_root(p,q);
                    assert(req.pass(lift_B(z,z.t)));
                    ++cuts;
                }
        cout<<"leaves "<<leaves<<" bridges "<<bridges<<" cuts "<<cuts<<endl;
    }

    void simple(const Prices &set,const Crossing &u) const {
        for (const auto &p:rows[4]) {
            auto q=u.local.use(p,u.k-p.t,0);
            for (const auto &c:set) if (!c.pass(q)) {
                auto cost=pull(u.local,u.k-p.t,c,p.t);
                Requirements test{{},{cost}};
                assert(test.pass(p));
            }
        }
        auto q=u.local.use(e,u.k-1,0);
        for (const auto &c:set) assert(c.pass(q));
    }

    void run() const {
        auto far=crown(rows[0]);
        Certificate stem(rows[0]);
        Certificate all(rows[0],true,stem.prices);
        Certificate zero(rows[0],true);
        stem.report();
        all.report();
        zero.report();
        auto expanded=extend(far,all.prices);
        for (const auto &u:links) {
            if (u.all_distances()) simple(all.prices,u);
            else simple(zero.prices,u);
            if (u.edge || u.k!=2) {
                simple(expanded,u);
                continue;
            }
            auto q=u.local.use(e,1,0);
            for (const auto &c:expanded) assert(c.pass(q));
            Requirements req;
            req.reduce(expanded,u.local,rows[4],1,1,0);
            assert(req.inner.empty());
            req.reduce(expanded,u.local,rows[4],0,2,0);
            assert(req.inner.size()==3);
            recut(req);
        }
        cout<<"crossings "<<links.size()<<" verified"<<endl;
    }
};
} // namespace

int main(int argc,char **argv) {
    assert(argc==2);
    build_rules();
    positive_limit=12;
    Proof proof(argv[1]);
    proof.run();
}
