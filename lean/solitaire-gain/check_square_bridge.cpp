// One side of an opposite bridge, with b=0 and y=1. See SquareBridge.md.
#include "cycle_game.hpp"
#define HOLE_GRAPH_LIBRARY
#include "../edge-loss/check_hole_small.cpp"

namespace {
using Cost = unsigned char;
using Count = unsigned long long;
constexpr Cost high = 100;

struct Side {
    const int n;
    const Bits a, x;
    std::vector<Bits> order;
    std::vector<Cost> pre;
    struct Costs {
        Cost open=high, raised=high, closed=high, removed=high, shifted=high;
    };
    std::vector<Costs> d;
    Count graphs=0, direct=0, removed=0, shifted=0;

    explicit Side(int size) : n(size),a(bit(n)),x(bit(n+1)),pre(4*a),d(a) {
        for (int i=n+2;i>=0;--i)
            for (Bits s=4*a-1;s;s--) if (std::popcount(s)==i) order.push_back(s);
    }

    template<typename F> static void each(const Graph &g, Bits s, F visit) {
        for (Bits j=s;j;j&=j-1) {
            Bits m=j&-j, nb=g[std::countr_zero(j)];
            for (Bits r=nb&s;r;r&=r-1)
                for (Bits t=nb&~s;t;t&=t-1)
                    visit(s^m^(r&-r)^(t&-t));
        }
    }

    void inspect(const Graph &g) {
        ++graphs;
        assert((g[0]&2) && (g[1]&1));
        std::fill(pre.begin(),pre.end(),high);
        std::fill(d.begin(),d.end(),Costs{});
        for (Bits s=1;s<a;s++) {
            bool cover=true;
            for (Bits t=(a-1)^s;t;t&=t-1)
                if (g[std::countr_zero(t)]&~s) {cover=false;break;}
            if (!cover) continue;
            Cost k=std::popcount(s);
            pre[s|a|x]=k+1;
            if (s&2) d[s].closed=pre[s|a]=k;
            else {
                d[s].open=k;
                d[s|2].raised=k;
            }
        }
        auto h=g;
        edge(h,n,0); edge(h,n,n+1); edge(h,n+1,1);
        for (Bits s:order) {
            if (pre[s]!=high)
                each(h,s,[&](Bits t){pre[t]=std::min(pre[t],pre[s]);});
            if (s>=a) continue;
            auto &c=d[s];
            if ((s&3)==3) d[s^3].removed=std::min(d[s^3].removed,c.raised);
            // The shift y to b has the same weight but a smaller integer mask.
            if ((s&3)==2) d[s^3].shifted=std::min(d[s^3].shifted,c.closed);
            if (c.open==high && c.raised==high && c.closed==high &&
                c.removed==high && c.shifted==high) continue;
            each(g,s,[&](Bits t){
                auto &v=d[t];
                v.open=std::min(v.open,c.open);
                v.closed=std::min(v.closed,c.closed);
                v.raised=std::min(v.raised,c.raised);
                v.removed=std::min(v.removed,c.removed);
                v.shifted=std::min(v.shifted,c.shifted);
            });
        }
        for (Bits s=1;s<a;s++) {
            int k=d[s].open;
            if (k==high) continue;
            if (pre[a|s]<=k+1) ++direct;
            else if ((s&1) && d[s^1].removed<=k) ++removed;
            else if (!(s&1) && d[s|1].shifted<=k+1) ++shifted;
            else {
                std::cerr << "insufficient n " << n << " endpoint " << s << " start cost " << k;
                for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) if (g[i]&bit(j))
                    std::cerr << " " << i << "-" << j;
                std::cerr << '\n';
                throw std::runtime_error("side test");
            }
        }
    }

    void report(const char *mode) const {
        std::cout << mode << " " << n << " graphs " << graphs << " direct " << direct
                  << " removed " << removed << " shifted " << shifted << std::endl;
    }
};

void all_graphs(int max_size) {
    std::vector<Row> boards(1);
    for (int n=2;n<=max_size;n++) {
        Side test(n);
        boards=extend_graphs(n,boards);
        for (const auto &q:boards) for (int b=0;b<n;b++) for (Bits t=q[b];t;) {
            int y=take(t);
            Row id{}; id[y]=1;
            int next=2;
            for (int i=0;i<n;i++) if (i!=b && i!=y) id[i]=next++;
            Graph g{};
            for (int i=0;i<n;i++) for (int j=i+1;j<n;j++)
                if (q[i]&bit(j)) edge(g,id[i],id[j]);
            test.inspect(g);
        }
        test.report("all");
    }
}

struct CycleSide {
    int n;
    const Forests &f;
    Side test;
    CycleSide(int size,const Forests &trees):n(size),f(trees),test(n){}
    void place(int i,int k,int next,const Graph &old) {
        if (i==k) {
            if (next==n) test.inspect(old);
            return;
        }
        for (int m=0;m<=n-next;m++) for (const auto &w:f[m]) {
            auto g=old;
            int v=next;
            std::vector<int> path{i};
            for (char c:w) {
                if (c=='(') {edge(g,path.back(),v);path.push_back(v++);}
                else path.pop_back();
            }
            assert(v==next+m && path.size()==1);
            place(i+1,k,v,g);
        }
    }
    void run() {
        for (int k=3;k<=n;k++) {
            Graph g{};
            for (int j=0;j<k;j++) edge(g,j,(j+1)%k);
            place(0,k,k,g);
        }
        test.report("cycle");
    }
};
} // namespace

int main(int argc,char **argv) {
    if (argc!=4) return 1;
    int lo=std::atoi(argv[2]),hi=std::atoi(argv[3]);
    std::string mode=argv[1];
    if (mode=="all" && lo==2 && hi>=2 && hi<=limit) all_graphs(hi);
    else if (mode=="cycle" && lo>=3 && hi>=lo && hi+2<=max_n) {
        auto f=forests(hi-3);
        for (int n=lo;n<=hi;n++) CycleSide(n,f).run();
    } else return 1;
}
