// Generate connected graphs by adjoining a nonisolated vertex.
// Merge only after finding an adjacency-preserving bijection.
// Independently enumerate all ordinary jumps from every possible hole.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
constexpr int limit=9;
using Row=std::array<unsigned,limit>;
using Key=std::array<std::uint64_t,limit>;
struct Index {
    std::size_t operator()(const Key &x) const {
        std::size_t h=0;
        for (auto v:x) h=1000003*h+(v^(v>>24));
        return h;
    }
};
unsigned take(unsigned &x) {
    unsigned v=std::countr_zero(x);
    x&=x-1;
    return v;
}

struct Canon {
    Key key{};
    Row rows{};
    Canon(int n,const Row &g) {
        // Sort by the multiset of neighbour degrees (four bits per count).
        // Equality of signatures only selects candidates for the bijection test.
        Row order{};
        for (int i=0;i<n;++i) {
            order[i]=i;
            for (unsigned r=g[i];r;)
                key[i]+=std::uint64_t{1}<<(4*std::popcount(g[take(r)]));
        }
        std::sort(order.begin(),order.begin()+n,[&](int a,int b){return key[a]<key[b];});
        std::sort(key.begin(),key.begin()+n);
        for (int i=0;i<n;++i)
            for (int j=0;j<n;++j)
                if ((g[order[i]]>>order[j])&1) rows[i]|=1u<<j;
    }
    bool same(int n,const Row &g) const {
        Row map{};
        auto extend=[&](auto &&self,int k,unsigned used)->bool {
            if (k==n) return true;
            unsigned below=0;
            for (int j=0;j<k;++j) if ((rows[k]>>j)&1) below|=1u<<map[j];
            for (int i=0;i<n;++i)
                if (key[k]==key[i] && !(used>>i&1) && (g[i]&used)==below) {
                    map[k]=i;
                    if (self(self,k+1,used|(1u<<i))) return true;
                }
            return false;
        };
        return extend(extend,0,0);
    }
};

std::vector<Row> extend_graphs(int n,const std::vector<Row> &parents) {
    std::unordered_map<Key,std::vector<Row>,Index> seen;
    std::vector<Row> result;
    for (const auto &p:parents) for (unsigned r=1;r<(1u<<(n-1));++r) {
        auto g=p;
        g[n-1]=r;
        for (unsigned s=r;s;) g[take(s)]|=1u<<(n-1);
        Canon c(n,g);
        auto &choices=seen[c.key];
        if (std::none_of(choices.begin(),choices.end(),[&](const Row &q){return c.same(n,q);})) {
            choices.push_back(c.rows);
            result.push_back(c.rows);
        }
    }
    return result;
}

struct Test {
    int cuts[2]{},margins[2]{-100,-100},orders[2]{-100,-100};
    int cover=-100,size=-100,third=0,bad=0,free_tight=0;
    int size_tight=0,cover_tight=0,spread=0,extreme=0;
    void play(int n,const Row &g) {
        unsigned full=(1u<<n)-1;
        std::array<int,1<<limit> best{};
        int alpha=0;
        unsigned possible=0;
        // Every nonempty proper occupation is terminal exactly when independent.
        // Process the peg counts in increasing order, so each jump has a known value.
        for (int k=1;k<n;++k) for (unsigned p=1;p<full;++p) {
            if (std::popcount(p)!=k) continue;
            int f=0;
            for (unsigned mid=p;mid;) {
                int b=take(mid);
                unsigned a=g[b]&p,c=g[b]&~p;
                if (!a||!c) continue;
                while (a) {
                    unsigned after=p^(1u<<b)^(1u<<take(a));
                    for (unsigned dest=c;dest;) f=std::max(f,best[after|(1u<<take(dest))]);
                }
            }
            if (!f) {
                f=std::popcount(p);
                if(f>alpha)possible=0;
                if(f>=alpha)possible|=p;
                alpha=std::max(alpha,f);
            }
            best[p]=f;
        }
        int top=0;
        for (int x=0;x<n;++x) {
            int f=best[full^(1u<<x)],d=alpha-f;
            top=std::max(top,f);
            // Classify the nontrivial components after removing the hole.
            unsigned unseen=full^(1u<<x);
            int large=0,small=0;
            while(unseen){
                unsigned seen=1u<<take(unseen),todo=seen;
                while(todo){
                    unsigned add=g[take(todo)]&unseen;
                    seen|=add;todo|=add;unseen^=add;
                }
                if(std::popcount(seen)>1)++large;else ++small;
            }
            if(large>=2){
                bool stronger=large>=3||small||!(possible>>x&1);
                int gap=6*d-4*(n-alpha),order=3*d-n;
                if(gap>(stronger?2:4)||order>(stronger?0:1))
                    throw std::runtime_error("cut vertex");
                ++cuts[stronger];
                margins[stronger]=std::max(margins[stronger],gap);
                orders[stronger]=std::max(orders[stronger],order);
            }
            if (3*f<alpha || 6*d>4*(n-alpha)+6 || 3*d>n+1)
                throw std::runtime_error("fixed hole");
            cover=std::max(cover,6*d-4*(n-alpha));
            size=std::max(size,3*d-n);
            cover_tight+=6*d-4*(n-alpha)==6;
            size_tight+=3*d-n==1;
            third+=3*f==alpha;
            bad+=2*f<alpha;
        }
        for (int x=0;x<n;++x) {
            int delta=top-best[full^(1u<<x)];
            spread=std::max(spread,delta);
            extreme+=delta>=3;
        }
        if (2*top<alpha || 3*(alpha-top)+1>n) throw std::runtime_error("free hole");
        free_tight+=3*(alpha-top)+1==n;
    }
};
}

#ifndef HOLE_GRAPH_LIBRARY
int main() {
    std::vector<Row> graphs(1);
    for (int n=2;n<=limit;++n) {
        graphs=extend_graphs(n,graphs);
        Test t;
        for (auto &g:graphs) t.play(n,g);
        std::cout<<n<<" graphs "<<graphs.size()<<" roots "<<graphs.size()*n
                 <<" max "<<t.cover<<" "<<t.size<<" tight "<<t.cover_tight<<" "<<t.size_tight
                 <<" third "<<t.third<<" below half "<<t.bad
                 <<" free tight "<<t.free_tight<<" spread "<<t.spread<<" large "<<t.extreme;
        for(int i:{0,1}){
            std::cout<<" cut"<<i<<" "<<t.cuts[i];
            if(t.cuts[i])std::cout<<" max "<<t.margins[i]<<" "<<t.orders[i];
        }
        std::cout<<std::endl;
    }
}
#endif
