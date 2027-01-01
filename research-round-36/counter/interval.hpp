#pragma once
#include "words.hpp"

// All completions of a colored spanning subgraph.
// 'w' is white, 'b' ordinary black, 'x' exchangeable black.
// 'Q' is an alternating four-cycle rooted at a white vertex.
namespace {
namespace interval {
#ifdef TRIMMED
#ifndef REMATCH
#error "TRIMMED needs the S,T labels retained by REMATCH."
#endif
constexpr int n=TRIMMED;
static_assert(23<=n && n<=29);
#elif defined(BOARD_29)
constexpr int n=29;
#else
constexpr int n=28;
#endif
using Mask=uint32_t;
static_assert(n<numeric_limits<Mask>::digits);
constexpr Mask bit(int i) { return Mask(1)<<i; }
constexpr Mask full=bit(n)-1;
int at(Mask p) { assert(p); return countr_zero(p); }
Mask low(Mask p) { return p&-p; }
Mask next_split(Mask p) {
#ifdef REVERSE_INTERVALS
    return bit_floor(p);
#else
    return low(p);
#endif
}
using Adj=array<Mask,n>;
struct Table {
    Mask a[(n+5)/6][64]={};
    void init(const Adj &e) {
        for(int i=0;i<n;i++) {
            auto &b=a[i/6];
            int stop=1<<(i%6);
            for(int j=0;j<stop;j++) b[j+stop]=b[j]|e[i];
        }
    }
    Mask near(Mask p) const {
        Mask result=0;
        for(int j=0;j<n;j+=6) result|=a[j/6][(p>>j)&63];
        return result;
    }
};
void edge(Adj &g,int i,int j) {
    assert(0<=i && i<n && 0<=j && j<n && i!=j);
    g[i]|=bit(j);
    g[j]|=bit(i);
}
struct Stats {
    Count calls=0, states=0, protected_splits=0, endpoint_splits=0;
    int maxdepth=0;
};
// Direct-mapped cache. A collision can only force another visit: both
// the complete mask and search ID are checked before omitting a state.
constexpr unsigned width=22;
array<uint64_t,bit(width)> seen{};
uint32_t stamp=0;
void fresh() {
    if(stamp==numeric_limits<uint32_t>::max()) {
        fill(seen.begin(),seen.end(),0);
        stamp=0;
    }
    ++stamp;
}

struct Graph {
    Adj initial{}, pairs{}, g{}, extra{};
    Table moves, mate;
    Mask white=0, flex=0, ordinary=0, exposed=0;
    int goal;
    Count start=0;
    Count limit=0;
    int orientation=0;
    Stats& stats;
#ifdef NO_BOUND
    static constexpr bool use_bound=false;
#else
    static constexpr bool use_bound=true;
#endif

    Graph(const Adj &base,const Adj &matching,Mask targets,Mask exchangeable,Stats &s):
          initial(base),pairs(matching),white(targets),flex(exchangeable),stats(s) {
        init();
    }
    void init() {
        assert(!((white|flex)&~full) && !(white&flex));
        ordinary=full&~(white|flex);
        goal=popcount(white)-5;
        mate.init(pairs);
        for(int i=0;i<n;i++) {
            assert(!(initial[i]&(bit(i)|~full)));
            for(Mask v=initial[i];v;v-=low(v)) assert(initial[at(v)]&bit(i));
            assert(popcount(pairs[i])<=1 && !(pairs[i]&~initial[i]));
            if(pairs[i]) assert(pairs[at(pairs[i])]==bit(i));
            if(white&bit(i)) assert(!(initial[i]&white));
            else if(!pairs[i]) { assert(ordinary&bit(i)); exposed|=bit(i); }
            else assert(pairs[i]&white);
            if(flex&bit(i)) assert((initial[i]&(white|flex))==pairs[i]);
            // The only possible additional edges touch ordinary black.
            extra[i]=full&~(initial[i]|bit(i));
            if(!(ordinary&bit(i))) extra[i]&=ordinary;
        }
    }

#ifdef REMATCH
    Mask outside=0, insideWhite=0, insideBlack=0;
    void restrictEdges(Mask S,Mask T) {
        assert(!(S&~ordinary) && !(T&~white));
        outside=S;
        insideWhite=white&~T;
        insideBlack=full&~(S|white);
        assert(popcount(insideBlack)==popcount(insideWhite)+popcount(exposed));
        for(Mask v=T;v;v-=low(v)) {
            assert(!(initial[at(v)]&~S));
            extra[at(v)]&=S;
        }
        for(Mask v=full&~S;v;v-=low(v)) extra[at(v)]&=~T;
    }
    bool augment(int i,Mask p,Mask &unseen,Adj &owner) const {
        Mask allowed=g[i]&((bit(i)&p)?~p:full);
        while(Mask options=allowed&unseen) {
            int j=at(options);
            unseen^=bit(j);
            if(!owner[j] || augment(at(owner[j]),p,unseen,owner)) {
                owner[j]=bit(i);
                return true;
            }
        }
        return false;
    }
    // Try a different matching of the current mandatory edges. First
    // cover S, then all white vertices of H. Charge an uncovered black
    // peg 1, or 2 if hit had already counted it as exchangeable.
    bool rematch(Mask p,int need,int hit) const {
        Adj owner{};
        for(Mask v=outside;v;v-=low(v)) {
            Mask possible=white&~insideWhite;
            if(!augment(at(v),p,possible,owner)) return false;
        }
        int covered=0;
        for(Mask group:{p&flex,p&insideBlack&~flex,insideBlack&~p}) {
            for(Mask v=group;v;v-=low(v)) {
                Mask possible=insideWhite;
                if(augment(at(v),p,possible,owner)) ++covered;
                else if(low(v)&p) {
                    hit-=1+bool(low(v)&flex);
                    if(hit<need) return false;
                }
            }
        }
        if(covered!=popcount(insideWhite)) return false;
        // Verify the actual assignment independently of the order in
        // which the augmenting paths were found.
        Mask used=0;
        for(Mask w=white;w;w-=low(w)) {
            Mask b=owner[at(w)];
            assert(!(low(w)&insideWhite) || b);
            if(!b) continue;
            assert(has_single_bit(b) && !(used&b) && (g[at(w)]&b));
            assert((low(w)&insideWhite)?(b&insideBlack):(b&outside));
            assert(!(p&b) || !(p&low(w)));
            used|=b;
        }
        assert(!(outside&~used));
        assert(popcount(p&white)+popcount(p&used&flex)-popcount(p&insideBlack&~used)==hit);
        return true;
    }
#endif
    // If the prefix gives only a conditional certificate, either store
    // one protected black peg with its threats, or a whole endpoint.
    static constexpr int none=n*n;
    int fewest=none, chosen=-1;
    Mask avoid=0, endpoint=0;
    bool eligible(Mask p,int need,int hit) {
#ifdef TRIMMED
        // Restored white leaves have neighbours only among the S vertices.
        const Mask ignore=outside;
#else
        constexpr Mask ignore=0;
#endif
        if(!(moves.near(p)&p) && popcount(p&~ignore)>=need) {
            int count=0;
            for(Mask u=p&ordinary;u;u-=low(u)) count+=popcount(extra[at(u)]&p);
            if(!count) return true;
            if(count<fewest) { endpoint=p; fewest=count; chosen=-1; avoid=0; }
        }
        // The matching-based repairs never land on an exposed black vertex.
        if(hit+1<need) return false;
        if((p&exposed) || (p&mate.near(p))) {
#ifdef REMATCH
            if(limit && hit>=need && rematch(p,need,hit)) return true;
#endif
            return false;
        }
        if(hit>=need) return true;
        Mask black=p&ordinary;
        if(moves.near(black)&black) return true;
        Mask targets=(p&~ordinary)|mate.near(black);
        for(Mask b=black&~ignore;b;b-=low(b)) {
            int i=at(b);
            Mask concern=targets&~pairs[i];
            if(g[i]&concern) continue;
            Mask m=extra[i]&concern;
            if(!m) return true;
            if(popcount(m)<fewest) {
                fewest=popcount(m); chosen=i; avoid=m; endpoint=0;
            }
        }
        return false;
    }
    bool walk(Mask p,int need,int left) {
        assert(!(p&~full) && stamp && left>=0 && int(popcount(p))==need+left);
        if(limit && stats.states-start>=limit) return false;
        auto &slot=seen[(p*UINT32_C(2654435761))>>(32-width)];
        uint64_t key=(uint64_t(stamp)<<32)|p;
        if(slot==key) return false;
        slot=key;
        add_count(stats.states);
        int hit=popcount(p&~ordinary);
        if(eligible(p,need,hit)) return true;
        if(!left || (use_bound && hit+left+1<need && fewest<none)) return false;
        Mask mids=moves.near(p)&p&moves.near(full^p);
        for(int k=0;k<2;k++) {
            Mask c=mids&(k?~ordinary:ordinary);
            while(c) {
                Mask v=(k^orientation)?bit_floor(c):low(c);
                c^=v;
                Mask a=g[at(v)];
                auto first=[&](Mask m) { return orientation?bit_floor(m):low(m); };
                for(Mask h=a&~p;h;h-=first(h))
                    for(Mask s=a&p;s;s-=first(s))
                        if(walk(p^v^first(h)^first(s),need,left-1)) return true;
            }
        }
        return false;
    }
    bool search(int depth) {
        moves.init(g);
        fewest=none; chosen=-1; avoid=endpoint=0;
        int budget=n-goal-1;
        if(use_bound) for(Count cap:{128,2048}) {
            limit=cap;
            for(int direction:{0,1}) {
                orientation=direction;
                auto try_one=[&](Mask p,int target) {
                    start=stats.states;
                    fresh();
                    return walk(p,target,budget);
                };
                for(Mask y=g[0];y;y-=low(y))
                    if(try_one(full^1^low(y),goal-1)) return true;
                if(try_one(full^1,goal)) return true;
                for(Mask y=g[0];y;y-=low(y))
                    if(try_one(full^low(y),goal)) return true;
            }
            if(depth==0 && fewest<=n/2) return false;
        }
        limit=0;
        orientation=0;
        fresh();
        for(Mask y=g[0];y;y-=low(y)) if(walk(full^1^low(y),goal-1,budget)) return true;
        fresh();
        if(walk(full^1,goal,budget)) return true;
        for(Mask y=g[0];y;y-=low(y)) if(walk(full^low(y),goal,budget)) return true;
        return false;
    }
    void branch(Adj base,Adj options,int depth) {
        assert(depth<=n*(n-1)/2-(n-1));
        stats.maxdepth=max(stats.maxdepth,depth);
        add_count(stats.calls);
        g=base;
        extra=options;
        if(search(depth)) return;
        // All data used after the first child returns are local copies.
        int a=chosen;
        Mask must=avoid, p=endpoint;
        assert((a>=0 && must) || p);
        auto split=[&](int i,int j) {
            assert((options[i]&bit(j)) && !(base[i]&bit(j)));
            options[i]^=bit(j);
            options[j]^=bit(i);
            Adj next=base;
            edge(next,i,j);
            branch(next,options,depth+1);
        };
        if(p) {
            add_count(stats.endpoint_splits);
            for(Mask u=p&ordinary;u;u-=next_split(u)) {
                int i=at(next_split(u));
                for(Mask t=options[i]&p;t;t-=next_split(t)) split(i,at(next_split(t)));
            }
        } else {
            add_count(stats.protected_splits);
            for(;must;must-=next_split(must)) split(a,at(next_split(must)));
        }
    }
    void verify() {
        branch(initial,extra,0);
    }
};
} // interval
} // namespace
