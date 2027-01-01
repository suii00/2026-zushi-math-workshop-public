#pragma once
#include "words.hpp"

// All completions of a colored spanning subgraph.
// 'w' is white, 'b' ordinary black, 'x' exchangeable black.
// 'Q' is an alternating four-cycle rooted at a white vertex.
namespace {
namespace interval {
#ifdef BOARD_27
constexpr int n=27;
#elif defined(SURPLUS_26)
constexpr int n=26;
#else
constexpr int n=24;
#endif
using Mask=uint32_t;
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
vector<uint16_t> seen(bit(n));
uint16_t stamp=0;
void fresh() {
    if(stamp==numeric_limits<uint16_t>::max()) {
        fill(seen.begin(),seen.end(),0);
        stamp=0;
    }
    ++stamp;
}

struct Graph {
    Adj initial{}, pairs{}, g{}, extra{};
    Table moves, mate;
    Mask white=0, flex=0, ordinary=0, exposed=0;
    int pos=0, goal;
    size_t idx=0;
    Stats& stats;
#ifdef INTERVAL_AUDIT
    bool use_bound=true;
#else
    static constexpr bool use_bound=true;
#endif

    int parse(const string &s) {
        assert(idx<s.size() && pos<n);
        int i=pos++;
        char c=s[idx++];
        if(c=='Q') {
            assert(pos+3<=n);
            pos+=3;
            white|=bit(i)|bit(i+2);
            for(int k=0;k<4;k++) edge(initial,i+k,i+(k+1)%4);
            edge(pairs,i,i+1);
            edge(pairs,i+2,i+3);
        } else if(c=='w') white|=bit(i);
        else if(c=='x') flex|=bit(i);
        else assert(c=='b');
        while(idx<s.size() && (s[idx]=='(' || s[idx]=='[')) {
            bool pair=s[idx++]=='[';
            int j=parse(s);
            assert(idx<s.size() && s[idx]==(pair?']':')'));
            ++idx;
            edge(initial,i,j);
            if(pair) edge(pairs,i,j);
        }
        return i;
    }
    Graph(const string &e,int alpha,Stats &s):stats(s) {
        parse(e);
        assert(idx==e.size() && pos==n && popcount(white)==alpha);
        init();
        assert(!exposed);
    }
    Graph(const Adj &base,const Adj &matching,Mask targets,Mask exchangeable,Stats &s):
          initial(base),pairs(matching),white(targets),flex(exchangeable),stats(s) {
        init();
    }
    void init() {
        assert(!((white|flex)&~full) && !(white&flex));
        ordinary=full&~(white|flex);
        goal=popcount(white)-n/5;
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

    // If the prefix gives only a conditional certificate, either store
    // one protected black peg with its threats, or a whole endpoint.
    static constexpr int none=n*n;
    int fewest=none, chosen=-1;
    Mask avoid=0, endpoint=0;
    bool eligible(Mask p,int need,int hit) {
        if(!(moves.near(p)&p)) {
            int count=0;
            for(Mask u=p&ordinary;u;u-=low(u)) count+=popcount(extra[at(u)]&p);
            if(!count) return true;
            if(count<fewest) { endpoint=p; fewest=count; chosen=-1; avoid=0; }
        }
        // The matching-based repairs never land on an exposed black vertex.
        if(hit+1<need || (p&exposed) || (p&mate.near(p))) return false;
        if(hit>=need) return true;
        Mask black=p&ordinary;
        if(moves.near(black)&black) return true;
        Mask targets=(p&~ordinary)|mate.near(black);
        for(Mask b=black;b;b-=low(b)) {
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
        if(seen[p]==stamp) return false;
        seen[p]=stamp;
        add_count(stats.states);
        int hit=popcount(p&~ordinary);
        if(eligible(p,need,hit)) return true;
        if(!left || (use_bound && hit+left+1<need && fewest<none)) return false;
        Mask mids=moves.near(p)&p&moves.near(full^p);
        for(int k=0;k<2;k++) {
            Mask c=mids&(k?~ordinary:ordinary);
            while(c) {
                Mask v=k?bit_floor(c):low(c);
                c^=v;
                Mask a=g[at(v)];
                for(Mask h=a&~p;h;h-=low(h))
                    for(Mask s=a&p;s;s-=low(s))
                        if(walk(p^v^low(h)^low(s),need,left-1)) return true;
            }
        }
        return false;
    }
    bool search() {
        moves.init(g);
        fewest=none; chosen=-1; avoid=endpoint=0;
        fresh();
        int budget=n-goal-1;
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
        if(search()) return;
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
#ifdef REVERSE_INTERVALS
        static Count serial=0;
        add_count(serial);
        if((serial-1)%1024==0) {
            cerr<<serial<<' '<<popcount(white)<<' '<<white<<' '<<flex;
            for(auto v:initial) cerr<<' '<<v;
            for(auto v:pairs) cerr<<' '<<v;
            cerr<<'\n';
        }
#endif
        branch(initial,extra,0);
    }
};
} // interval
} // namespace
