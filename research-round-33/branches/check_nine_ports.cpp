// NinePorts.md. Root-independent first alternative for three terminals.
#include <array>
#include <bit>
#include <cassert>
#include <iostream>

#ifdef NDEBUG
#error "Assertions are required."
#endif

namespace {
using namespace std;
using Mask=unsigned;
constexpr int order=9;
constexpr Mask full=(1u<<order)-1, ports=7;
using Graph=array<Mask,order>;
array<long long,6> count_cases{};

template<class F> void each(Mask s,F f){
    for(;s;s&=s-1) f(s&-s);
}
Mask neighbors(const Graph& g,Mask v){
    assert(has_single_bit(v) && v<=full);
    return g[countr_zero(v)];
}
void add(Graph& g,int i,int j){
    assert(i!=j && 0<=i && i<order && 0<=j && j<order);
    g[i]|=1u<<j;
    g[j]|=1u<<i;
}
bool connected(const Graph& g,Mask sub){
    Mask reached=sub&-sub;
    while(reached!=sub){
        Mask old=reached;
        each(old,[&](Mask v){reached|=neighbors(g,v)&sub;});
        if(old==reached) return false;
    }
    return true;
}
bool perfect(const Graph& g,Mask sub){
    if(!sub) return true;
    Mask a=sub&-sub;
    sub-=a;
    for(Mask t=sub&neighbors(g,a);t;t&=t-1)
        if(perfect(g,sub-(t&-t))) return true;
    return false;
}

// Test for a nine-cycle with the ports equally spaced.  The two neighbors
// of each port may also be joined to one another.
bool exceptional(const Graph& g){
    if(g[0]!=24 || g[1]!=96 || g[2]!=384) return false;
    for(int i=3;i<order;i++){
        Mask group=g[(i-3)/2];
        if(popcount(g[i]&~ports&~group)!=1) return false;
    }
    return true;
}

bool unrestricted(const Graph& g){
    // First consider exactly the occupied set s. For five or more pegs
    // the theorem in ForcedOne excludes a forced single peg.
    array<bool,full+1> bad{};
    for(int h=1;h<=4;h++) for(Mask s=1;s<=full;s++) if(popcount(s)==h){
        bool move=false, all_bad=true;
        each(s,[&](Mask b){
            Mask adj=neighbors(g,b);
            each(adj&s,[&](Mask a){
                each(adj&~s,[&](Mask c){
                    move=true;
                    if(!bad[s-a-b+c]) all_bad=false;
                });
            });
        });
        bad[s]=h==1 || (move && all_bad);
    }
    // Now ask if *some* occupied superset is bad.
    for(Mask v=1;v<=full;v<<=1) for(Mask s=0;s<=full;s++)
        if(!(s&v) && bad[s|v]) bad[s]=true;
    for(Mask u=ports;u<full;u+=8)
        if(!bad[full-u] && connected(g,u)) return true;
    return false;
}

void inspect(const Graph& g){
    count_cases[0]++;
    for(Mask row:g) if(popcount(row)<2) return;
    count_cases[1]++;
    // A connected set of five suffices if the four remaining vertices
    // do not induce two disjoint edges.
    for(Mask v=8;v<=full;v<<=1) for(Mask w=8;w<v;w<<=1){
        Mask u=ports|v|w;
        if(!connected(g,u)) continue;
        bool two_edges=true;
        each(full-u,[&](Mask a){
            if(popcount(neighbors(g,a)&~u)!=1) two_edges=false;
        });
        if(!two_edges) return;
    }
    count_cases[2]++;
    for(Mask b=1;b<=full;b<<=1) if(!perfect(g,full-b)) return;
    count_cases[3]++;
    bool first=unrestricted(g);
    assert(first!=exceptional(g));
    count_cases[first?4:5]++;
}

void extend(const Graph& g,bool edge,int n,Mask lower){
    if(n<order){
        for(Mask a=lower;a<7;a++){
            if(edge && (a&3) && (a&4)) continue;
            auto h=g;
            each(a,[&](Mask b){add(h,n,countr_zero(b));});
            extend(h,edge,n+1,a);
        }
        return;
    }
    for(int i=0;i<3;i++) if(popcount(g[i])<2) return;
    for(Mask m=0;m<(1u<<15);m++){
        auto h=g;
        int t=0;
        for(int i=3;i<order;i++) for(int j=3;j<i;j++)
            if(m&(1u<<t++)) add(h,i,j);
        assert(t==15);
        inspect(h);
    }
}
}

int main(){
    for(bool edge:{false,true}){
        Graph g{};
        if(edge) add(g,0,1);
        count_cases.fill(0);
        extend(g,edge,3,0);
        cout<<edge;
        for(auto v:count_cases) cout<<" "<<v;
        cout<<"\n";
    }
}
