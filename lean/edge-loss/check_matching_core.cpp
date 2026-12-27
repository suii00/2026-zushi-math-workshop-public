// MatchingCore.md. A marking of the matching edges and singletons
// can be chosen separately from the tree of links between them.
#define CHECK_DISJOINT_EDGES
#include "check_disjoint_edges.cpp"

namespace matching_core {
using namespace disjoint_edges;
struct Sparse:Pairs{
    static constexpr int single=C0,special_child=W0,hard=B0,exceptional=E;
    static constexpr int safe=K,at_single=Q;

    int start_outside(const Kids& g){
        int d=g.size()<=3?go(B,g,Root,true).gain():none;
        for(int mask=1;d<0&&mask<(1<<g.size());mask++){
            Kids p,t;
            for(int j=0;j<int(g.size());j++)(mask>>j&1?p:t).push_back(g[j]);
            if(p.size()>3||t.size()>3)continue;
            int w=t.empty()?loop(p):borrow(p);
            if(w!=none)d=max(d,w+go(B,t,Root,true).gain());
        }
        return d;
    }

    void openings(const Sets& a,const Sets& r,const Sets& e){
        int n=0,worst=100,retry=0;
        // Keep one active pair. If it stands alone use its actual
        // children, before comparing the pair to its representative.
        for(int j:pool[at_single])for(auto& t:a.extra)for(int f:{0,1}){
            if(!f&&t.empty())continue;
            auto g=first(j,t);
            if(f)g=first(triangle,g);
            int d=root_value(g);
            if(d<0&&f&&g.size()<=3){
                ++retry;
                d=triangle_cover::special(g);
            }
            check(d>=0);
            worst=min(worst,d);
            ++n;
        }
        cout<<"first "<<n<<" special "<<retry<<" min "<<worst<<endl;
        Kids weak;
        Lists inputs;
        auto test=[&](const Kids& g){
            int i=save(lift(B,g));
            int d=root_value({i});
            if(d<0){
                weak.push_back(i);
                inputs.push_back(g);
            }
        };
        int full=0,loose=0;
        for(int j:pool[full_child])for(auto& t:e.extra){
            test(first(j,t));
            ++full;
        }
        for(int j:pool[safe])for(auto& t:r.alone)if(!t.empty()){
            test(first(j,t));
            ++loose;
        }
        cout<<"restored "<<full<<" "<<loose<<" weak "<<weak.size()<<endl;

        // Every original active pair has a restored weak entry.
        // Reroot at x and do fresh reductions at the singleton.
        auto w=reduce(weak);
        worst=100;
        n=0;
        for(auto& g:inputs)for(auto& t:w.alone){
            int i=save(t.empty()?raw(A,t):lift(A,t));
            int d=start_outside(first(i,g));
            check(d>=0);
            worst=min(worst,d);
            ++n;
        }
        cout<<"reroot "<<n<<" min "<<worst<<endl;
    }
    void verify(){
        for(int round=1;;round++){
            auto old=T.size();
            // Through an edge joining distinct components.
            auto all=append(pool[fixed],pool[exceptional]);
            auto r=reduce(append(minimal(all),pool[incoming]));
            auto e=reduce(append(minimal(append(all,pool[single])),pool[incoming]));
            auto plus=minimal(append(pool[exceptional],pool[single]));
            auto own=minimal(append(pool[either],plus));
            for(auto& t:e.alone)offer(half,B,t);
            for(auto& t:r.alone)offer(safe,B,t);
            put(full_child,B,pool[either],e.extra);
            put(special_child,B,plus,e.extra);
            for(int i:own)for(int j:pool[half])for(auto& t:e.extra)
                offer(incoming,B,first(i,first(j,t)));

            // A pair attached to a marked edge and leading further.
            for(int j:pool[half])for(auto& t:e.alone)if(!t.empty())
                offer(rich,B,first(j,t));
            for(int j:pool[full_child])offer(rich,B,{j});
            for(int j:pool[special_child])offer(hard,B,{j});

            // Adjacent to a singleton. Either both ends lead away
            // from all other singletons or y has a full marked edge.
            for(int j:pool[safe])for(auto& t:r.alone)if(!t.empty())
                offer(at_single,B,first(j,t));
            for(int j:pool[full_child])for(auto& t:e.extra)
                offer(at_single,B,first(j,t));
            auto b=reduce(pool[incoming]);
            auto active=append(pool[incoming],pool[rich]);
            auto m=reduce(minimal(first(simple,active)));
            auto a=reduce(pool[at_single]);
            for(auto& t:a.alone)offer(single,A,t);
            for(auto& t:a.extra)offer(single,A,first(triangle,t));
            for(auto& t:b.alone)offer(other,B,t,true);
            put(fixed,A,pool[other],m.extra);
            // At most one child of a marked edge can lead toward
            // the singleton of its own component of the forest.
            for(int h:pool[hard])for(auto& x:m.extra)for(auto& y:b.alone){
                auto g=first(h,first(mate(y),x));
                if(!seen[exceptional].insert(g).second)continue;
                auto v=lift(A,g);
                plus_table(v,lift(A,first(mate(first(h,y)),x)),0);
                if(!any_of(pool[either].begin(),pool[either].end(),[&](int i){return v.above(T[i]);})||
                   !any_of(pool[fixed].begin(),pool[fixed].end(),[&](int i){return v.above(T[i]);}))
                    common_target::retain(pool[exceptional],v);
            }
            for(auto& x:m.alone)for(auto& y:b.alone)
                if(done.emplace(x,y).second){
                    auto z=lift(A,first(mate(y),x));
                    plus_table(z,lift(A,first(mate(x),y)),0);
                    if(x.empty()&&y.empty())plus_table(z,both_ends(),0);
                    common_target::retain(pool[either],z);
                }
            if(T.size()!=old)continue;
            cout<<"rounds "<<round<<" sizes";
            for(int i:{fixed,either,incoming,half,rich,full_child,other,
                       single,special_child,hard,exceptional,safe,at_single})
                cout<<" "<<pool[i].size();
            cout<<" extras "<<a.extra.size()<<" "<<e.extra.size()<<endl;
            openings(a,r,e);
            return;
        }
    }
};
}

#ifndef CHECK_MATCHING_CORE
int main(){
    matching_core::Sparse solver;
    solver.verify();
}
#endif
