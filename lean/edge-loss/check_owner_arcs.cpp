// OwnerArcs.md. Link separate components through pairs.
#define CHECK_RIGID_PORT
#include "check_rigid_port.cpp"
namespace owner_arcs {
using namespace rigid_port;

struct Arcs:Port{
    void augment(){
        set<Kids> visited;
        int opened=0,kept=0;
        for(int n=1;;n++){
            auto old=pool[Y],a=pool[A],b=pool[B],u=pool[lightA],v=pool[lightB],l=pool[entry];
            auto c=reduce(pool[entry]);
            for(auto& t:c.alone)offer(X,B,t);
            // Extra child attached to an owner. At least one
            // component is attached to x itself.
            for(auto& t:c.alone)if(!t.empty())for(int j:pool[X])
                offer(B,B,first(j,t));
            // Attached to an outside vertex. The owner is now a
            // child of x, any further components are optional.
            for(int i:pool[A])for(int j:pool[X])for(auto& t:c.extra){
                auto g=first(i,first(j,t));
                if(!visited.insert(g).second)continue;
                auto z=outside(lift(B,g));
                int s=status(z);
                if(!s)++opened;
                if(s==3){
                    common_target::retain(pool[Y],z);
                    ++kept;
                }
            }
            auto e=reduce(others()),h=reduce(append(pool[A],others()));
            need(B,B,pool[A],h.extra);
            need(lightB,B,pool[lightA],e.extra);
            auto w=reduce(both()),r=reduce(pool[B]);
            for(auto& t:w.alone)offer(lightA,A,t);
            need(lightA,A,{start[2]},w.extra);
            need(A,A,pool[B],w.extra);
            need(A,A,{triangle},w.extra);
            for(auto& t:r.alone)offer(A,A,t);
            auto second=minimal(append(pool[A],pool[lightA]));
            for(int i:pool[A])for(int j:second)offer(entry,B,{i,j});
            cout<<"augment "<<n<<" inbound "<<visited.size()<<" close "<<opened<<" add "<<kept
                <<" sizes "<<pool[X].size()<<" "<<pool[Y].size()<<" "<<pool[A].size()
                <<" "<<pool[B].size()<<" "<<pool[lightA].size()
                <<" "<<pool[lightB].size()<<" "<<pool[entry].size()<<endl;
            if(a==pool[A]&&b==pool[B]&&u==pool[lightA]&&v==pool[lightB]&&old==pool[Y]&&l==pool[entry])break;
        }
        expand();
        alone=reduce(pool[entry]).alone;
    }
    map<Kids,int> root_cache;
    int direct_root(const Kids& g){
        if(!root_cache.count(g))root_cache[g]=go(B,g,Root,true).gain();
        return root_cache.at(g);
    }
    int root(const Kids& g){
        int d=g.size()<=3?direct_root(g):none;
        for(int mask=1;d<0&&mask<(1<<g.size());mask++){
            Kids p,t;
            for(int j=0;j<int(g.size());j++)(mask>>j&1?p:t).push_back(g[j]);
            if(p.size()>3||t.size()>3)continue;
            int w=t.size()>=2?borrow(p):loop(p);
            if(w==none)continue;
            d=max(d,w+direct_root(t));
        }
        return d;
    }
    void openings(){
        pool[X].clear();
        seen[X].clear();
        for(auto& t:alone)offer(X,B,t);
        int n=0,worst=100;
        for(auto& x:alone)if(!x.empty())for(int y:pool[X])for(int i:pool[A]){
            ++n;
            int d=root(first(i,first(y,x)));
            check(d>=0);
            worst=min(worst,d);
        }
        cout<<"receiver lists "<<alone.size()<<" mate "<<pool[X].size()
            <<" openings "<<n<<" min "<<worst<<endl;
    }
    void verify(){
        saturate();
        branches();
        augment();
        openings();
        auto w=reduce(both()),c=reduce(others());
        cycles(w,c);
    }
};
}
#ifndef CHECK_OWNER_ARCS
int main(){
    owner_arcs::Arcs solver;
    solver.verify();
}
#endif
