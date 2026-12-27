// DisjointEdges.md. A fixed perfect matching consists of disjoint
// marked edges and other pairs. Each endpoint of an ordinary pair
// sees both ends of a marked edge.
#define CHECK_PAIRED_ROOTS
#include "check_triangle_cover.cpp"

namespace disjoint_edges {
using namespace triangle_cover;

struct Pairs:Check{
    static constexpr int fixed=A,incoming=B,half=L,rich=V,full_child=X;
    static constexpr int other=Y,either=J;
    int simple;
    map<Kids,int> mates;
    set<pair<Kids,Kids>> done;

    Pairs(){
        auto leaf=save(raw(B,{}));
        simple=save(lift(B,{leaf}));
    }
    // A marked edge with no children, both ends adjacent to the
    // parent. Choose the target after seeing the two occupancies.
    static Table both_ends(){
        Table z(A);
        array<int,D> a;
        a.fill(none);
        for(int i=1;i<W;i++){
            int k=2;
            for(char f:words[i]){
                if(f=='U'&&k==2)k=0;
                else if(f=='D'&&k==1)continue;
                else if(f=='S'&&k>0)--k;
                else if(f=='R'&&k<2)++k;
                else{k=-1;break;}
            }
            if(k<0)continue;
            a[i]=k==1?1:k==2?-3:-1;
            if(k<2)a[i+W]=k==0?-1:-5;
        }
        for(int i=0;i<D;i++)if(a[i]!=none)
            for(int j=0;j<D;j++)if(a[j]!=none)z.cells[i*D+j]=a[i]+a[j];
        return z;
    }
    int mate(const Kids& g){
        if(!mates.count(g)){
            auto v=g.empty()?raw(B,g):lift(B,g);
            exchange(v);
            mates[g]=save(v);
        }
        return mates.at(g);
    }
    void put(int k,int q,const Kids& ids,const Lists& extra){
        for(int i:ids)for(auto& t:extra)offer(k,q,first(i,t));
    }
    void verify(){
        for(int round=1;;round++){
            auto old=T.size();
            // Through an edge joining distinct components.
            auto e=reduce(append(pool[fixed],pool[incoming]));
            for(auto& t:e.alone)offer(half,B,t);
            put(full_child,B,pool[either],e.extra);
            for(int i:pool[either])for(int j:pool[half])for(auto& t:e.extra)
                offer(incoming,B,first(i,first(j,t)));

            // A pair attached to a marked edge and leading further.
            for(int j:pool[half])for(auto& t:e.alone)if(!t.empty())
                offer(rich,B,first(j,t));
            for(int j:pool[full_child])offer(rich,B,{j});

            auto b=reduce(pool[incoming]);
            auto active=append(pool[incoming],pool[rich]);
            auto m=reduce(minimal(first(simple,active)));
            for(auto& t:b.alone)offer(other,B,t,true);
            put(fixed,A,pool[other],m.extra);
            for(auto& x:m.alone)for(auto& y:b.alone)
                if(done.emplace(x,y).second){
                    auto z=lift(A,first(mate(y),x));
                    plus_table(z,lift(A,first(mate(x),y)),0);
                    if(x.empty()&&y.empty())plus_table(z,both_ends(),0);
                    common_target::retain(pool[either],z);
                }
            if(T.size()!=old)continue;
            cout<<"rounds "<<round<<" sizes";
            for(int i:{fixed,either,incoming,half,rich,full_child,other})
                cout<<" "<<pool[i].size();
            cout<<" combinations "<<done.size()<<endl;
            int n=0,worst=100;
            for(int j:active)for(auto& t:m.extra)for(int i:pool[other]){
                int d=root_value(first(i,first(j,t)));
                check(d>=0);
                ++n;
                worst=min(worst,d);
            }
            cout<<"extras "<<e.extra.size()<<" "<<b.extra.size()
                <<" "<<m.extra.size()<<" openings "<<n<<" min "<<worst<<endl;
            // No compulsory child on the side containing the hole.
            n=0;
            worst=100;
            for(auto& x:m.alone)for(auto& y:b.alone)if(!y.empty()){
                int d=root_value(first(mate(y),x));
                check(d>=0);
                ++n;
                worst=min(worst,d);
            }
            cout<<"opposite side "<<n<<" min "<<worst<<endl;
            n=0;
            worst=100;
            for(int j:pool[either])for(int i:pool[half])for(auto& t:e.extra){
                auto g=first(j,first(i,t));
                check(g.size()<=3);
                int d=go(B,g,Root,true).gain();
                for(int mask=1;d<0&&mask<(1<<g.size());mask++){
                    Kids p,r;
                    for(int k=0;k<int(g.size());k++)(mask>>k&1?p:r).push_back(g[k]);
                    int w=r.empty()?loop(p):borrow(p);
                    if(w!=none)d=max(d,w+go(B,r,Root,true).gain());
                }
                check(d>=0);
                ++n;
                worst=min(worst,d);
            }
            cout<<"ordinary pair "<<n<<" min "<<worst<<endl;
            return;
        }
    }
};
}

#ifndef CHECK_DISJOINT_EDGES
int main(int argc,char** argv){
    if(argc==2&&string(argv[1])=="--table"){
        auto t=disjoint_edges::Pairs::both_ends();
        for(int v:t.cells)cout<<v<<"\n";
        return 0;
    }
    check(argc==1);
    disjoint_edges::Pairs solver;
    solver.verify();
}
#endif
