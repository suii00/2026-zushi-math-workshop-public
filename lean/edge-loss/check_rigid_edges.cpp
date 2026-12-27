// RigidEdges.md. A perfect matching outside the exposed vertices
// and their neighbours, with no other edges there.
#define CHECK_CONNECTED_STRICT
#include "check_connected_strict.cpp"

namespace rigid_edges {
using namespace connected_strict;
struct Edges:Connected{
    map<Kids,int> reserved;
    int mate(const Kids& g){
        if(!reserved.count(g)){
            auto z=g.empty()?raw(B,g):lift(B,g);
            exchange(z);
            reserved[g]=save(z);
        }
        return reserved.at(g);
    }
    void attach(){
        // At the matched edge pq, p is the target. The leafward q
        // can exchange with p if it reserves the edge to p.
        auto c=reduce(pool[entry]);
        for(auto& t:c.alone)offer(X,B,t,true);
        need(Y,A,pool[X],c.extra);
        int n=0,loops=0,minloop=100,roots=0,worst=100;
        for(auto& p:c.extra)for(auto& q:c.alone){
            // If xy is assigned to pq, attach x to p or to q.
            auto left=first(mate(q),first(start[2],p));
            auto right=first(mate(first(start[2],q)),p);
            Table z(A);
            plus_table(z,lift(A,left),0);
            plus_table(z,lift(A,right),0);
            ++n;
            if(!any_of(pool[Y].begin(),pool[Y].end(),
                       [&](int j){return z.above(T[j]);})){
                int d=loop({save(z)});
                check(d>=0);
                minloop=min(minloop,d);
                ++loops;
            }

            // For a root edge keep at least one component at q.
            if(q.empty())continue;
            int d=max(root_value(left),root_value(right));
            check(d>=0);
            worst=min(worst,d);
            ++roots;
        }
        cout<<"matched edges "<<pool[X].size()<<" "<<pool[Y].size()
            <<" assigned "<<n<<" loops "<<loops<<" min "<<minloop
            <<" roots "<<roots<<" min "<<worst<<endl;
    }

    Kids others(){
        return append(pool[entry],pool[Y]);
    }
    void expand(){
        auto oldC=pool[entry],oldA=pool[A],oldU=pool[lightA];
        auto c=reduce(others()),v=reduce(append(pool[A],others()));
        auto second=minimal(append(pool[A],pool[lightA]));
        for(int i:pool[A])for(int j:second)for(auto& t:v.extra)
            offer(entry,B,first(i,first(j,t)));
        check(oldC==pool[entry]);
        need(B,B,pool[A],v.extra);
        need(lightB,B,pool[lightA],c.extra);
        auto w=reduce(both()),s=reduce(pool[B]);
        for(auto& t:w.alone)offer(lightA,A,t);
        need(lightA,A,{start[2]},w.extra);
        need(A,A,pool[B],w.extra);
        need(A,A,{triangle},w.extra);
        for(auto& t:s.alone)offer(A,A,t);
        check(oldA==pool[A]&&oldU==pool[lightA]);
        cout<<"B sizes "<<pool[B].size()<<" "<<pool[lightB].size()
            <<" entry cases "<<seen[entry].size()<<" extras "
            <<v.extra.size()<<" "<<c.extra.size()<<" "<<w.extra.size()<<endl;
    }
    void prove(){
        saturate();
        branches();
        attach();
        expand();
        auto w=reduce(both()),c=reduce(others());
        cycles(w,c);
        starts(w,c);
    }
};
}

#ifndef CHECK_RIGID_EDGES
int main(){
    rigid_edges::Edges e;
    e.prove();
}
#endif
