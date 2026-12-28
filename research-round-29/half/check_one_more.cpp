// OneMore.md. Two extra exposed vertices and arbitrary balanced components.
#define CHECK_BALANCED_OWNER
#include "check_balanced_owner.cpp"
#define CHECK_TWO_TREES
#include "check_two_trees.cpp"

namespace one_more {
using namespace balanced_owner;

struct Hub:two_trees::Join<Reader>{
    Kids pendants,arrivals,nonclosing,other_side;
    // The balanced components used as leaves have no incoming branches.
    // They already belong to the language verified by Reader.
    void leaves(){
        int l=make(A,{}),z=make(B,{});
        auto two=lift(A,{mate({})});
        plus_table(two,outside(lift(B,{l})),0);
        common_target::retain(pendants,two);
        auto four=lift(A,{mate({}),triangle});
        plus_table(four,lift(A,{mate({triangle})}),0);
        common_target::retain(pendants,four);
        auto h=reduce(pool[subdivision]);
        for(int i:pool[subdivision])for(auto& t:h.extra)
            common_target::retain(pendants,lift(A,first(z,first(i,t))));
        for(int i:pendants)
            check(any_of(special.begin(),special.end(),[&](int j){
                return T[i].above(T[j]);
            }));
    }
    // x-y joins the two trees. x has a nonempty list of balanced
    // children and y may have any number. Each has its own target.
    void occupied_bridge(const Sets& c){
        auto list=minimal(append(pool[A],pool[lightA]));
        Kids rear;
        for(int i:list)for(auto& t:c.extra)
            common_target::retain(rear,lift(B,first(i,t)));
        int n=0,low=100;
        for(int i:list)for(int j:rear)for(auto& t:c.alone)if(!t.empty()){
            int d=root(first(i,first(j,t)));
            check(d>=0);
            ++n;
            low=min(low,d);
        }
        check(n>0);
        cout<<"occupied bridge "<<rear.size()<<" cases "<<n<<" min "<<low<<endl;
    }
    // One incoming pair with its ordinary side and all extra leaves.
    // A parent outside the target does not need any reservation.
    void incoming(const Sets& c){
        for(int i:pool[A])for(int j:pool[X])for(auto& t:c.extra){
            auto z=outside(lift(B,first(i,first(j,t))));
            common_target::retain(arrivals,z);
            if(z.cells[code("UD")*D+code("UD")]<0)
                common_target::retain(nonclosing,z);
        }
        // Attach to the other vertex of a 2- or 4-clique. The clique
        // endpoint is allowed to exchange with the selected target.
        for(int j:arrivals){
            common_target::retain(other_side,lift(A,{mate({j})}));
            auto four=lift(A,{mate({j}),triangle});
            plus_table(four,lift(A,{mate({triangle,j})}),0);
            common_target::retain(other_side,four);
        }
        cout<<"arrivals "<<arrivals.size()<<" after UD "<<nonclosing.size()
            <<" opposite clique "<<other_side.size()<<endl;
    }
    // The second endpoint is on the subdivision side. It always has
    // another child, so UD can close the incoming pair at its first hole.
    void opposite(){
        Kids sv,su;
        for(int i:pool[target])for(int j:nonclosing)
            common_target::retain(sv,lift(B,{i,j}));
        int n=0;
        auto h=reduce(pool[subdivision]);
        for(;;){
            ++n;
            auto a=sv,b=su;
            for(int i:sv)for(auto& t:h.extra)
                common_target::retain(su,lift(A,first(i,t)));
            for(int i:su)common_target::retain(sv,lift(B,{i}));
            if(a==sv&&b==su)break;
        }
        int z=make(B,{});
        for(int i:sv)for(auto& t:h.extra)
            common_target::retain(other_side,lift(A,first(z,first(i,t))));
        cout<<"other side "<<n<<" rounds "<<sv.size()<<" "<<su.size()
            <<" with cliques "<<other_side.size()<<endl;
    }
    // The root pair sees one ordinary side, its mate, the connection
    // to the other component and arbitrarily many pendant components.
    void central_root(const Sets& c){
        auto paths=minimal(append(arrivals,other_side));
        int n=0,low=100;
        for(int i:pool[A])for(int j:pool[X])for(int u:paths)for(auto& t:c.extra){
            int d=root(first(u,first(i,first(j,t))));
            check(d>=0);
            ++n;
            low=min(low,d);
        }
        check(n>0);
        cout<<"central "<<paths.size()<<" cases "<<n<<" min "<<low<<endl;
    }
    void verify_all(){
        run();
        bridges();
        leaves();
        auto c=reduce(pendants);
        cout<<"pendants "<<pendants.size()<<" extra "<<c.extra.size()
            <<" lists "<<c.alone.size()<<endl;
        occupied_bridge(c);
        incoming(c);
        opposite();
        central_root(c);
    }
};
}

#ifndef CHECK_ONE_MORE
int main(){
    one_more::Hub solver;
    solver.verify_all();
}
#endif
