// Problem 13. Add bistable components and even cliques to OwnerArcs.
// Keep the two plays together, including both orientations of an edge.
#define CHECK_OWNER_ARCS
#include "../../lean/edge-loss/check_owner_arcs.cpp"

namespace balanced_owner {
using namespace owner_arcs;

struct Reader:Arcs{
    static constexpr int target=B0,subdivision=Q;
    Kids special,from_target;
    map<int,int> restricted;

    // The parent is always outside. A usual C child cannot reserve it.
    // Mark all incoming alternatives with tag A after removing such slots.
    Kids choices(){
        Kids v=special;
        for(int i:pool[entry]){
            if(!restricted.count(i))restricted[i]=save(outside(T[i]));
            v.push_back(restricted.at(i));
        }
        return minimal(v);
    }
    void cliques(){
        auto e=reduce(pool[Y]);
        int leaf=make(A,{});
        for(auto& t:e.extra){
            auto z=lift(A,first(mate({}),t));
            plus_table(z,outside(lift(B,first(leaf,t))),0);
            common_target::retain(special,z);
            auto w=lift(A,first(mate({}),first(triangle,t)));
            plus_table(w,lift(A,first(mate({triangle}),t)),0);
            common_target::retain(special,w);
        }
    }
    void balanced(){
        // The entry is on the target side. Delete one neighbour.
        // What remains is a tree with a subdivision on each edge.
        for(;;){
            auto a=pool[target],b=pool[subdivision];
            // Even if this node has no subdivision child, retain one
            // incoming pair before reducing the list to a nonempty one.
            auto h=reduce(append(b,from_target));
            for(auto& t:h.alone)offer(target,A,t);
            need(subdivision,B,pool[target],{{}});
            if(a==pool[target]&&b==pool[subdivision])break;
        }
        auto h=reduce(append(pool[subdivision],from_target));
        int j=make(B,{});
        // Put the neighbour back as a leaf. A nontrivial remaining
        // tree supplies at least one subdivision below the entry.
        for(int i:pool[subdivision])for(auto& t:h.extra)
            common_target::retain(special,lift(A,first(j,first(i,t))));
        cout<<"balanced "<<pool[target].size()<<" "<<pool[subdivision].size()
            <<" extra "<<h.extra.size()<<" special "<<special.size()<<endl;
    }
    void combine_all(){
        set<Kids> visited;
        int added=0;
        for(int n=1;;n++){
            auto old=pool[Y],a=pool[A],b=pool[B],u=pool[lightA],v=pool[lightB];
            auto l=pool[entry],s=special,x=pool[X],y=from_target;
            cliques();
            balanced();
            auto list=choices();
            auto c=reduce(list);
            for(auto& t:c.alone)offer(X,B,t);
            for(auto& t:c.alone)if(!t.empty())for(int j:pool[X])offer(B,B,first(j,t));
            for(int i:pool[A])for(int j:pool[X])for(auto& t:c.extra){
                auto g=first(i,first(j,t));
                if(!visited.insert(g).second)continue;
                // A parent on the target side can reserve this edge.
                // Keep the unstripped table even if it would close.
                auto original=lift(B,g);
                common_target::retain(from_target,original);
                auto z=outside(original);
                if(status(z)==3){
                    common_target::retain(pool[Y],z);
                    ++added;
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
            cout<<"augmented "<<n<<" children "<<list.size()<<" extra "<<c.extra.size()
                <<" lists "<<c.alone.size()<<" inbound "<<visited.size()<<" add "<<added
                <<" from target "<<from_target.size()
                <<" sizes "<<pool[X].size()<<" "<<pool[Y].size()<<" "<<pool[A].size()
                <<" "<<pool[B].size()<<" "<<pool[lightA].size()
                <<" "<<pool[lightB].size()<<" "<<pool[entry].size()<<endl;
            if(a==pool[A]&&b==pool[B]&&u==pool[lightA]&&v==pool[lightB]
                    &&old==pool[Y]&&l==pool[entry]&&s==special&&x==pool[X]
                    &&y==from_target)break;
        }
        auto b=pool[B],v=pool[lightB];
        expand();
        check(pool[B]==b&&pool[lightB]==v);
        alone=reduce(choices()).alone;
        int worst=100,n=0;
        for(auto& x:alone)if(!x.empty())for(int y:pool[X])for(int i:pool[A]){
            ++n;
            int d=root(first(i,first(y,x)));
            check(d>=0);
            worst=min(worst,d);
        }
        check(n>0);
        cout<<"openings "<<n<<" min "<<worst<<endl;
        cycles(reduce(both()),reduce(others()));
    }
    void run(){
        saturate();
        branches();
        augment();
        check(below_entry.empty()&&pool[target].empty()&&pool[subdivision].empty());
        combine_all();
    }
};
}

#ifndef CHECK_BALANCED_OWNER
int main(){
    balanced_owner::Reader verifier;
    verifier.run();
}
#endif
