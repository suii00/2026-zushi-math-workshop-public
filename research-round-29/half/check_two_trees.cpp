// TwoTrees.md. One pair joins two subdivided trees. Keep track
// of a pendant pair at positive distance in each of them.
#ifndef CHECK_BALANCED_OWNER
#define CHECK_OWNER_ARCS
#include "../../lean/edge-loss/check_owner_arcs.cpp"
#endif

namespace two_trees {
using namespace owner_arcs;

template<class Base> struct Join:Base {
    using Base::both;
    using Base::make;
    using Base::pool;
    using Base::root;
    using Base::reduce;
    using Base::lift;
    using Base::minimal;
    using Base::start;

    // Keep one marked child, allowing any list of unmarked children.
    Kids step(const Kids& from,const Lists& extra){
        Kids out;
        for(int i:from){
            int b=make(B,{i});
            for(auto& t:extra)
                common_target::retain(out,lift(A,first(b,t)));
        }
        return out;
    }
    // At x the parent of left, or at y the parent of right.
    void test(const string& label,const Kids& left,const Kids& right){
        int n=0,at_y=0,leaves=0,low=100;
        for(int i:left)for(int j:right){
            ++n;
            int d=root({i,make(B,{j})});
            if(d<0){
                d=root({j,make(B,{i})});
                if(d>=0)++at_y;
            }
            if(d<0){
                // The empty word in both plays forces both sides
                // to be just leaves. The target then has size two.
                check(T[i].cells[0]!=none&&T[j].cells[0]!=none);
                ++leaves;
                continue;
            }
            low=min(low,d);
        }
        check(n>leaves);
        cout<<label<<" cases "<<n<<" second end "<<at_y
            <<" leaves "<<leaves<<" min "<<low<<endl;
    }
    void bridges(){
        auto w=reduce(both()),v=reduce(pool[B]);
        Kids all=minimal(append(pool[A],pool[Base::lightA]));
        Kids endpoint,with_branch;
        for(auto& t:w.extra)
            common_target::retain(endpoint,lift(A,first(start[2],t)));
        for(auto& t:w.alone)if(!t.empty())
            common_target::retain(with_branch,lift(A,first(start[2],t)));

        // One P is marked. It starts at the vertex with P, then
        // rises by one subdivision and one target at each step.
        Kids one=step(endpoint,w.extra),away=one;
        int passes=0;
        for(;;){
            ++passes;
            auto old=away;
            auto next=step(away,w.extra);
            for(int i:next)Base::add_id(away,i);
            if(away==old)break;
        }
        cout<<"mark "<<endpoint.size()<<" plus "<<with_branch.size()
            <<" one "<<one.size()<<" away "<<away.size()
            <<" passes "<<passes<<endl;
        // A side with no P has a distinguished path of length at
        // least two before subdivision.
        Kids far=step(step(pool[A],v.extra),v.extra);
        test("ordinary",pool[A],pool[A]);
        test("two marks",away,away);
        test("distance one",one,pool[A]);
        test("long",far,all);
        test("shared",with_branch,all);
        test("leaf",{make(A,{})},all);
    }

    // The trees need not be joined by a pair. If they are joined
    // by an edge from one pair to a different pair, use that edge.
    void pair_edge(){
        int l=make(B,{}),n=0,low=100;
        for(int i:pool[A])for(int j:pool[A]){
            int d=root({i,l,make(B,{j,l})});
            ++n;
            check(d>=0);
            low=min(low,d);
        }
        check(n>0);
        cout<<"pair edge "<<n<<" min "<<low<<endl;
    }
};
}
#ifndef CHECK_TWO_TREES
int main(){
    two_trees::Join<owner_arcs::Arcs> solver;
    solver.saturate();
    solver.bridges();
    solver.pair_edge();
}
#endif
