// RigidPath.md. Each path suffix is compared simultaneously for
// the two possible colour classes used as local targets.
#define CHECK_RIGID_FOUR
#include "check_rigid_four.cpp"

namespace rigid_path {
using namespace rigid_four;

struct Path:Four{
    using Pair=array<int,2>;
    using Chain=vector<Pair>;
    Chain leaf,paths[2];
    map<Kids,int> memo_gain[2];
    int rounds=0,transitions=0,roots=0,retry=0,exact=0,shift=0;
    int unpack=0,third=0,worst=100;

    static bool dominates(Pair p,Pair q){
        return T[p[A]].above(T[q[A]])&&T[p[B]].above(T[q[B]]);
    }
    static void add(Chain& states,Pair p){
        for(auto q:states)if(dominates(p,q))return;
        erase_if(states,[&](Pair q){return dominates(q,p);});
        states.push_back(p);
    }
    Kids target(const Kids& g,int f){
        return f?first(start[2],g):g;
    }
    Pair tip(const Kids& t,int f){
        return {make(A,target(t,f)),make(B,t)};
    }
    Pair step(Pair p,const Kids& t,int f){
        return {make(A,target(first(p[B],t),f)),make(B,first(p[A],t))};
    }
    void close_paths(){
        for(auto& t:alone)for(int f:{0,1})add(leaf,tip(t,f));
        paths[1]=leaf;
        set<Pair> used[2];
        for(;;){
            int r=rounds++%2;
            auto before=paths[r];
            for(auto p:paths[1-r])if(used[1-r].insert(p).second)
                for(auto& t:extra)for(int f:{0,1}){
                    add(paths[r],step(p,t,f));
                    ++transitions;
                }
            if(before==paths[r])break;
        }
        cout<<"path rounds "<<rounds<<" tips "<<leaf.size()
            <<" even "<<paths[0].size()<<" odd "<<paths[1].size()
            <<" steps "<<transitions<<endl;
    }
    int gain(int q,const Kids& g){
        auto& m=memo_gain[q];
        if(!m.count(g)){
            if(q==B)check(g.size()<=3);
            m[g]=q==A?root_value(g):go(B,g,Root,true).gain();
        }
        return m.at(g);
    }
    int second(Pair p,Pair q,const Kids& t,int f){
        int d=gain(A,target(first(p[B],first(q[B],t)),f));
        if(d>=0)return d;
        return max(d,gain(B,first(p[A],first(q[A],t))));
    }
    void passed(int d){
        check(d>=0);
        worst=min(worst,d);
    }
    void verify(Pair p,Pair q,const Kids& t,int f){
        ++roots;
        int d=second(p,q,t,f);
        if(d>=0)return passed(d);
        ++retry;
        // Restore all tips that could have used representative p.
        for(auto& l:alone)for(int x:{0,1}){
            auto a=tip(l,x);
            if(!dominates(a,p))continue;
            ++exact;
            int d=second(a,q,t,f);
            if(d<0){
                ++shift;
                auto b=step(q,t,f);
                d=max(gain(A,target(first(b[B],l),x)),
                      gain(B,first(b[A],l)));
            }
            if(d>=0){
                passed(d);
                continue;
            }
            // Restore one step on the other side, so that the
            // third path vertex can also be the initial hole.
            auto h=step(a,t,f);
            for(auto k:paths[1])for(auto& e:extra)for(int y:{0,1}){
                auto b=step(k,e,y);
                if(!dominates(b,q))continue;
                ++unpack;
                d=second(a,b,t,f);
                if(d<0){
                    ++third;
                    d=second(h,k,e,y);
                }
                passed(d);
            }
        }
    }
    void run_paths(){
        // Only the C tables are needed from the previous check.
        saturate();
        branches();
        auto c=reduce(pool[entry]);
        alone=c.alone;
        extra=c.extra;
        for(auto& t:alone)check(t.size()<=2);
        for(auto& t:extra)check(t.size()<=1);
        close_paths();
        for(auto p:leaf)for(auto q:paths[0])for(auto& t:extra)
            for(int f:{0,1})verify(p,q,t,f);
        cout<<"path starts "<<roots<<" retry "<<retry<<" exact "<<exact
            <<" first "<<shift<<" unpack "<<unpack<<" third "<<third
            <<" min "<<worst<<endl;
    }
};
}

#ifndef CHECK_RIGID_PATH
int main(){
    rigid_path::Path solver;
    solver.run_paths();
}
#endif
