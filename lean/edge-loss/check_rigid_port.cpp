// RigidPort.md. Enter a path component at any of its vertices.
#define CHECK_RIGID_PATH
#include "check_rigid_path.cpp"

namespace rigid_port {
using namespace rigid_path;

struct Port:Path{
    Kids new_tables;
    int ends=0,left=0,right=0,restored=0,failed=0;
    map<Kids,int> memo_port[2];

    // A table facing an outside parent. Remove the reservation
    // from the B side before merging with an A table.
    static Table outside(const Table& v){
        auto r=v;
        r.tag=A;
        r.decomp.clear();
        r.flag=0;
        strip(r);
        return r;
    }
    void endpoints(){
        for(auto p:paths[0]){
            auto z=outside(T[p[B]]);
            plus_table(z,T[p[A]],0);
            if(status(z)==3){
                ++ends;
                common_target::retain(new_tables,z);
            }
        }
        cout<<"endpoint "<<ends<<" tables "<<new_tables.size()<<endl;
    }
    // The sole feasible top word for a nonempty subtree in a
    // one-child closure is UD. If one side settles the case by
    // itself it need not be saved.
    int projected(int q,const Kids& g){
        auto& m=memo_port[q];
        if(!m.count(g)){
            auto r=lift(q,g);
            if(q==B)r=outside(r);
            m[g]=status(r)<3?-1:save(r);
        }
        return m.at(g);
    }
    int primary(Pair p,Pair q,const Kids& t){
        return projected(B,first(p[A],first(q[A],t)));
    }
    bool accept(Pair p,Pair q,const Kids& t,int f,int b,bool exact){
        if(b<0)return true;
        int a=projected(A,target(first(p[B],first(q[B],t)),f));
        if(a<0)return true;
        auto r=T[b];
        r.flag=0;
        r.decomp.clear();
        plus_table(r,T[a],0);
        if(status(r)<3)return true;
        if(exact){
            ++failed;
            common_target::retain(new_tables,r);
        }
        return false;
    }

    static void add_id(Kids& g,int i){
        for(int j:g)if(T[i].above(T[j]))return;
        erase_if(g,[&](int j){return T[j].above(T[i]);});
        g.push_back(i);
    }
    // Weaken a pair of tables in two stages. Keep all preimages
    // for the cases where the weakened bounds do not suffice.
    using Groups=map<int,map<int,Chain>>;
    Groups groups(const Chain& states){
        Kids firsts;
        for(auto p:states)add_id(firsts,p[A]);
        map<int,Chain> by_first;
        for(auto p:states){
            auto it=find_if(firsts.begin(),firsts.end(),
                            [&](int i){return T[p[A]].above(T[i]);});
            check(it!=firsts.end());
            by_first[*it].push_back(p);
        }
        Groups ans;
        for(auto& [i,v]:by_first){
            Kids seconds;
            for(auto p:v)add_id(seconds,p[B]);
            for(auto p:v){
                auto it=find_if(seconds.begin(),seconds.end(),
                                [&](int j){return T[p[B]].above(T[j]);});
                check(it!=seconds.end());
                ans[i][*it].push_back(p);
            }
        }
        return ans;
    }
    void interior(){
        const auto l=groups(paths[1]),r=groups(paths[0]);
        for(auto& [i,x]:l)for(auto& [j,y]:r)for(auto& t:extra){
            ++left;
            int b=projected(B,first(i,first(j,t)));
            if(b<0)continue;
            for(auto& [k,v]:x)for(auto& [m,w]:y)for(int f:{0,1}){
                ++right;
                if(accept({i,k},{j,m},t,f,b,false))continue;
                for(auto p:v)for(auto q:w){
                    ++restored;
                    accept(p,q,t,f,primary(p,q,t),true);
                }
            }
        }
        cout<<"interior "<<left<<" "<<right<<" restored "<<restored
            <<" failed "<<failed<<" tables "<<new_tables.size()<<endl;
    }
    void compress(){
        map<Pair,Kids> classes;
        for(int i:new_tables){
            auto& z=T[i].cells;
            classes[{z[D+1],z[2*D+2]}].push_back(i);
        }
        Kids lower;
        for(auto& item:classes){
            Table z(A);
            z.cells.fill(cap);
            for(int i:item.second)
                for(int k=0;k<N;k++)z.cells[k]=min(z.cells[k],T[i].cells[k]);
            common_target::retain(lower,z);
        }
        pool[Y]=minimal(append(pool[Y],lower));
        cout<<"classes "<<classes.size()<<" lower "<<lower.size()
            <<" final Y "<<pool[Y].size()<<endl;
    }
    void run(){
        saturate();
        branches();
        attach();
        prepare();
        components();
        close_paths();
        endpoints();
        interior();
        compress();
        expand();
        auto w=reduce(both()),c=reduce(others());
        cycles(w,c);
        starts(w,c);
    }
};
}

#ifndef CHECK_RIGID_PORT
int main(){
    rigid_port::Port solver;
    solver.run();
}
#endif
