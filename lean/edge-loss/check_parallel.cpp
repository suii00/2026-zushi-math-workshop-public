// Joint gains from disjoint marked segments. See Parallel.md.
// Reuse exactly the record generator and the lower-bound tables of Marked.md.
#define MARKED_LIBRARY
#include "check_marked.cpp"

namespace parallel {
// Recompute the new steps from pairs of local records, without the
// max-plus decomposition. Omit a record if some child word has no
// finite entry at all on the appropriate axis of its table.
Table direct(int q,const vector<int>& kids,Mode mode){
    Table out(0,0);auto& z=scripts(int(kids.size()),mode,q);
    array<vector<Record>,2> okays;
    for(int s:{0,1})for(auto& r:z[s]){
        bool okay=true;
        for(int j=0;j<int(kids.size());j++){
            bool yes=false;
            for(int l=0;l<D;l++){
                int target=s?r.child[j]*D+l:l*D+r.child[j];
                if(T[kids[j]].cells[target]!=none){yes=true;break;}
            }
            if(!yes){okay=false;break;}
        }
        if(okay)okays[s].push_back(r);
    }
    for(auto& a:okays[0])for(auto& b:okays[1]){
        int v=mode==Loop?0:12*(a.value+b.value)-6-4*q;
        bool ok=true;
        for(int j=0;j<int(kids.size());j++){
            int d=T[kids[j]].cells[b.child[j]*D+a.child[j]];
            if(d==none){ok=false;break;}
            v+=d;
        }
        if(ok&&v>=-cutoff){
            int& s=out.cells[a.top*D+b.top];
            s=max(s,min(cap,v));
            if(mode==Loop&&s==0)return out;
        }
    }
    return out;
}

Table compose(int q,const vector<int>& kids,Mode mode=Branch){
    auto r=combine(q,kids,mode);
    check(r.cells==direct(q,kids,mode).cells);
    return r;
}
using Mask=array<int,N>;
using Family=vector<int>;
map<Mask,int> names;

// All synthetic tables below use 6*g. After forgetting the values,
// a zero denotes a permitted pair, not a guarantee of nonnegative gain.
Mask empty_mask(){
    Mask r;
    r.fill(none);
    return r;
}
int label(Mask t){
    auto [p,fresh]=names.try_emplace(t,-1);
    if(fresh){
        Table u(0,0);
        u.cells=t;
        p->second=save(u);
    }
    return p->second;
}
int weight(const Mask& r){return N-count(r.begin(),r.end(),none);}
Mask support(Mask r){
    for(int& v:r)if(v!=none)v=0;
    return r;
}

// Every even branch, and every odd one recorded with a non-leaf table.
int common(int parity){
    Mask r{};
    int used=0;
    for(int tag=0;tag<4;++tag)for(int id:A[tag][parity]){
        const auto& t=T[id];
        if(t.leaf){check(parity==1);continue;}
        ++used;
        for(int i=0;i<N;i++)if(t.cells[i]==none)r[i]=none;
    }
    for(int i:{D+2,D+1,4*D+4})check(r[i]!=none);
    cout<<"parity "<<parity<<" non-leaf tables "<<used<<" common "<<weight(r)<<endl;
    return label(r);
}

// We keep only minimal lower bounds. All applications are monotone.
bool put_minimum(Family& group,int z){
    for(int r:group)if(T[z].above(T[r]))return false;
    erase_if(group,[&](int r){return T[r].above(T[z]);});
    group.push_back(z);
    return true;
}

int tools[2]; // indices of the two common supports
vector<vector<int>> siblings;

int apply_at(int t,int context,int mark,bool forget){
    auto v=siblings[context];
    v.push_back(t);
    auto r=compose(mark,v).cells;
    if(forget)return label(support(r));
    for(int& x:r)if(x!=none)x=min(x,18);
    return label(r);
}

// Unrestricted lengths of the two types of single-path extension.
void along(Family& pool){
    for(;;){
        bool change=false;
        const Family old=pool;
        for(int r:old)for(int j:{0,1})change|=put_minimum(pool,apply_at(r,j,0,false));
        if(!change)return;
    }
}

void loops(const Family& pool,int from){
    for(int r:pool)for(int k=from;k<=4;k++){
        vector<int> v(k-1,tools[0]);
        v.push_back(label(support(T[r].cells)));
        check(compose(0,v,Loop).gain()==0);
    }
}

// After adding a parent of this arity, ignoring scores and reservations,
// all of its nominal requirements lie in this rectangle. The active child
// comes last. The record generator allows an empty child word only at 0.
bool covers(int id,int k,int mark){
    bool used[W]{};
    for(auto& a:scripts(k,Branch,mark)[0])used[a.top%W]=true;
    for(auto& a:scripts(k,Branch,mark)[1])check(used[a.top%W]);
    check(!used[0]);
    for(int i=1;i<W;i++)for(int j=1;j<W;j++)
        if(used[i]&&used[j]&&T[id].cells[i*D+j]==none)return false;
    return true;
}

void verify(){
    for(int p:{0,1})tools[p]=common(p);
    // Turn off early stopping against marked families in combine().
    for(auto& block:A)for(auto& group:block)group.clear();
    int f=label(compose(0,{}).cells),e=tools[0],o=tools[1];
    check(T[f].cells[D+1]!=none);
    siblings={{},{f},{e},{o},{e,e},{o,e},{f,e}};

    auto start=empty_mask();
    start[D+2]=0;
    int id=label(start);
    for(int i=0;i<3;i++)id=apply_at(id,0,0,false);
    auto seed=empty_mask();
    int low=0;
    for(int i:{1,5,8,14})for(int j:{2,4,7,9,10,15,16}){
        low=min(low,T[id].cells[i*D+j]);
        seed[i*D+j]=0;
    }
    check(low>=-18);
    cout<<"seed "<<weight(seed)<<" minimum "<<low<<endl;
    // Use the top mark as a side leaf if there is no actual side leaf.
    Family pool{apply_at(label(seed),1,0,true)};
    {
        along(pool);
        loops(pool,2);
        Family next;
        for(int t:pool)for(int j=2;j<7;j++)put_minimum(next,apply_at(t,j,0,true));
        cout<<"fork before "<<pool.size()<<" after "<<next.size()<<endl;
        pool=next;
    }
    for(int step=1;step<=2;step++){
        loops(pool,1);
        Family next;
        int count=0;
        for(int t:pool)for(int j=0;j<7;j++)for(int mark:{0,1}){
            auto r=apply_at(t,j,mark,true);
            ++count;
            if(!covers(r,1+int(siblings[j].size()),mark)){
                check(step==1 && !mark && (j==0 || j==2));
                next.push_back(r);
            }
        }
        cout<<"step "<<step<<" checked "<<count<<" require more "<<next.size()<<endl;
        pool=next;
    }
    check(pool.empty());
}
} // namespace parallel

int main(){
    close_families();
    check_roots();
    parallel::verify();
}
