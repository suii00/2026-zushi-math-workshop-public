// Two exceptional edges at distance three. Include the ordinary
// induction and the endpoint with an allowed cross reservation.
#define CHECK_THREE_GAPS
#include "check_common_target.cpp"

namespace three_gaps {
using namespace common_target;

// If the parent of x is p in I then xp may be reserved.
// On the right uq cannot be reserved, since q is outside.
Ends arms(const Ends& far,const vector<Kids>& rest,bool allow){
    Ends out;
    for(auto& y:far){
        int i=save(y.up);
        for(auto r:rest){
            r.insert(r.begin(),i);
            auto x=allow?endpoint(B,r):side(r);
            if(r.size()<=2){
                // Start at y. The parent of x in this orientation is y.
                // Its first child represents p or q, its second child
                // (when present) is the other remaining branch.
                auto& rec=scripts(r.size(),Branch)[1];
                for(auto& a:rec)if(a.top<W)for(auto& b:rec)if(b.top<W){
                    int v=y.down.cells[a.top*D+b.top];
                    if(v==none)continue;
                    if(r.size()==2){
                        if((a.child[1]>=W||b.child[1]>=W)&&role(T[r[1]].tag,0))continue;
                        int k=T[r[1]].cells[a.child[1]*D+b.child[1]];
                        if(k==none)continue;
                        v+=k;
                    }
                    int z=a.child[0]*D+b.child[0];
                    if(!z)continue;
                    if(!allow&&(a.child[0]>=W||b.child[0]>=W))continue;
                    v+=2*(a.value+b.value);
                    x.down.cells[z]=max(x.down.cells[z],v);
                }
            }
            keep(out,x);
        }
    }
    return out;
}

void paired_edge(const Kids& h,const Ends& far,const vector<Kids>& rest){
    Ends opt[2][2];
    for(int k:{0,1}){
        auto loose=k?rest:extras(P[B]);
        for(int i:h)for(auto r:loose){
            r.insert(r.begin(),i);
            keep(opt[k][r.size()>1],endpoint(k?B:A,r));
        }
    }
    int count=0;
    for(int a:{0,1})for(int b:{0,1}){
        cout<<"paired "<<a<<b<<" sizes "<<opt[0][a].size()<<" "<<opt[1][b].size()<<endl;
        if(!a&&!b)continue;
        for(auto& l:opt[0][a])for(auto& r:opt[1][b]){
            check(plain(l,r));++count;
        }
    }

    // If both optional lists are empty, retain both orientations.
    // The first of the two endpoint centres to be exposed is p or q.
    map<int,Virt> lefts,rights;
    for(auto& x:arms(far,rest,true))lefts.emplace(save(x.up),x);
    for(auto& x:arms(far,rest,false))rights.emplace(save(x.up),x);
    int retry=0;
    for(auto& [i,x]:lefts)for(auto& [j,u]:rights){
        auto p=endpoint(A,{i}),q=endpoint(B,{j});
        if(plain(p,q))continue;
        ++retry;
        check(plain(x,endpoint(A,{save(q.up)}))||plain(u,side({save(p.up)})));
    }
    cout<<"ordinary pairs "<<count<<" bare "<<lefts.size()<<" "<<rights.size()
        <<" rerooted "<<retry<<endl;
}

// After ordinary groups have been removed, allow the arm to close
// with an inclusion-minimal subset of the other optional children.
vector<Kids> options(const Kids& h,const vector<Kids>& rest){
    auto out=rest;
    for(int i:h)if(loop({i})<0)for(auto r:rest){
        if(any_of(r.begin(),r.end(),[&](int j){return loop({i,j})>=0;}))continue;
        if(r.size()==2&&loop({i,r[0],r[1]})>=0)continue;
        r.push_back(i);
        check(r.size()<=2);out.push_back(r);
    }
    return out;
}
Kids required(Kids list){
    Kids out;
    for(int i:list){
        auto t=T[i];t.flag=0;t.decomp.clear();retain(out,t);
    }
    return out;
}

long long restores=0;
void restore(const Virt& l,int j,const Kids& h,const vector<Kids>& rest){
    for(int i:h)for(auto g:rest){
        if(!g.empty()&&loop({i})>=0)continue;
        if(g.size()==2&&(loop({i,g[0]})>=0||loop({i,g[1]})>=0))continue;
        g.insert(g.begin(),i);
        if(loop(g)<0)continue;
        ++restores;
        g.insert(g.begin(),j);
        check(plain(l,left(g)));
    }
}

void other_edge(const Kids& h,const vector<Kids>& rest){
    auto li=options(h,extras(P[B])),lo=options(h,rest);
    auto ri=required(collect({L,Y})),ro=required(P[J]);
    Ends in,out,mixed;
    for(int j:ri)for(auto r:li){
        r.insert(r.begin(),j);keep(in,endpoint(A,r));
    }
    for(int j:ro)for(auto r:lo){
        r.insert(r.begin(),j);
        keep(out,side(r));
        if(r.size()>1)keep(mixed,endpoint(B,r));
    }
    for(auto& l:out)for(auto& r:out)check(plain(l,r));
    int extra=0;
    for(auto& l:in){
        for(auto& r:mixed)check(plain(l,r));
        for(int j:ro)if(!plain(l,endpoint(B,{j}))){
            ++extra;restore(l,j,h,rest);
        }
    }
    cout<<"options "<<li.size()<<" "<<lo.size()<<" mates "<<ri.size()<<" "<<ro.size()
        <<" centres "<<in.size()<<" "<<out.size()<<" "<<mixed.size()
        <<" extra "<<extra<<" restores "<<restores<<endl;
}

void test(){
    auto rest=extras(collect({A,B}));
    Kids anchors=P[A];
    for(auto r:extras(P[B]))for(int i:P[L]){
        auto t=r;t.insert(t.begin(),i);
        retain(anchors,go(A,t,Branch,true));
    }
    Kids full;
    Ends far;
    for(int i:anchors)for(auto r:rest){
        r.insert(r.begin(),i);auto z=side(r);
        retain(full,z.up);keep(far,z);
    }
    auto h=common_target::arm(full,rest);
    cout<<"anchors "<<anchors.size()<<" full "<<full.size()
        <<" far "<<far.size()<<" arm "<<h.size()<<endl;
    paired_edge(h,far,rest);
    other_edge(h,rest);
}
}
#ifndef CHECK_THREE_PAIR_HUB
int main(){
    induction();
    three_gaps::test();
}
#endif
