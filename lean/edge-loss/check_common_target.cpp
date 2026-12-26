// The two exceptional pairs have a common neighbour in the target.
// Reuse just the ordinary induction, keeping the two plays together.
#define CHECK_ADJACENT_GAPS
#include "check_one_gap.cpp"

namespace common_target {
using Ends=vector<Virt>;
void retain(Kids& list,const Table& t){
    for(int i:list)if(t.above(T[i]))return;
    erase_if(list,[&](int i){return T[i].above(t);});
    list.push_back(save(t));
}

// Root projection for either side of cx, allowing a reservation
// on that edge. Slot zero is the variable, the remaining slots fixed.
Table open_at(int q,const Kids& x){
    Table a(q);
    int k=x.size(),side=role(q,0);
    if(k>2)return a;
    vector<Record> good;
    for(auto& r:scripts(k+1,Root)[side]){
        bool ok=true;
        for(int i=0;i<k;i++){
            auto& t=T[x[i]];int c=r.child[i+1];
            if(c>=W&&role(t.tag,0)==side){ok=false;break;}
            bool found=false;
            for(int j=0;j<D;j++)if(t.cells[c*D+j]!=none){found=true;break;}
            if(!found){ok=false;break;}
        }
        if(ok)good.push_back(r);
    }
    for(auto& r:good)for(auto& s:good){
        int z=2*(r.value+s.value)-charge(q);
        bool ok=true;
        for(int i=0;i<k;i++){
            int h=T[x[i]].cells[r.child[i+1]*D+s.child[i+1]];
            if(h==none){ok=false;break;}
            z+=h;
        }
        if(ok){
            int& c=a.cells[r.child[0]*D+s.child[0]];
            c=max(c,z);
        }
    }
    return a;
}

Virt endpoint(int q,const Kids& x){
    Virt a;
    a.up.tag=a.down.tag=q;
    int k=x.size();check(k<=3);
    for(int m=0;m<(1<<k);m++){
        Kids p,r;
        for(int j=0;j<k;j++)(m>>j&1?p:r).push_back(x[j]);
        int g=p.empty()?0:loop(p);
        if(g==none)continue;
        auto b=go(q,r,Branch,true);
        for(int w:{0,W})for(int i=0;i<D;i++)b.cells[w*D+i]=b.cells[i*D+w]=none;
        plus_table(a.up,b,g);
        plus_table(a.down,open_at(q,r),g);
    }
    return a;
}

// If there are four children, use a nonempty proper subset
// at the first vacancy and the other children for the endpoint.
Virt left(const Kids& x){
    if(x.size()<=3)return endpoint(B,x);
    check(x.size()==4);
    Virt z;
    for(int m=1;m<15;m++){
        Kids p,t;
        for(int i=0;i<4;i++)(m>>i&1?p:t).push_back(x[i]);
        int g=loop(p);
        if(g==none)continue;
        static map<Kids,Virt> cache;
        if(!cache.count(t))cache[t]=endpoint(B,t);
        auto& a=cache.at(t);
        plus_table(z.up,a.up,g);
        plus_table(z.down,a.down,g);
    }
    return z;
}

// Sparse version of plain() for repeated use of the same centre.
struct Context{
    vector<array<int,3>> terms;
    explicit Context(const Virt& c){
        if(c.down.cells[0]!=none)terms.push_back({c.down.cells[0],0,0});
        for(int i=0;i<N;i++){
            if(c.up.cells[i]!=none)terms.push_back({c.up.cells[i],0,i});
            if(c.down.cells[i]!=none)terms.push_back({c.down.cells[i],1,i});
        }
        sort(terms.rbegin(),terms.rend());
    }
    bool ok(const Virt& x)const{
        for(auto [d,b,i]:terms){
            int v=(b?x.up:x.down).cells[i];
            if(v!=none&&v+d>=0)return true;
        }
        return false;
    }
};
enum Case { Matched, Free, Designated };
vector<Context> contexts[3];
bool works(const Virt& x,Case c){
    for(auto& u:contexts[c])if(!u.ok(x))return false;
    return true;
}

// Only the full start is needed on the right arm.
Kids arm(const Kids& far,const vector<Kids>& rest){
    Kids out;
    for(int i:far)for(auto r:rest){
        r.insert(r.begin(),i);
        retain(out,side(r).up);
    }
    return out;
}
void prepare(const Kids& ordinary,const Kids& chosen){
    auto brest=extras(P[B]);
    vector<Kids> others=brest;
    for(int u:ordinary)if(loop({u})<0){
        for(auto r:brest){
            if(any_of(r.begin(),r.end(),[&](int j){return loop({u,j})>=0;}))continue;
            if(r.size()==2&&loop({u,r[0],r[1]})>=0)continue;
            r.push_back(u);
            check(r.size()<=2);
            others.push_back(r);
        }
    }
    Kids req;
    for(int q:{L,Y})for(int i:P[q]){
        auto x=T[i];x.flag=0;x.decomp.clear();
        retain(req,x);
    }
    Ends tmp[3];
    for(auto& r:others)for(int j:req){
        auto s=r;s.insert(s.begin(),j);
        keep(tmp[Matched],endpoint(A,s));
    }
    for(int i:ordinary)keep(tmp[Free],endpoint(A,{i}));
    for(int i:chosen)keep(tmp[Designated],endpoint(A,{i}));
    cout<<"centre contexts";
    for(int i=0;i<3;i++){
        for(auto& h:tmp[i])contexts[i].emplace_back(h);
        cout<<" "<<tmp[i].size();
    }
    cout<<endl;
}

void test(){
    auto rest=extras(collect({A,B}));
    Kids anchors=P[A];
    for(auto r:extras(P[B]))for(int i:P[L]){
        r.insert(r.begin(),i);
        retain(anchors,go(A,r,Branch,true));
        r.erase(r.begin());
    }
    Kids loose,chosen,nonleaf;
    for(auto r:rest){
        retain(loose,side(r).up);
        for(int i:anchors){
            auto t=r;t.insert(t.begin(),i);
            auto u=side(t).up;
            retain(chosen,u);
            if(T[i].gain()==none)retain(nonleaf,u);
        }
    }
    cout<<"anchors "<<anchors.size()<<" optional sets "<<rest.size()
        <<" far "<<loose.size()<<" chosen "<<chosen.size()<<" matched "<<nonleaf.size()<<endl;
    auto leaf=go(A,{});leaf.flag=extension(A,{});
    check(any_of(anchors.begin(),anchors.end(),[&](int i){
        return T[i].gain()!=none&&leaf.above(T[i]);
    }));
    auto free_arm=arm(loose,rest),designated_arm=arm(nonleaf,rest);
    prepare(free_arm,designated_arm);

    // The same anchor at y or x. First use the weaker representatives
    // at y. For unresolved cases, retain the identities of its children.
    map<int,Kids> bad;
    for(int i:chosen){
        for(int t=0;t<int(rest.size());t++){
            auto r=rest[t];r.insert(r.begin(),i);
            auto z=left(r);
            if(!works(z,Matched)||!works(z,Designated))bad[i].push_back(t);
        }
    }
    long long shared=0,retry=0,alternative=0;
    for(int b:anchors)for(auto r:rest){
        auto s=r;s.insert(s.begin(),b);
        auto c=side(s);
        int best=-1;
        for(int i:chosen)if(c.up.above(T[i])&&(best<0||bad[i].size()<bad[best].size()))best=i;
        check(best>=0);
        shared+=rest.size();
        if(bad[best].empty())continue;
        int v=save(c.up),bare=save(side(r).up);
        for(int t:bad[best]){
            ++retry;
            auto q=rest[t];q.insert(q.begin(),v);
            auto z=left(q);
            auto pass=[&]{
                return works(z,Matched)&&(T[b].gain()!=none||works(z,Designated));
            };
            if(pass())continue;
            ++alternative;
            q=rest[t];q.insert(q.begin(),{b,bare});
            auto h=left(q);
            plus_table(z.up,h.up,0);
            plus_table(z.down,h.down,0);
            check(pass());
        }
    }
    cout<<"shared "<<shared<<" retry "<<retry<<" alternative "<<alternative<<endl;

    long long separate=0,isolated=0,reversed=0;
    for(int b:anchors)for(int y:chosen)for(auto r:rest){
        ++separate;
        r.insert(r.begin(),{b,y});
        auto z=left(r);
        check(works(z,Matched));
        if(T[b].gain()==none)check(works(z,Free));
    }
    // With c and b isolated, keep a designated nonleaf at both far
    // endpoints. If necessary, try cx from the other side via cu.
    Ends both;
    for(int v:nonleaf)for(auto r:rest){
        r.insert(r.begin(),v);
        keep(both,left(r));
    }
    for(int b:anchors)if(T[b].gain()!=none)
    for(int y:nonleaf)for(auto r:rest){
        ++isolated;
        r.insert(r.begin(),{b,y});
        auto z=left(r);
        if(works(z,Designated))continue;
        auto w=endpoint(A,{save(z.up)});
        for(auto& u:both){
            if(plain(z,endpoint(A,{save(u.up)})))continue;
            ++reversed;check(plain(w,u));
        }
    }
    cout<<"separate "<<separate<<" isolated "<<isolated
        <<" both "<<both.size()<<" reversed "<<reversed<<endl;
}
}

#ifndef CHECK_THREE_GAPS
int main(){
    induction();
    common_target::test();
}
#endif
