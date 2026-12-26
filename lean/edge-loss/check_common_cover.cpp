// Two exceptional pairs sharing a neighbour on the cover side.
#define CHECK_ADJACENT_GAPS
#include "check_one_gap.cpp"

namespace centre {
using Ends=vector<Virt>;
void retain(Kids& list,const Table& t){
    for(int i:list)if(t.above(T[i]))return;
    erase_if(list,[&](int i){return T[i].above(t);});
    list.push_back(save(t));
}

// A far endpoint, followed by the near endpoint. We may open at the
// far endpoint if the near endpoint has no other remaining child.
// Keep the empty/empty entry exclusively for opening at the near endpoint.
Ends ends(const Ends& far,const vector<Kids>& rest){
    Ends out;
    for(auto& y:far){
        int j=save(y.up);
        for(auto r:rest){
            r.insert(r.begin(),j);
            auto x=side(r);
            if(r.size()==1){
                auto& rec=scripts(1,Branch)[1];
                for(auto& a:rec)if(a.top<W&&a.child[0]<W)
                for(auto& b:rec)if(b.top<W&&b.child[0]<W){
                    int k=a.child[0]*D+b.child[0];
                    int z=y.down.cells[a.top*D+b.top];
                    if(!k||z==none)continue;
                    x.down.cells[k]=max(x.down.cells[k],z+2*(a.value+b.value));
                }
            }
            keep(out,x);
        }
    }
    return out;
}

int paired(const Virt& l,const Virt& r){
    int d=l.down.cells[0]+r.down.cells[0];
    for(int j=0;j<N;j++)d=max({d,l.up.cells[j]+r.down.cells[j],
                                  l.down.cells[j]+r.up.cells[j]});
    return d;
}

map<int,Virt> saved;
Kids index(const Ends& e){
    Kids v;
    for(auto& h:e){
        int i=save(h.up);
        saved.emplace(i,h);v.push_back(i);
    }
    return v;
}

// Check one to three incident branches, including either or both arms.
// When rerooting, a visit to the centre is guaranteed on both plays.
bool at_root(const Kids& s,int d){
    if(d==none)return false;
    if(go(B,s,Root,true).gain()+d>=0)return true;
    for(int i:s)if(saved.count(i)){
        auto t=s;t.erase(find(t.begin(),t.end(),i));
        if(paired(side(t),saved.at(i))+d>=0)return true;
    }
    return false;
}

long long recovered=0;
// Put back the group containing the second arm. It was the last group,
// so its other members were the entire reduced list of optional children.
void restore(int first,int j,const Kids& second,const vector<Kids>& rest){
    for(int u:second)for(auto r:rest){
        if(!r.empty()&&loop({u})>=0)continue;
        if(r.size()==2&&(loop({u,r[0]})>=0||loop({u,r[1]})>=0))continue;
        r.push_back(u);
        if(loop(r)<0)continue;
        ++recovered;
        r.push_back(j);r.push_back(first);
        bool ok=false;
        for(int m=0;m<(1<<r.size())&&!ok;m++){
            Kids s,t;
            for(int i=0;i<int(r.size());i++)(m>>i&1?s:t).push_back(r[i]);
            if(s.size()<=3&&t.size()<=3)ok=at_root(t,s.empty()?0:loop(s));
        }
        check(ok);
    }
}

void test(){
    auto rest=extras(collect({A,B}));
    Kids anchors=P[A];
    for(auto r:extras(P[B]))for(int i:P[L]){
        auto t=r;t.insert(t.begin(),i);
        retain(anchors,go(A,t,Branch,true));
    }
    Ends chosen,other;
    for(auto r:rest){
        keep(other,side(r));
        for(int i:anchors){
            auto t=r;t.insert(t.begin(),i);
            keep(chosen,side(t));
        }
    }
    auto first=index(ends(chosen,rest)),second=index(ends(other,rest));
    cout<<"anchors "<<anchors.size()<<" arms "<<first.size()<<" "<<second.size()<<endl;

    vector<Kids> options=rest;
    for(int u:second)if(loop({u})<0){
        for(auto r:rest){
            if(any_of(r.begin(),r.end(),[&](int k){return loop({u,k})>=0;}))continue;
            if(r.size()==2&&loop({u,r[0],r[1]})>=0)continue;
            r.push_back(u);
            check(r.size()<=2);
            options.push_back(r);
        }
    }
    long long tried=0,extra=0;
    for(int j:P[J])for(auto r:options){
        r.insert(r.begin(),j);
        auto p=side(r);
        for(int i:first){
            ++tried;
            if(plain(p,saved.at(i)))continue;
            ++extra;
            check(r.size()<=2);
            auto t=r;t.insert(t.begin(),i);
            if(at_root(t,0))continue;
            check(r.size()==1);
            restore(i,j,second,rest);
        }
    }
    cout<<"options "<<options.size()<<" tests "<<tried
        <<" additional "<<extra<<" restored "<<recovered<<endl;
}
}

int main(){
    induction();
    centre::test();
}
