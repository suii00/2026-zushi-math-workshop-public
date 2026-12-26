// MarkedPath.md. Alternate sites are marked, with one extra
// marked neighbour of the endpoint. See also ConnectedPairs.md.
#define CHECK_CONNECTED_PAIRS
#include "check_adjacent_gaps.cpp"
namespace marked_path {
using Ends=vector<Virt>;
Table up(const Kids& x){
    Table a(B);
    int k=x.size();
    for(int m=0;m<(1<<k);m++){
        Kids p,r;
        for(int j=0;j<k;j++)(m>>j&1?p:r).push_back(x[j]);
        int g=p.empty()?0:loop(p);if(g==none)continue;
        auto b=go(B,r,Branch,true);
        for(int w:{0,W})for(int i=0;i<D;i++)b.cells[w*D+i]=b.cells[i*D+w]=none;
        plus_table(a,b,g);
    }
    return a;
}
Kids anchors(){
    Kids a=P[A];
    for(auto t:extras(P[B]))for(int i:P[L]){
        auto g=t;g.insert(g.begin(),i);
        retain(a,go(A,g,Branch,true));
    }
    return a;
}
Table only(const Kids& x){
    if(x.size()<=3)return up(x);
    check(x.size()==4);
    static map<Kids,Table> cache;
    Table t(B);
    for(int mask=1;mask<15;mask++){
        Kids a,b;for(int i=0;i<4;i++)(mask>>i&1?a:b).push_back(x[i]);
        int g=loop(a);if(g==none)continue;
        if(!cache.count(b))cache.emplace(b,up(b));
        plus_table(t,cache.at(b),g);
    }
    return t;
}
Virt allside(const Kids& x){
    if(x.size()<=3)return side(x);
    check(x.size()==4);
    static map<Kids,Virt> cache;
    Virt t;
    for(int mask=1;mask<15;mask++){
        Kids a,b;for(int i=0;i<4;i++)(mask>>i&1?a:b).push_back(x[i]);
        int g=loop(a);if(g==none)continue;
        if(!cache.count(b))cache.emplace(b,side(b));
        plus_table(t.up,cache.at(b).up,g);
        plus_table(t.down,cache.at(b).down,g);
    }
    return t;
}
// To use the third cut, restore the children of positions 3 and 4.
// In the exceptional case positions 2 and 3 retain only the
// specified child at 2 and the forward path. At position 1
// the full table already accounts for all its children.
void retry(const Virt& y,int h,int weak,const Kids (&f)[2],const Kids& a,
           const vector<Kids>& rest){
    check(find(f[0].begin(),f[0].end(),weak)!=f[0].end());
    int yi=save(y.up);
    int xi=save(side({h,yi}).up);
    auto other=side({xi});
    int seen=0,more=0,original=0;
    for(int j:f[1])for(auto r:rest){
        r.push_back(j);auto u=side(r);
        if(!u.up.above(T[weak]))continue;
        if(plain(y,side({h,save(u.up)})))continue;
        ++seen;check(r.size()==1);
        vector<Kids> sets=rest;
        for(int k:f[0])for(auto t:rest)if(!close_mark({k,0,false},t)){
            t.push_back(k);sets.push_back(t);
        }
        for(auto t:sets)for(int l:a){
            t.insert(t.begin(),l);auto v=allside(t);t.erase(t.begin());
            if(!v.up.above(T[j]))continue;
            if(plain(other,v)){++more;continue;}
            auto z=side({save(v.up)});
            check(plain(y,side({h,save(z.up)})));++original;
        }
    }
    cout<<"restored "<<seen<<" third cut "<<more<<" first cut "<<original<<endl;
}

void run(const Kids& a,const vector<Kids>& rest){
    Kids f[2];set<int> past[2];
    for(int round=0;round<32;round++){
        auto old=T.size();
        for(int u:{1,0}){
            vector<Kids> sets;
            if(u&&!round)sets=rest;
            for(int j:f[1-u])if(past[u].insert(j).second)for(auto t:rest)if(!u||!close_mark({j,0,false},t)){
                t.push_back(j);sets.push_back(t);
            }
            for(auto t:sets){
                if(!u)retain(f[u],up(t));
                else for(int h:a){t.insert(t.begin(),h);retain(f[u],only(t));t.erase(t.begin());}
            }
        }
        cout<<"round "<<round<<" f "<<f[0].size()<<" "<<f[1].size()<<endl;
        if(old==T.size())break;
        check(round<31);
    }

    // Recheck coverage of every final production with frozen families.
    Ends first;
    auto covered=[&](int u,const Table& z){
        return any_of(f[u].begin(),f[u].end(),[&](int i){return z.above(T[i]);});
    };
    vector<Kids> full=rest;
    for(int j:f[0])for(auto t:rest)if(!close_mark({j,0,false},t)){
        t.push_back(j);full.push_back(t);
    }
    for(auto r:rest)for(int i:r)
        check(find(f[0].begin(),f[0].end(),i)==f[0].end());
    for(auto t:full)for(int h:a){
        t.insert(t.begin(),h);auto x=allside(t);t.erase(t.begin());
        check(covered(1,x.up));
        if(t.empty()||find(f[0].begin(),f[0].end(),t.back())==f[0].end())
            keep(first,x);
    }
    for(int j:f[1])for(auto t:rest){
        t.push_back(j);check(covered(0,side(t).up));
    }

    // Position 2 always keeps one child apart from the mark.
    vector<Kids> lists;
    for(auto& t:rest)if(!t.empty())lists.push_back(t);
    for(int j:f[0])for(auto t:rest){
        if(!t.empty()&&loop({j})>=0)continue;
        if(t.size()==2&&(loop({j,t[0]})>=0||loop({j,t[1]})>=0))continue;
        t.push_back(j);lists.push_back(t);
    }
    cout<<"anchors "<<a.size()<<" loose "<<rest.size()<<" odd lists "<<full.size()
        <<" first "<<first.size()<<" second lists "<<lists.size()<<endl;
    int retried=0;
    for(auto t:lists)for(int h:a){
        t.insert(t.begin(),h);auto x=allside(t);t.erase(t.begin());
        for(auto& y:first)if(!plain(x,y)){
            check(t.size()==1);
            retry(y,h,t[0],f,a,rest);
            ++retried;
        }
    }
    cout<<"second trials "<<lists.size()*a.size()<<" retried "<<retried<<endl;
}
}
int main(){
    induction();
    marked_path::run(marked_path::anchors(),extras(collect({A,B})));
}
