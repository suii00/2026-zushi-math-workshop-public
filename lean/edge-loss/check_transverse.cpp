// Arbitrarily many internal vertices from distinct matching blocks.
#define CHECK_THREE_GAPS
#include "check_common_target.cpp"

namespace transverse {
using namespace common_target;
using Options=vector<Kids>;
Kids join(Kids x,const Kids& y){
    x.insert(x.end(),y.begin(),y.end());return x;
}

// h is an arm and there is a compulsory mate. Remove the arm
// with a minimal subset of the remaining children when possible.
Options reduce(const Kids& arms,const Options& loose){
    auto out=loose;
    for(int h:arms)if(loop({h})<0)for(auto r:loose){
        if(any_of(r.begin(),r.end(),[&](int j){return loop({h,j})>=0;}))continue;
        if(r.size()==2&&loop({h,r[0],r[1]})>=0)continue;
        r.insert(r.begin(),h);
        check(r.size()<=2);
        out.push_back(r);
    }
    return out;
}

// An unmatched target keeps at least one child.
Options nonempty(const Kids& arms,const Options& loose){
    Options out;
    for(auto r:loose)if(!r.empty())out.push_back(r);
    for(int h:arms)for(auto r:loose){
        if(!r.empty()&&loop({h})>=0)continue;
        if(r.size()==2&&(loop({h,r[0]})>=0||loop({h,r[1]})>=0))continue;
        r.insert(r.begin(),h);
        check(r.size()<=3);
        out.push_back(r);
    }
    return out;
}

Kids mates(Kids v){
    Kids f;
    for(int i:v){
        auto h=T[i];h.flag=0;h.decomp.clear();retain(f,h);
    }
    return f;
}

long long evaluated=0;
// Upper table for a nonleaf. Optional splits need no interaction
// with the parent. Each part is nonempty and has at most three children.
Table lift(int q,const Kids& r){
    ++evaluated;
    int k=r.size();check(1<=k&&k<=3);
    auto h=go(q,r,Branch,true);
    for(int m=1;m<(1<<k)-1;m++){
        Kids p,t;
        for(int i=0;i<k;i++)(m>>i&1?p:t).push_back(r[i]);
        int d=loop(p);
        if(d==none)continue;
        static map<pair<int,Kids>,Table> cache;
        auto key=make_pair(q,t);
        if(!cache.count(key))cache.emplace(key,go(q,t,Branch,true));
        plus_table(h,cache.at(key),d);
    }
    for(int& v:h.cells)v=v<-cutoff?none:min(v,cap);
    return h;
}

// The selected sets can only become weaker under retain(). A list
// already processed at that side can therefore be skipped for now.
struct Bank{
    Kids a,b,inner;
    long long checked=0;
    void generate(const Options& ia,const Options& ib,const Kids& ra,const Kids& rb){
        set<Kids> seen[2];
        for(int round=1;;round++){
            check(round<=40);
            auto olda=a,oldb=b;
            auto na=nonempty(oldb,ia);
            auto ma=reduce(oldb,ia),mb=reduce(join(olda,oldb),ib);
            auto put=[&](int q,const Kids& r){
                if(seen[q].insert(r).second)retain(q==A?a:b,lift(q,r));
            };
            for(auto& r:na)put(A,r);
            for(int j:ra)for(auto& r:ma)put(A,join({j},r));
            for(int j:rb)for(auto& r:mb)put(B,join({j},r));
            if(a!=olda||b!=oldb)continue;

            // Recheck every rule of the last round from the final
            // representatives, and keep the B results without the seeds.
            auto verify=[&](int q,const Kids& r){
                Table z=lift(q,r);
                auto& v=q==A?a:b;
                check(any_of(v.begin(),v.end(),[&](int i){return z.above(T[i]);}));
                if(q==B)retain(inner,z);
                ++checked;
            };
            for(auto& r:na)verify(A,r);
            for(int j:ra)for(auto& r:ma)verify(A,join({j},r));
            for(int j:rb)for(auto& r:mb)verify(B,join({j},r));
            cout<<"rounds "<<round<<" tables "<<a.size()<<" "<<b.size()
                <<" extended "<<inner.size()<<" inputs "<<evaluated<<" final "<<checked<<endl;
            return;
        }
    }
};

// With a restored arm group, there can be four children.
Virt back(int q,const Kids& r){
    if(q==B)return common_target::left(r);
    if(r.size()<4)return endpoint(q,r);
    check(r.size()==4);
    Virt z;
    for(int m=1;m<15;m++){
        Kids p,t;
        for(int j=0;j<4;j++)(m>>j&1?p:t).push_back(r[j]);
        int d=loop(p);
        if(d==none)continue;
        static map<Kids,Virt> cache;
        if(!cache.count(t))cache[t]=endpoint(A,t);
        auto& w=cache.at(t);
        plus_table(z.up,w.up,d);plus_table(z.down,w.down,d);
    }
    return z;
}

long long restores[2];
void restore(int q,int mate,const Virt& other,const Kids& h,const Options& loose){
    for(int i:h)for(auto g:loose){
        if(!g.empty()&&loop({i})>=0)continue;
        if(g.size()==2&&(loop({i,g[0]})>=0||loop({i,g[1]})>=0))continue;
        g.insert(g.begin(),i);
        if(loop(g)<0)continue;
        ++restores[q];
        g.insert(g.begin(),mate);
        check(plain(other,back(q,g)));
    }
}

void solve(){
    auto ia=extras(P[B]),ib=extras(collect({A,B}));
    auto ra=mates(collect({L,Y})),rb=mates(P[J]);
    Kids far;
    for(auto& r:ib)retain(far,side(r).up);
    Bank h;
    h.b=common_target::arm(far,ib);
    auto seeds=h.b;
    cout<<"far "<<far.size()<<" seeds "<<seeds.size()<<endl;
    h.generate(ia,ib,ra,rb);
    for(int i:seeds)check(any_of(h.b.begin(),h.b.end(),[&](int j){return T[i].above(T[j]);}));

    auto all=join(h.a,h.b);
    auto x=reduce(h.b,ia),y=reduce(all,ib),z=reduce(join(h.a,h.inner),ib);
    Ends a,b,c,d;
    for(int i:ra)for(auto& r:x)if(!r.empty())keep(a,endpoint(A,join({i},r)));
    for(int i:rb)for(auto& r:y){
        if(!r.empty())keep(b,endpoint(B,join({i},r)));
        keep(c,side(join({i},r)));
    }
    for(int i:rb)for(auto& r:z)keep(d,side(join({i},r)));
    cout<<"options "<<x.size()<<" "<<y.size()<<" "<<z.size()
        <<" centres "<<a.size()<<" "<<b.size()<<" "<<c.size()<<" "<<d.size()<<endl;

    for(auto& l:c)for(auto& r:d)check(plain(l,r));
    for(auto& l:a)for(auto& r:b)check(plain(l,r));
    int ca=0,cb=0;
    for(int i:ra){
        auto l=endpoint(A,{i});
        for(auto& r:b)if(!plain(l,r)){
            ++ca;restore(A,i,r,h.b,ia);
        }
    }
    for(int j:rb){
        auto r=endpoint(B,{j});
        for(auto& l:a)if(!plain(l,r)){
            ++cb;restore(B,j,l,all,ib);
        }
        for(int i:ra){
            auto l=endpoint(A,{i});
            if(!plain(l,r)){++cb;restore(B,j,l,all,ib);}
        }
    }
    cout<<"extra "<<ca<<" "<<cb<<" restores "<<restores[A]<<" "<<restores[B]<<endl;
}
}
#ifndef CHECK_ALTERNATE_GAPS
int main(){
    induction();
    transverse::solve();
}
#endif
