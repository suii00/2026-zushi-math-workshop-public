// SeparatedSpokes.md. Arms may now have up to two internal vertices.
// Compile with C++20. This program uses no graph or size bound.
#define CHECK_THREE_PLUS_ONE
#include "check_three_plus_one.cpp"

namespace separated_spokes {
using namespace three_plus_one;
using outer_join::outside;

Kids cat(Kids v,const Kids& w){
    v.insert(v.end(),w.begin(),w.end());
    return v;
}

struct Hub:Three {
    int spare;
    Hub(){
        // Temporarily borrow one occupied neighbour of the centre.
        // It is restored in each play. It has no score or charge here.
        Table t(A);
        for(int i:{0,code("SR")})for(int j:{0,code("SR")})
            t.cells[i*D+j]=0;
        spare=save(t);
    }
    bool closes(Kids x){
        if(loop(x)>=0)return true;
        if(x.size()>2)return false;
        x.push_back(spare);
        return loop(x)>=0;
    }
    // Check every multiset of three having no reducible singleton
    // or pair. Every such triple must itself be reducible.
    Lists residual(const Kids& ids){
        Lists z={{}};
        Kids weak;
        int tries=0,fail=0;
        for(int i:ids)if(!closes({i})){
            weak.push_back(i);
            z.push_back({i});
        }
        for(int i:weak)for(int j:weak)if(i<=j&&!closes({i,j})){
            z.push_back({i,j});
            for(int k:weak)if(j<=k&&!closes({j,k})&&!closes({i,k})){
                ++tries;
                fail+=!closes({i,j,k});
            }
        }
        cout<<"residual "<<ids.size()<<" weak "<<weak.size()<<" kept "<<z.size()
            <<" triples "<<tries<<" failed "<<fail<<endl;
        check(!fail);
        return z;
    }


    // An exposed p has no other ordinary child. The designation on y
    // is a matched ordinary A with no suppressed outgoing arrow.
    Ends exposed(){
        Ends distal;
        for(int i:P[A])if(T[i].gain()==none)
            for(auto& t:ordinary[B])keep(distal,side(prepend(i,t)));
        return bare_a(extend(B,distal));
    }

    // When moving a cut, we must recover the side with an opening.
    // Attach every joint representative to one full representative,
    // keeping track of its actual colour.
    map<int,Ends> groups;
    void assign(const Arms& labels,const Kids& ids){
        groups.clear();
        for(int p:{A,B})for(auto& v:labels[p]){
            auto it=find_if(ids.begin(),ids.end(),
                [&](int i){return T[i].tag==p&&v.up.above(T[i]);});
            check(it!=ids.end());
            groups[*it].push_back(v);
        }
        for(int i:ids)check(groups.count(i));
    }
    int recuts,trials;
    void recut(const Ends& first,const Kids& x){
        check(x.size()>=2&&x.size()<=4&&first.front().up.tag==A);
        auto c=with_mate(B,x);
        for(auto& z:first)if(!plain(z,c)){
            ++recuts;
            bool ok=false;
            int old=save(z.up);
            // Only the two reserved regular arms may become the new cut.
            for(int j:{0,1}){
                ++trials;
                auto t=x;
                t[j]=old;
                auto d=with_mate(B,t);
                bool same=T[x[j]].tag==B;
                if(same)d=outside(d);
                auto& y=groups.at(x[j]);
                if(all_of(y.begin(),y.end(),[&](auto& w){
                    return plain(d,same?outside(w):w);
                })){
                    ok=true;
                    break;
                }
            }
            check(ok);
        }
    }

    // Without an external mate reserve two children besides the cut.
    // With an external mate reserve it and one further child instead.
    // A bit in parts[x] certifies one mate against every cut arm.
    void match(int q,const Ends& first,const Kids& second,const Kids& third,
               const Lists& loose,bool allow_recut=false){
        using Bits=unsigned long long;
        bool ext=third.empty();
        check(!first.empty()&&!second.empty());
        auto mates=ext?mate[q]:Kids{-1};
        check(!mates.empty()&&mates.size()<64);
        Bits all=(1ULL<<mates.size())-1;
        bool same=q==first.front().up.tag;
        vector<Context> tests;
        for(auto& x:first){
            check(x.up.tag==first.front().up.tag&&q+x.up.tag>0);
            tests.emplace_back(same?outside(x):x);
        }
        map<Kids,Bits> parts;
        int count[5]={},misses[3]={};
        recuts=trials=0;
        auto check_list=[&](const Kids& x,int k){
            Bits ok=0;
            int n=int(x.size());
            for(int m=1;m<(1<<n)&&ok!=all;m++){
                Kids p,t;
                for(int i=0;i<n;i++)(m>>i&1?p:t).push_back(x[i]);
                if(p.size()>3)continue;
                // Borrow only if the cut and another neighbour remain.
                if((ext||!t.empty())?closes(p):loop(p)>=0)ok|=parts.at(t);
            }
            if(ok!=all){
                check(n+ext<=4);
                for(int j=0;j<int(mates.size());j++)if(!(ok>>j&1)){
                    ++count[n];
                    auto t=ext?prepend(mates[j],x):x;
                    auto c=with_mate(q,t);
                    if(same)c=outside(c);
                    if(all_of(tests.begin(),tests.end(),[&](auto& v){return v.ok(c);}))
                        ok|=1ULL<<j;
                    else ++misses[k];
                }
            }
            if(k<2)parts.emplace(x,ok);
            else if(ok!=all){
                check(allow_recut&&!ext&&q==B);
                recut(first,x);
            }
        };
        for(auto& t:loose)check_list(t,0);
        if(ext){
            for(int i:second)for(auto& t:loose)check_list(prepend(i,t),2);
        }else{
            for(auto& ids:{second,third})for(int i:ids)for(auto& t:loose)
                check_list(prepend(i,t),1);
            for(int i:second)for(int j:third)for(auto& t:loose)
                check_list(prepend(i,prepend(j,t)),2);
        }
        cout<<"centre "<<name(q)<<" first "<<first.size()<<" mates "<<mates.size()
            <<" lists "<<loose.size()<<" inputs "
            <<second.size()*(ext?1:third.size())*loose.size()*mates.size()<<" projected";
        for(int v:count)cout<<" "<<v;
        cout<<" misses";
        for(int v:misses)cout<<" "<<v;
        cout<<" recuts "<<recuts<<" trials "<<trials<<endl;
    }

    void run(){
        auto blank=extend(B,bare),base=seeds();
        auto weak=full(blank);
        auto e=outside_pair(base);
        Arms regular,hero;
        regular[B]=base;
        regular[A]=exposed();
        cout<<"uncovered "<<regular[A].size()<<" blank "<<weak.size()<<endl;
        for(int p:{A,B}){
            auto ee=outer(p,e);
            auto m=extend(p,extend(1-p,base));
            for(auto* arm:{&e[p],&ee,&m})
                regular[p]=unite(p,regular[p],*arm);
            hero[p]=inner(p,e);
            if(p==B)hero[p]=unite(B,unite(B,hero[p],extend(B,base)),m);
            cout<<"regular "<<name(p)<<" "<<regular[p].size()<<" EE "<<ee.size()
                <<" M "<<m.size()<<" first "<<hero[p].size()<<endl;
        }
        for(int q:{A,B}){
            auto ids=full(regular[B]);
            if(q==B){
                ids=cat(full(regular[A]),ids);
                assign(regular,ids);
            }
            auto loose=residual(cat(q==A?P[B]:collect({A,B}),ids));
            for(int p:{A,B})if(q+p>0){
                match(q,regular[p],ids,{},loose);
                if(q==A)match(q,regular[p],weak,{},loose);
            }
            match(q,hero[1-q],ids,ids,loose);
            if(q==A)match(q,hero[B],ids,weak,loose);
            else match(q,extend(A,blank),ids,ids,loose,true);
        }
    }
};
}

#ifndef CHECK_SEPARATED_SPOKES
int main(){
    induction();
    separated_spokes::Hub v;
    v.run();
}
#endif
