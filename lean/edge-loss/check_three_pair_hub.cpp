// ThreePairHub.md. The first arm is designated at its distal end,
// the second at its near end. The third arm has no designation.
#define CHECK_THREE_PAIR_HUB
#include "check_three_gaps.cpp"

namespace three_pair_hub {
using namespace common_target;

// One arm, with an anchor on u and an unmarked child v. Keep at
// least one further child alongside the anchor when closing groups.
Kids second_arm(const Kids& anchors,const Kids& ends,const vector<Kids>& rest){
    vector<Kids> sets;
    for(auto& t:rest)if(!t.empty())sets.push_back(t);
    int counts[3]={};
    for(int i:ends)for(auto t:rest){
        if(!t.empty()&&loop({i})>=0)continue;
        if(t.size()==2&&(loop({i,t[0]})>=0||loop({i,t[1]})>=0))continue;
        ++counts[t.size()];
        t.insert(t.begin(),i);
        sets.push_back(t);
    }
    Kids arm;
    for(auto& t:sets)for(int i:anchors){
        auto s=t;s.insert(s.begin(),i);
        retain(arm,left(s).up);
    }
    cout<<"second arm "<<counts[0]<<" "<<counts[1]<<" "<<counts[2]
        <<" lists "<<sets.size()<<" representatives "<<arm.size()<<endl;
    return arm;
}

// One side of the edge from the centre to the first arm. Its reservation
// is permitted precisely when the centre is in the independent set.
Virt centre(int q,const Kids& x){
    if(x.size()<=3)return q==A?endpoint(A,x):side(x);
    check(x.size()==4);
    Virt z;z.up.tag=z.down.tag=q;
    for(int m=1;m<15;m++){
        Kids p,t;
        for(int i=0;i<4;i++)(m>>i&1?p:t).push_back(x[i]);
        int d=loop(p);if(d==none)continue;
        static map<Kids,Virt> cache[2];
        auto& c=cache[q];
        if(!c.count(t))c[t]=centre(q,t);
        auto& w=c.at(t);
        plus_table(z.up,w.up,d);
        plus_table(z.down,w.down,d);
    }
    return z;
}

// A bit is set if this list works with that particular mate, for
// every first arm. It is sufficient to find one successful reduction.
using Bits=unsigned long long;
void matched(int q,const Ends& first,const Kids& second,const Kids& third,
             const vector<Kids>& loose){
    Kids mates=three_gaps::required(q==A?collect({L,Y}):P[J]);
    check(!mates.empty()&&mates.size()<64);
    Bits all=(1ULL<<mates.size())-1;
    vector<Context> tests;
    for(auto& x:first)tests.emplace_back(x);
    map<Kids,Bits> parts;
    int count[5]={},misses[3]={};
    auto check_list=[&](const Kids& x,int k){
        Bits ok=0;
        int n=int(x.size());
        for(int m=1;m<(1<<n)&&ok!=all;m++){
            Kids p,t;
            for(int i=0;i<n;i++)(m>>i&1?p:t).push_back(x[i]);
            if(p.size()<=3&&loop(p)>=0)ok|=parts.at(t);
        }
        if(ok!=all){
            check(n<=3);
            for(int j=0;j<int(mates.size());j++)if(!(ok>>j&1)){
                ++count[n];
                auto t=x;t.insert(t.begin(),mates[j]);
                auto c=centre(q,t);
                if(all_of(tests.begin(),tests.end(),[&](auto& v){return v.ok(c);}))ok|=1ULL<<j;
                else ++misses[k];
            }
        }
        if(k<2)parts.emplace(x,ok);
        else check(ok==all);
    };
    // All nonempty subsets of a loose list have negative loop gain.
    for(auto& t:loose)check_list(t,0);
    for(auto list:{second,third})for(int i:list)for(auto t:loose){
        t.insert(t.begin(),i);check_list(t,1);
    }
    for(int i:second)for(int j:third)for(auto t:loose){
        t.insert(t.begin(),{i,j});check_list(t,2);
    }
    cout<<"centre "<<name(q)<<" first "<<first.size()<<" mates "<<mates.size()
        <<" lists "<<loose.size()<<" inputs "<<second.size()*third.size()*loose.size()*mates.size()
        <<" projected";
    for(int v:count)cout<<" "<<v;
    cout<<" misses";
    for(int v:misses)cout<<" "<<v;
    cout<<endl;
}

void run(){
    auto rest=extras(collect({A,B}));
    Kids anchors=P[A];
    for(auto t:extras(P[B]))for(int i:P[L]){
        auto s=t;s.insert(s.begin(),i);retain(anchors,go(A,s,Branch,true));
    }
    Kids ends;
    Ends far;
    for(auto& t:rest){
        retain(ends,side(t).up);
        for(int i:anchors){
            auto s=t;s.insert(s.begin(),i);keep(far,side(s));
        }
    }
    auto third=common_target::arm(ends,rest);
    cout<<"anchors "<<anchors.size()<<" far "<<far.size()<<" other "<<ends.size()
        <<" third "<<third.size()<<endl;
    auto second=second_arm(anchors,ends,rest);
    for(int q:{A,B}){
        auto first=three_gaps::arms(far,rest,q==A);
        if(q==A){
            Ends bare;
            for(int i:second)for(int j:third)keep(bare,endpoint(A,{i,j}));
            for(auto& x:first)for(auto& c:bare)check(plain(x,c));
            cout<<"isolated raw "<<second.size()*third.size()<<" sides "<<bare.size()<<endl;
        }
        matched(q,first,second,third,q==A?extras(P[B]):rest);
    }
}
}
#ifndef CHECK_SEVEN_PATH
int main(){
    induction();
    three_pair_hub::run();
}
#endif
