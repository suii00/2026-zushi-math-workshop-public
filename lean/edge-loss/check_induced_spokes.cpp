// InducedSpokes.md. Keep two proximal designations
// and one blank arm. Extra arms have proximal designations.
#define CHECK_SPLIT_JOIN
#include "check_split_join.cpp"

namespace induced_spokes {
using namespace split_join;

struct Hub:Test {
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
    // or pair. In fact no such multiset occurs in the final checks.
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

    // As in ThreePairHub, a bit certifies success with this mate
    // against all first arms. Try all reductions of a list, storing
    // the set of successful mates for use on longer lists.
    void matched(int q,const Ends& first,const Kids& second,const Kids& third,
                 const Lists& loose){
        using Bits=unsigned long long;
        auto& mates=mate[q];
        check(!mates.empty()&&mates.size()<64);
        Bits all=(1ULL<<mates.size())-1;
        vector<Context> tests;
        for(auto& x:first)tests.emplace_back(x);
        map<Kids,Bits> parts;
        int count[4]={},misses[3]={};
        auto check_list=[&](const Kids& x,int k){
            Bits ok=0;
            int n=int(x.size());
            for(int m=1;m<(1<<n)&&ok!=all;m++){
                Kids p,t;
                for(int i=0;i<n;i++)(m>>i&1?p:t).push_back(x[i]);
                if(p.size()<=3&&closes(p))ok|=parts.at(t);
            }
            if(ok!=all){
                check(n<=3);
                for(int j=0;j<int(mates.size());j++)if(!(ok>>j&1)){
                    ++count[n];
                    auto c=three_pair_hub::centre(q,prepend(mates[j],x));
                    if(all_of(tests.begin(),tests.end(),[&](auto& v){return v.ok(c);}))
                        ok|=1ULL<<j;
                    else ++misses[k];
                }
            }
            if(k<2)parts.emplace(x,ok);
            else check(ok==all);
        };
        for(auto& t:loose)check_list(t,0);
        for(auto list:{second,third})for(int i:list)for(auto& t:loose)
            check_list(prepend(i,t),1);
        for(int i:second)for(int j:third)for(auto& t:loose)
            check_list(prepend(i,prepend(j,t)),2);
        cout<<"centre "<<name(q)<<" first "<<first.size()<<" mates "<<mates.size()
            <<" lists "<<loose.size()<<" inputs "<<second.size()*third.size()*loose.size()*mates.size()
            <<" projected";
        for(int v:count)cout<<" "<<v;
        cout<<" misses";
        for(int v:misses)cout<<" "<<v;
        cout<<endl;
    }

    // For an isolated centre an arm may become the new cut.
    // Assign every joint representative to one full representative.
    void isolated(const Ends& near,const Kids& ids,const Kids& blank){
        map<int,Ends> witnesses;
        for(auto& y:near){
            auto it=find_if(ids.begin(),ids.end(),[&](int i){return y.up.above(T[i]);});
            check(it!=ids.end());
            witnesses[*it].push_back(y);
        }
        Kids weak;
        int need_spare=0;
        for(int i:ids){
            check(witnesses.count(i));
            if(!closes({i})){
                weak.push_back(i);
                need_spare+=loop({i,i})<0&&closes({i,i});
            }
        }
        Ends one;
        for(int i:ids)for(int j:blank)keep(one,endpoint(A,{i,j}));
        pair_test("isolated two",near,one,false);

        // All three remaining proximal arms resist individual closure.
        // If the first cut fails, select another arm and restore all
        // joint representatives of its chosen full representative.
        long long tried=0;
        int moved=0,failed=0;
        auto change=[&](int cut,int i,int j,int b){
            auto h=endpoint(A,{i,j,b});
            auto& group=witnesses.at(cut);
            return all_of(group.begin(),group.end(),[&](auto& v){return plain(v,h);});
        };
        for(int j:weak)for(int k:weak)if(j<=k)for(int b:blank){
            auto h=endpoint(A,{j,k,b});
            for(int i:weak)for(auto& x:witnesses.at(i)){
                ++tried;
                if(plain(x,h))continue;
                ++moved;
                if(!change(j,i,k,b)&&!change(k,i,j,b))++failed;
            }
        }
        cout<<"isolated three tried "<<tried<<" moved "<<moved
            <<" failed "<<failed<<" spare on equal pairs "<<need_spare<<endl;
        check(!failed);
    }

    void run(){
        auto near=join(B,anchors,bare);
        auto second=full(near),third=full(extend(B,bare));
        cout<<"near "<<second.size()<<" blank "<<third.size()<<endl;
        check(!near.empty()&&!second.empty()&&!third.empty());
        auto r=residual(second);
        for(auto& t:r)check(t.size()<=2);
        isolated(near,second,third);
        for(int q:{A,B}){
            Kids ids=q==A?P[B]:collect({A,B});
            ids.insert(ids.end(),second.begin(),second.end());
            auto first=near;
            if(q==B)for(auto& v:first)v=outer_join::outside(v);
            matched(q,first,second,third,residual(ids));
        }
    }
};
}

int main(){
    induction();
    induced_spokes::Hub v;
    v.run();
}
