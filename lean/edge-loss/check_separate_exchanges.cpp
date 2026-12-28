// SeparateExchanges.md. Use the left exchange in play one only,
// and the right exchange in play two only.
#define CHECK_PIVOT_ARM_SWEEP
#include "check_pivot_arm_sweep.cpp"

namespace separate_exchanges {
using namespace pivot_arm_sweep;

struct Core {int p,q,val;};
vector<Core> actions(bool verbose=true){
    set<array<int,4>> used;
    map<pair<int,int>,int> best;
    auto walk=[&](auto&& self,int mask,int p,int q,int seen)->void{
        if(p<0||q<0)return;
        seen|=3^mask;
        if(!used.insert({mask,p,q,seen}).second)return;
        if(seen==3&&p&&q){
            int n=__builtin_popcount(mask);
            for(int i=0;i<=1;i++)for(int j=0;j<=1&&i+j<=n;j++){
                auto k=pair{p+i*W,q+j*W};
                int z=2*(i+j-n);
                if(!best.count(k)||z>best[k])best[k]=z;
            }
        }
        auto go=[&](int change,const string& a,const string& b){
            self(self,mask^change,code(words[p]+a),code(words[q]+b),seen);
        };
        for(int i:{1,2}){
            if(mask&i){
                go(i,"D","");go(i,"","D");
                go(i,"S","R");go(i,"R","S");
                string tag=mask==3?"R":"S";
                go(3,tag,"");go(3,"",tag);
            }else{
                go(i,"U","");go(i,"","U");
            }
        }
    };
    // Force the first jump p,x,y or q,x,y. Both centres have
    // visited a hole with the other centre occupied.
    walk(walk,2,code("S"),0,3);
    walk(walk,2,0,code("S"),3);
    vector<Core> out;
    for(auto [k,x]:best)out.push_back({k.first,k.second,x});
    if(verbose)cout<<"core "<<used.size()<<" scripts "<<out.size()<<endl;
    return out;
}
bool middle(const Table& a,const Table& b,const vector<Core>& v){
    for(auto x:v)for(auto y:v){
        int g=a.cells[D*x.p+y.p]+b.cells[D*x.q+y.q]+2*(x.val+y.val);
        if(g>=0)return true;
    }
    return false;
}

struct CheckPair:Pivot {
    static void award(Table& t,int play){
        t.decomp.clear();
        for(int i=0;i<D;i++)for(int j=0;j<D;j++){
            int& h=t.cells[i*D+j];
            if(h!=none&&(play?j:i)>=W)h=min(cap,h+2);
        }
    }
    Virt add_centre(const Virt& arm,int play,const Kids& t){
        check(arm.up.tag==A);
        auto direct=arm;
        award(direct.up,play);
        award(direct.down,play);
        auto z=make<true>(B,prepend(save(direct.up),t));
        if(t.empty())reroot(z,direct);

        // go() reverses the two plays in a child table.
        // open_at() and reroot() read them in their given order.
        auto reversed=arm.up;
        award(reversed,1-play);
        z.up=make<false>(B,prepend(save(reversed),t)).up;
        return z;
    }
    Ends half_bonus(const Ends& group,int play){
        Ends out;
        auto insert=[&](const Virt& a,const Kids& t){
            auto u=add_centre(a,play,t),v=add_centre(a,1-play,t);
            for(int i=0;i<D;i++)for(int j=0;j<D;j++){
                check(u.up.cells[i*D+j]==v.up.cells[j*D+i]);
                check(u.down.cells[i*D+j]==v.down.cells[j*D+i]);
            }
            keep(out,u);
        };
        for(auto& x:group)insert(x,{});
        for(int i:full(group))for(auto& t:ordinary[A])if(!t.empty())insert(blank(i),t);
        return out;
    }
    void verify(const Ends& left,const Ends& right){
        auto x=half_bonus(left,0),y=half_bonus(right,1);
        test_cut("separate",x,y);
    }
    void diamond(const Ends& left,const Ends& right){
        auto add=[&](const Ends& a){
            Ends out;
            for(int i:full(a))for(auto& t:ordinary[A])if(!t.empty())
                keep(out,make<true>(B,prepend(i,t)));
            return out;
        };
        auto l=add(left),r=add(right);
        auto le=bare_b(left),re=bare_b(right);
        test_cut("extra left",l,merge(r,re));
        test_cut("extra right",le,r);
        auto u=full(left),v=full(right);
        auto list=actions();
        int bad=0;
        for(int i:u)for(int j:v)bad+=!middle(T[i],T[j],list);
        cout<<"diamond "<<u.size()<<" "<<v.size()<<" bad "<<bad<<endl;
        check(!u.empty()&&!v.empty()&&!bad);
    }
    Ends bare_b(const Ends& arm){
        Ends out;
        for(auto& x:arm){
            auto h=x.up;h.decomp.clear();
            auto z=make<true>(B,{save(h)});
            reroot(z,x);
            keep(out,z);
        }
        return out;
    }
    void run(){
        auto l=seeds();
        init();
        solve(l);
        auto odd=bare_a(step(B,cyc(l)));
        auto a=merge(pair_step(B,wrap(complete[B])),pair_step(B,joint_a()));
        a=merge(a,closure(B,pair_step(B,bare_a(l))));
        cout<<"odd "<<odd.size()<<" other A "<<a.size()<<endl;
        diamond(odd,a);
        verify(odd,a);
    }
};
}

#ifndef CHECK_SEPARATE_EXCHANGES
int main(int argc,char** argv){
    if(argc==2&&string(argv[1])=="--diamond"){
        for(auto x:separate_exchanges::actions(false))
            cout<<x.p<<" "<<x.q<<" "<<x.val<<"\n";
        return 0;
    }
    check(argc==1);
    induction();
    separate_exchanges::CheckPair u;
    u.run();
}
#endif
