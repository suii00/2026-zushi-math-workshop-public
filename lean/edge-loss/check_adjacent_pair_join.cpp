// AdjacentPairJoin.md. Two of the three exceptional pairs are
// adjacent. The path to the last pair has arbitrary length >= 3.
#define CHECK_LONG_JOIN
#include "check_long_join.cpp"

namespace adjacent_pair_join {
using namespace long_join;
using outer_join::Side;
using outer_join::outside;

// Move the cut from c-d to d-x. Unlike OuterJoin.md, d can be in
// the target. Recompute all d inputs before using representatives.
void recut(Side& d,const Ends& left,const Ends& arm,bool same){
    int moved=0,recovered=0,fail=0;
    vector<Context> ctx;
    for(auto& x:left)ctx.emplace_back(same?outside(x):x);
    auto test=[&](const Kids& g,int m){
        auto t=prepend(m,g);
        auto h=with_mate(d.q,t);
        if(same)h=outside(h);
        for(int k=0;k<int(left.size());k++)if(!ctx[k].ok(h)){
            ++moved;
            check(!g.empty()&&find(d.inputs.ids.begin(),d.inputs.ids.end(),g[0])!=d.inputs.ids.end());
            int arm_index=t[1];
            t[1]=save(left[k].up);
            auto z=with_mate(d.q,t);
            if(d.q==B)z=outside(z);
            int n=0;
            for(auto& y:arm)if(y.up.above(T[arm_index])){
                ++n;
                if(!plain(d.q==B?outside(y):y,z))++fail;
            }
            check(n);recovered+=n;
            t[1]=arm_index;
        }
    };
    for(auto& t:d.inputs.kept)for(int m:d.mates)
        if(!t.empty()||same||find(d.retry.begin(),d.retry.end(),m)==d.retry.end())test(t,m);
    if(!same)for(auto& t:d.inputs.restored)for(int m:d.retry)test(t,m);
    cout<<"recut "<<moved<<" recovered "<<recovered<<" failures "<<fail<<endl;
    check(moved&&recovered&&!fail);
}

struct Run: Chain {
    void run(const string& shape){
        prepare();
        auto u=extend(B,bare);
        Ends x;
        if(shape=="path")x=extend(B,join(B,anchors,u));
        else {check(shape=="fork");x=join(B,full(marked),u);}
        cout<<shape<<" x "<<x.size()<<" full "<<full(x).size()<<endl;
        Ends longer[2];
        for(int i:{A,B}){
            Side d(i,ordinary[i],x);
            for(int j:{A,B})if(i==B||j==B){
                bool same=i==j;
                auto label=name(j)+name(i);
                int bad=count_bad(coarse[j],d.all,same);
                cout<<"cut "<<label<<" initial "<<coarse[j].size()<<" "<<d.all.size()<<" misses "<<bad<<endl;
                if(!bad)continue;
                if(longer[j].empty())longer[j]=refined(j,Parts(ordinary[j],incoming(j,active)),true);
                auto& l=longer[j];
                auto r=same?d.all:d.refine(l);
                bad=count_bad(l,r,same);
                cout<<"cut "<<label<<" refined "<<l.size()<<" "<<r.size()<<" misses "<<bad<<endl;
                if(bad)recut(d,l,x,same);
            }
        }
    }
};
}
#ifndef CHECK_ADJACENT_PAIR_JOIN
int main(int argc,char** argv){
    check(argc==2);
    induction();
    adjacent_pair_join::Run v;
    v.run(argv[1]);
}
#endif
