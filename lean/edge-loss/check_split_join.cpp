// SplitJoin.md. The two connectors are on opposite sides of xy.
// A and B have external mates. U is an uncovered target.
#define CHECK_OUTER_JOIN
#include "check_outer_join.cpp"

namespace split_join {
using namespace matched_join;
using outer_join::count_bad;

void pair_test(const string& label,const Ends& first,const Ends& second,bool same){
    check(!first.empty()&&!second.empty());
    int miss=count_bad(first,second,same);
    cout<<"test "<<label<<" sides "<<first.size()<<" "<<second.size()
        <<" pairs "<<first.size()*second.size()<<" misses "<<miss<<endl;
    check(!miss);
}

struct Test: Check {
    Kids mate[2]={three_gaps::required(collect({L,Y})),three_gaps::required(P[J])};

    // The arm at an uncovered connector has a designated nonleaf
    // at its far endpoint. The connector has no other children.
    Ends uncovered(){
        Ends nonleaf,out;
        for(int i:anchors)if(T[i].gain()==none)
            for(auto& t:ordinary[B])keep(nonleaf,side(prepend(i,t)));
        auto arm=extend(B,nonleaf);
        for(auto& y:arm){
            auto u=endpoint(A,{save(y.up)});
            reroot(u,y);
            keep(out,u);
        }
        cout<<"nonleaf "<<nonleaf.size()<<" arms "<<arm.size()
            <<" uncovered "<<out.size()<<endl;
        return out;
    }

    // Cut xy. Both ends are outside the target.
    void path(){
        auto arm=extend(B,bare);
        auto a=extend(B,join(A,mate[A],arm));
        auto b=extend(B,join(B,mate[B],arm));
        auto u=extend(B,uncovered());
        pair_test("AA",a,a,true);
        pair_test("AB",a,b,true);
        pair_test("BB",b,b,true);
        pair_test("BU",b,u,true);
    }
    // Here the extra designation on the A side is at the endpoint
    // nearer the connector. Keep the other endpoint as an arm.
    void near(){
        auto arm=join(B,anchors,bare);
        auto a=extend(B,join(A,mate[A],arm));
        pair_test("AU",a,extend(B,uncovered()),true);
    }

    // Cut xd. Use the weaker lists that permit the entire incoming
    // arm to close at a matched connector. The child y is designated.
    void fork(){
        auto arm=extend(B,bare);
        outer_join::Side a(A,ordinary[A],arm),b(B,ordinary[B],arm);
        auto u=uncovered();
        const Ends* group[]={&a.all,&b.all,&u};
        const string labels="ABU";
        auto y=full(marked);
        for(int i=0;i<3;i++){
            auto x=join(B,y,*group[i]);
            for(int j=i;j<3;j++){
                string label={labels[i],labels[j]};
                pair_test(label,x,*group[j],j==B);
            }
        }
    }
};
}
#ifndef CHECK_SPLIT_JOIN
int main(int argc,char** argv){
    check(argc==2);
    string mode=argv[1];
    induction();
    split_join::Test v;
    if(mode=="path")v.path();
    else if(mode=="near")v.near();
    else if(mode=="fork")v.fork();
    else check(false);
}
#endif
