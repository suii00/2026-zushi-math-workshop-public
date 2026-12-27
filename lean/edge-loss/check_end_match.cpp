// EndMatch.md. Two adjacent exceptional pairs and one distant pair.
// The last two connectors form a matching edge. All earlier covered
// connectors are matched to separate vertices outside the arm.
#define CHECK_LONG_JOIN
#include "check_long_join.cpp"

namespace end_match {
using namespace long_join;
struct CheckEnd: Chain {
    // Refine a connector whose mate is external. The input arms are
    // represented by ids for full tables and by groups for joint ones.
    Ends connector(int q,const Kids& ids,const vector<const Ends*>& groups){
        for(auto& t:ordinary[q])for(int i:t)check(find(ids.begin(),ids.end(),i)==ids.end());
        Parts p(ordinary[q],ids);
        Ends out;
        for(int i=0;i<int(mate[q].size());i++){
            int m=mate[q][i];
            bool restore=i==0||(q==A&&set<int>{1,8,12,15,17,19,20,26,48}.count(i));
            if(i==0)for(auto* group:groups)for(auto& y:*group){
                auto z=endpoint(q,{m,save(y.up)});
                reroot(z,y,m);
                keep(out,z);
            }
            auto add=[&](const Kids& t){
                if(i==0&&t.size()==1&&find(ids.begin(),ids.end(),t[0])!=ids.end())return;
                keep(out,with_mate(q,prepend(m,t)));
            };
            for(auto& t:p.kept)if(!restore||!t.empty())add(t);
            if(restore)for(auto& t:p.restored)add(t);
        }
        cout<<"external "<<name(q)<<" sides "<<out.size()<<endl;
        return out;
    }
    void run(){
        prepare();
        auto arm=extend(B,bare);
        auto previous_a=connector(A,incoming(A,h),{&arm,&coarse[B]});
        auto previous_b=connector(B,incoming(B,h),{&arm,&coarse[B],&coarse[A]});
        auto ba=extend(A,coarse[B]);
        auto ab=extend(B,previous_a);
        auto bb=extend(B,previous_b);
        for(string mode:{"path","fork"}){
            auto x=mode=="path"?extend(B,join(B,anchors,arm)):join(B,full(marked),arm);
            auto a=extend(A,x);
            pair_test(mode+" BAB",ba,extend(B,x),false);
            pair_test(mode+" ABA",ab,a,false);
            pair_test(mode+" BBA",bb,a,false);
        }
    }
};
}
#ifndef CHECK_END_MATCH
int main(){
    induction();
    end_match::CheckEnd v;
    v.run();
}
#endif
