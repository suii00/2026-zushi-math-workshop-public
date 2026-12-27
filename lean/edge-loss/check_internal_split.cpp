// InternalSplit.md. Matched ab on the left. On the right take either
// a nonempty externally matched arm or a lone uncovered connector.
// Also handle ab followed by one externally matched connector.
#define CHECK_CONSECUTIVE_MATCHES
#include "check_consecutive_matches.cpp"

namespace internal_split {
using namespace consecutive_matches;

struct Internal: Pairs {
    // The extension of EndMatch, retaining the last child also at
    // index 3 of type A. Use joint witnesses for openings at index 0.
    Ends external(int q,const Kids& ids,const vector<const Ends*>& groups){
        for(auto& t:ordinary[q])for(int i:t)check(find(ids.begin(),ids.end(),i)==ids.end());
        Parts p(ordinary[q],ids);
        Ends out;
        for(int i=0;i<int(mate[q].size());i++){
            int m=mate[q][i];
            bool restore=i==0||(q==A&&set<int>{1,3,8,12,15,17,19,20,26,48}.count(i));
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

    void split(const Ends& arm){
        prepare();
        auto last=extend(B,bare);
        Ends right[2];
        right[A]=external(A,incoming(A,h),{&last,&coarse[B]});
        right[B]=external(B,incoming(B,h),{&last,&coarse[A],&coarse[B]});
        Ends y[2]={extend(B,right[A]),extend(B,right[B])};
        auto u=uncovered(),yu=extend(B,u);
        for(int q:{A,B}){
            auto l=extend(1-q,extend(q,arm));
            auto x=extend(B,l);
            for(int j:{A,B})pair_test("path "+name(q)+name(j),x,y[j],true);
            if(q==A){
                auto k=anchors;
                erase_if(k,[](int i){return T[i].gain()!=none;});
                auto left=extend(B,extend(A,extend(B,marked)));
                pair_test("path AU",join(B,k,left),yu,true);
            }else pair_test("path BU",x,yu,true);
            auto z=join(B,full(marked),l);
            for(int j:{A,B})pair_test("fork "+name(q)+name(j),z,right[j],j==B);
            pair_test("fork "+name(q)+"U",z,u,false);
        }
    }

    void tail(const Ends& arm){
        Ends l[2]={extend(A,arm),extend(B,arm)};
        auto u=extend(B,bare);
        for(string mode:{"path","fork"}){
            auto x=mode=="path"?extend(B,join(B,anchors,u)):join(B,full(marked),u);
            for(int j:{A,B}){
                auto c=external(j,full(x),{&x});
                for(int p:{A,B})if(j==B||p==B)
                    pair_test("tail "+mode+" "+name(p)+name(j),l[1-p],extend(p,c),false);
            }
        }
    }
};
}
#ifndef CHECK_INTERNAL_SPLIT
int main(int argc,char** argv){
    check(argc==2);
    string mode=argv[1];
    check(mode=="split"||mode=="tail");
    induction();
    internal_split::Internal v;
    auto arm=v.seeds();
    if(mode=="split")v.split(arm);
    else v.tail(arm);
}
#endif
