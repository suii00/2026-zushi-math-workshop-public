// MatchedJoin.md. A matched edge joins two or three arms.
// Use the ordinary induction and allow an opening through the next arm.
#define CHECK_SEVEN_PATH
#include "check_three_pair_hub.cpp"

namespace matched_join {
using namespace common_target;
using Lists=vector<Kids>;

Kids prepend(int i,Kids t){
    t.insert(t.begin(),i);return t;
}
Kids full(const Ends& group){
    Kids out;
    for(auto& v:group)retain(out,v.up);
    return out;
}

// In the tree p-x-y, start on the y side. Relative to that opening,
// x has parent y, child 0 is p, and the optional child 1 is fixed.
// The (0,0) entry must remain an opening with x alone vacant.
void reroot(Virt& out,const Virt& y,int fixed=-1){
    int q=out.up.tag,t=role(q,0);
    int k=fixed<0?1:2;
    vector<Record> local;
    for(auto& r:scripts(k,Branch)[t]){
        if(r.top>=W&&role(y.up.tag,0)==t)continue;
        if(k==2&&r.child[1]>=W&&role(T[fixed].tag,0)==t)continue;
        local.push_back(r);
    }
    for(auto& r:local)for(auto& s:local){
        int i=r.child[0]*D+s.child[0];
        if(i==0)continue;
        int d=y.down.cells[r.top*D+s.top];
        if(d==none)continue;
        if(k==2){
            int e=T[fixed].cells[r.child[1]*D+s.child[1]];
            if(e==none)continue;
            d+=e;
        }
        int& v=out.down.cells[i];
        v=max(v,d+2*(r.value+s.value)-charge(q));
    }
    // Alternatively put the hole at p and jump y,x,p. Both x and y
    // are now vacant, and p and the entire far side are full again.
    if(y.down.cells[0]!=none){
        auto b=open_at(q,k==1?Kids{}:Kids{fixed});
        b.cells[0]=none;
        plus_table(out.down,b,y.down.cells[0]);
    }
}

struct Check {
    Lists ordinary[2]={extras(P[B]),extras(collect({A,B}))};
    Kids anchors=P[A];
    Ends marked,bare;
    Check(){
        for(auto& t:ordinary[A])for(int i:P[L])
            retain(anchors,go(A,prepend(i,t),Branch,true));
        for(auto& t:ordinary[B])keep(bare,side(t));
        for(int a:anchors)for(auto& t:ordinary[B])
            keep(marked,side(prepend(a,t)));
        cout<<"ordinary "<<ordinary[A].size()<<" "<<ordinary[B].size()
            <<" anchors "<<anchors.size()<<" marked "<<marked.size()
            <<" unmarked "<<bare.size()<<endl;
    }

    // Add one vertex. Keep the option to start through the previous
    // arm whenever there are no remaining ordinary children.
    Ends extend(int q,const Ends& arm){
        Ends out;
        for(auto& y:arm){
            auto z=endpoint(q,{save(y.up)});
            reroot(z,y);
            keep(out,z);
        }
        for(int i:full(arm))for(auto& t:ordinary[q])if(!t.empty())
            keep(out,endpoint(q,prepend(i,t)));
        return out;
    }

    // One compulsory child m. There is also an arm, possibly with
    // ordinary children. Always keep at least one child besides m.
    Ends join(int q,const Kids& required,const Ends& arm){
        Ends out;
        auto ids=full(arm);
        Lists sets;
        for(auto& t:ordinary[q])if(!t.empty())sets.push_back(t);
        for(int i:ids)for(auto& t:ordinary[q])if(!t.empty()){
            if(loop({i})>=0)continue;
            if(t.size()==2&&(loop({i,t[0]})>=0||loop({i,t[1]})>=0))continue;
            sets.push_back(prepend(i,t));
        }
        for(auto& y:arm){
            int i=save(y.up);
            for(int m:required){
                auto z=endpoint(q,{m,i});
                reroot(z,y,m);
                keep(out,z);
            }
        }
        for(auto& t:sets)for(int m:required){
            auto g=prepend(m,t);
            keep(out,q==A?three_pair_hub::centre(A,g):left(g));
        }
        cout<<"join "<<name(q)<<" required "<<required.size()<<" arm "
            <<arm.size()<<" full "<<ids.size()<<" other lists "<<sets.size()
            <<" representatives "<<out.size()<<endl;
        return out;
    }

    void combine(int q,const Ends& c,const Ends& d){
        long long misses=0;
        for(auto& a:c)for(auto& b:d)misses+=!plain(a,b);
        cout<<"cut "<<name(q)<<" "<<c.size()<<" "<<d.size()
            <<" pairs "<<c.size()*d.size()<<" misses "<<misses<<endl;
        check(!misses);
    }
    void run(const string& shape){
        auto marked_arm=extend(B,marked),other_arm=extend(B,bare);
        cout<<shape<<" arms "<<marked_arm.size()<<" "<<other_arm.size()<<endl;
        if(shape=="star"){
            auto m=full(marked_arm);
            for(int q:{A,B}){
                auto c=join(q,m,other_arm);
                combine(q,c,extend(1-q,marked_arm));
            }
            return;
        }
        Ends x;
        if(shape=="path"){
            auto y=join(B,anchors,other_arm);
            x=extend(B,y);
        }else{
            check(shape=="fork");
            x=join(B,full(marked),marked_arm);
        }
        cout<<"x "<<x.size()<<endl;
        for(int q:{A,B}){
            auto c=extend(q,marked_arm);
            combine(q,c,extend(1-q,x));
        }
    }
};

void records(){
    for(int k:{1,2})for(int t:{0,1})for(auto& r:scripts(k,Branch)[t]){
        cout<<k<<" "<<t<<" "<<r.top<<" "<<r.value;
        for(int j=0;j<k;j++)cout<<" "<<r.child[j];
        cout<<"\n";
    }
}
}
#ifndef CHECK_MATCHED_JOIN
int main(int argc,char** argv){
    check(argc==2);
    string mode=argv[1];
    if(mode=="--records"){matched_join::records();return 0;}
    check(mode=="path"||mode=="fork"||mode=="star");
    induction();
    matched_join::Check verifier;
    verifier.run(mode);
}
#endif
