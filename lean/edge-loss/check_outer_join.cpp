// OuterJoin.md. The two adjacent connecting vertices have separate
// matching partners. Use the arms and the moving opening from MatchedJoin.md.
#define CHECK_MATCHED_JOIN
#include "check_matched_join.cpp"

namespace outer_join {
using namespace matched_join;

// Lists without an arm are closed under taking sublists. Try every
// subset containing the arm, smaller subsets before supersets.
// Keep the full list separately when only the entire list closes.
struct ListsWithArm {
    Kids ids;
    Lists kept,restored;
    ListsWithArm(const Lists& old,const Ends& arm):ids(full(arm)),kept(old){
        for(int i:ids)for(auto& t:old){
            bool reduced=false;
            int n=t.size();
            for(int b=0;b<(1<<n);b++){
                Kids p={i};
                for(int j=0;j<n;j++)if(b>>j&1)p.push_back(t[j]);
                if(p.size()>3||loop(p)<0)continue;
                if(b==(1<<n)-1)restored.push_back(prepend(i,t));
                reduced=true;break;
            }
            if(!reduced)kept.push_back(prepend(i,t));
        }
        for(auto& v:kept)check(v.size()<=3);
        set<Kids> sublists(kept.begin(),kept.end());
        for(auto& v:kept)for(int i=0;i<int(v.size());i++){
            auto t=v;t.erase(t.begin()+i);
            check(sublists.count(t));
        }
    }
};

Virt outside(Virt y){
    for(int i=0;i<N;i++)if(i/D>=W||i%D>=W)y.down.cells[i]=none;
    return y;
}
Virt with_mate(int q,const Kids& x){
    return q==A?three_pair_hub::centre(A,x):left(x);
}

struct Side {
    int q;
    Kids mates;
    ListsWithArm inputs;
    Ends all,nonempty;
    Kids retry;
    Side(int type,const Lists& old,const Ends& arm):q(type),
        mates(three_gaps::required(q==A?collect({L,Y}):P[J])),inputs(old,arm){
        for(auto& v:inputs.kept)if(v.size())for(int m:mates)
            keep(nonempty,with_mate(q,prepend(m,v)));
        all=nonempty;
        for(int m:mates)keep(all,endpoint(q,{m}));
        cout<<"side "<<name(q)<<" mates "<<mates.size()<<" kept "<<inputs.kept.size()
            <<" rescued "<<inputs.restored.size()<<" reps "<<all.size()<<endl;
    }
    // If the mate alone is too weak, restore every minimal input
    // that could have been removed leaving just this mate.
    Ends refine(const Ends& other){
        Ends out=nonempty;retry.clear();
        for(int m:mates){
            auto h=endpoint(q,{m});
            if(all_of(other.begin(),other.end(),[&](auto& x){return plain(h,x);})){
                keep(out,h);continue;
            }
            retry.push_back(m);
            for(auto& g:inputs.restored)keep(out,with_mate(q,prepend(m,g)));
        }
        return out;
    }
    // The right side has exactly one incoming arm. Recompute every
    // retained input, before weakening it to a joint representative.
    // On failure, cut at d-u instead of c-d.
    void recut(const Ends& left,const Ends& arm,bool same){
        check(q==B);
        int rerooted=0,restored=0,fail=0;
        vector<Context> ctx;
        for(auto& h:left)ctx.emplace_back(same?outside(h):h);
        auto test=[&](const Kids& g,int m){
            auto t=prepend(m,g);
            auto h=common_target::left(t);
            if(same)h=outside(h);
            for(int k=0;k<int(left.size());k++)if(!ctx[k].ok(h)){
                ++rerooted;
                check(!g.empty()&&find(inputs.ids.begin(),inputs.ids.end(),g[0])!=inputs.ids.end());
                int arm_index=t[1];
                t[1]=save(left[k].up);
                swap(t[0],t[1]);
                check(t.size()<=3);
                auto d=side(t);
                int n=0;
                for(auto& y:arm)if(y.up.above(T[arm_index])){
                    ++n;
                    if(!plain(outside(y),d))++fail;
                }
                check(n);restored+=n;
                swap(t[0],t[1]);t[1]=arm_index;
            }
        };
        for(auto& t:inputs.kept)for(int m:mates)
            if(!t.empty()||same||find(retry.begin(),retry.end(),m)==retry.end())test(t,m);
        if(!same)for(auto& t:inputs.restored)for(int m:retry)test(t,m);
        check(!fail);
        cout<<"recut "<<rerooted<<" restored "<<restored<<" failures "<<fail<<endl;
    }
};

int count_bad(const Ends& c,const Ends& d,bool same){
    Ends x=c,y=d;
    if(same){
        for(auto& h:x)h=outside(h);
        for(auto& h:y)h=outside(h);
    }
    int bad=0;
    for(auto& a:x)for(auto& b:y)bad+=!plain(a,b);
    return bad;
}

void run(const string& shape){
    Check v;
    auto m=v.extend(B,v.marked),u=v.extend(B,v.bare);
    bool star=shape=="star";
    Ends x;
    if(star)x=m;
    else if(shape=="path")x=v.extend(B,v.join(B,v.anchors,u));
    else if(shape=="fork")x=v.join(B,full(v.marked),u);
    else check(false);
    auto choices=[&](int q){return star?ListsWithArm(v.ordinary[q],u).kept:v.ordinary[q];};
    Side ca(A,choices(A),m),cb(B,choices(B),m),da(A,v.ordinary[A],x),db(B,v.ordinary[B],x);
    for(int q:{A,B}){
        auto& c=q==A?ca:cb;auto& d=q==A?db:da;
        auto before=count_bad(c.all,d.all,false);
        auto l=c.refine(d.all),r=d.refine(c.all);
        auto after=count_bad(l,r,false);
        cout<<"cut "<<name(q)<<name(1-q)<<" before "<<before<<" retry "<<c.retry.size()
           <<" "<<d.retry.size()<<" sides "<<l.size()<<" "<<r.size()<<" after "<<after<<endl;
        if(after)d.recut(l,x,false);
    }
    auto missing=count_bad(cb.all,db.all,true);
    cout<<"cut BB "<<cb.all.size()<<" "<<db.all.size()<<" after "<<missing<<endl;
    if(missing)db.recut(cb.all,x,true);
}
}
#ifndef CHECK_OUTER_JOIN
int main(int argc,char** argv){
    check(argc==2);
    induction();
    outer_join::run(argv[1]);
}
#endif
