// StarJoin.md. A connector is at the centre of the three arms.
// Keep enough information to move the cut onto another arm.
#define CHECK_LONG_JOIN
#include "check_long_join.cpp"

namespace star_join {
using namespace long_join;
using outer_join::outside;

// Add one arm and possibly close a minimal sublist containing it.
// Save the inputs that can leave the mate alone at the centre.
Lists add_arm(const Lists& old,const Kids& ids,Lists* restored=nullptr){
    Lists out=old;
    for(int i:ids)for(auto& t:old){
        int n=t.size();
        bool reduced=false;
        for(int b=0;b<(1<<n);b++){
            Kids p={i};
            for(int j=0;j<n;j++)if(b>>j&1)p.push_back(t[j]);
            if(p.size()>3||loop(p)<0)continue;
            reduced=true;
            if(restored&&b==(1<<n)-1)restored->push_back(prepend(i,t));
            break;
        }
        if(!reduced)out.push_back(prepend(i,t));
    }
    set<Kids> lists(out.begin(),out.end());
    for(auto& g:out){
        check(g.size()<=3);
        for(int j=0;j<int(g.size());j++){
            auto t=g;t.erase(t.begin()+j);
            check(lists.count(t));
        }
    }
    return out;
}

struct Star: Chain {
    Ends seed;
    map<int,Ends> witnesses;
    // Every joint representative is assigned to a full one. Use
    // this choice when adding an arm and undo it on changing the cut.
    void assign(const Kids& ids,const Ends& group){
        for(auto& arm:group){
            int i=-1;
            for(int j:ids)if(T[j].tag==arm.up.tag&&arm.up.above(T[j])){i=j;break;}
            check(i>=0);
            witnesses[i].push_back(arm);
        }
        for(int j:ids)check(witnesses.count(j));
    }

    // A positive length arm ending at a B connector. Restore the
    // last other child for mate 0, including openings down the arm.
    Ends positive_b(){
        auto ids=incoming(B,h);
        auto arm=[&](int i){return find(ids.begin(),ids.end(),i)!=ids.end();};
        for(auto& t:ordinary[B])for(int i:t)check(!arm(i));
        Parts p(ordinary[B],ids);
        Ends out;
        for(int m:mate[B]){
            bool restore=m==mate[B].front();
            auto add=[&](const Kids& g){
                if(restore&&g.size()==1&&arm(g[0]))return;
                keep(out,with_mate(B,prepend(m,g)));
            };
            for(auto& t:p.kept)if(!restore||!t.empty())add(t);
            if(restore){
                for(auto& t:p.restored)add(t);
                for(auto* group:{&seed,&coarse[A],&coarse[B]})for(auto& y:*group){
                    auto z=endpoint(B,{m,save(y.up)});
                    reroot(z,y,m);
                    keep(out,z);
                }
            }
        }
        return out;
    }

    // The centre has type q. The third arm ends with type s. Each
    // test uses an actual retained list at the centre, so it knows
    // which of the other two arms still remain.
    void combine(int q,int s,const Lists& lists,const Lists& restored,const Ends& right){
        check(q==B||s==B);
        vector<Context> ctx;
        for(auto& z:right)ctx.emplace_back(q==s?outside(z):z);
        long long inputs=0;
        int raw=0,moved=0,fail=0;
        auto test=[&](const Kids& g,int m){
            ++inputs;
            auto t=prepend(m,g);
            auto center=with_mate(q,t);
            if(q==s)center=outside(center);
            for(int k=0;k<int(right.size());k++)if(!ctx[k].ok(center)){
                ++raw;
                bool solved=false;
                for(int j=1;j<int(t.size());j++)if(witnesses.count(t[j])){
                    int a=t[j];
                    t[j]=save(right[k].up);
                    auto w=with_mate(q,t);
                    if(t.size()==2)reroot(w,right[k],m);
                    bool same=q==T[a].tag;
                    if(same)w=outside(w);
                    bool ok=true;
                    for(auto& v:witnesses.at(a)){
                        ++moved;
                        if(plain(w,same?outside(v):v))continue;
                        // If only two children remain, also try the
                        // original cut with this exact joint witness.
                        if(t.size()==2){
                            auto z=endpoint(q,{m,save(v.up)});
                            reroot(z,v,m);
                            if(ctx[k].ok(q==s?outside(z):z))continue;
                        }
                        ok=false;break;
                    }
                    t[j]=a;
                    if(ok){solved=true;break;}
                }
                if(!solved)++fail;
            }
        };
        int retried=0;
        for(int m:mate[q]){
            auto y=endpoint(q,{m});
            if(q==s)y=outside(y);
            bool retry=any_of(ctx.begin(),ctx.end(),[&](auto& z){return !z.ok(y);});
            for(auto& t:lists)if(!retry||!t.empty())test(t,m);
            if(retry){
                ++retried;
                for(auto& t:restored)test(t,m);
            }
        }
        cout<<"cut "<<name(q)<<name(s)<<" right "<<right.size()<<" retry "<<retried
            <<" inputs "<<inputs<<" pairs "<<inputs*right.size()<<" misses "<<raw
            <<" moved "<<moved<<" failures "<<fail<<endl;
        check(inputs&&!right.empty()&&!fail);
    }

    void run(bool single){
        prepare();
        seed=extend(B,bare);
        auto bare_ids=full(seed);
        assign(bare_ids,seed);
        auto chosen=extend(B,marked);
        auto chosen_ids=full(chosen);
        assign(chosen_ids,chosen);
        for(int q:{A,B}){
            assign(active[q],coarse[q]);
            for(auto& t:ordinary[q])for(int i:t)check(!witnesses.count(i));
        }
        Ends right[2];
        if(single){
            for(int q:{A,B})right[q]=refined(q,Parts(ordinary[q],incoming(q,active)),true);
        }else{
            right[A]=coarse[A];
            right[B]=positive_b();
        }
        for(int q:{A,B}){
            Kids x=chosen_ids,y=bare_ids;
            if(!single){
                y=incoming(q,active);
                x=y;x.insert(x.end(),bare_ids.begin(),bare_ids.end());
            }
            auto first=add_arm(ordinary[q],x);
            Lists restored;
            auto next=add_arm(first,y,&restored);
            cout<<"centre "<<name(q)<<" lists "<<first.size()<<" "<<next.size()
                <<" restored "<<restored.size()<<endl;
            for(int s:{A,B})if(s==B||q==B)combine(q,s,next,restored,right[s]);
        }
    }
};
}
int main(int argc,char** argv){
    check(argc==2);
    string mode=argv[1];
    check(mode=="one"||mode=="many");
    induction();
    star_join::Star v;
    v.run(mode=="one");
}
