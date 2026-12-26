// SevenPath.md. Use a mate unless c is isolated in H. Reserve separate target
// vertices at s,y,v along the path s-r-c-x-y-u-v.
#define CHECK_SEVEN_PATH
#include "check_three_pair_hub.cpp"

namespace seven_path {
using namespace common_target;
using three_pair_hub::centre;

// If c is outside the target set, omit reservations on the edge cx.
Virt outside(Virt h){
    for(int k=0;k<N;k++)if(k/D>=W||k%D>=W)h.down.cells[k]=none;
    return h;
}

// At y retain both tables for a possible opening at y when c is isolated.
Ends junction(const Kids& anchors,const Kids& u,const vector<Kids>& rest){
    vector<Kids> sets;
    for(auto& t:rest)if(!t.empty())sets.push_back(t);
    for(int i:u)for(auto t:rest){
        if(!t.empty()&&loop({i})>=0)continue;
        if(t.size()==2&&(loop({i,t[0]})>=0||loop({i,t[1]})>=0))continue;
        t.insert(t.begin(),i);sets.push_back(t);
    }
    Ends a;
    for(auto& t:sets)for(int j:anchors){
        auto b=t;b.insert(b.begin(),j);
        keep(a,centre(B,b));
    }
    cout<<"junction sets "<<sets.size()<<" both "<<a.size()<<endl;
    return a;
}

void run(){

    auto rest=extras(collect({A,B}));
    Kids anchors=P[A];
    for(auto t:extras(P[B]))for(int i:P[L]){
        auto s=t;s.insert(s.begin(),i);retain(anchors,go(A,s,Branch,true));
    }
    Ends far,strong;
    Kids v;
    for(int a:anchors)for(auto t:rest){
        t.insert(t.begin(),a);
        auto z=side(t);
        if(T[a].gain()==none)keep(strong,z);
        keep(far,z);retain(v,z.up);
    }
    auto u=common_target::arm(v,rest);
    auto branches=junction(anchors,u,rest);
    Kids y;for(auto& b:branches)retain(y,b.up);
    Ends xs,extra;
    Kids full;
    for(int i:y)for(auto t:rest){
        t.insert(t.begin(),i);
        auto w=endpoint(B,t);
        if(t.size()>1)keep(extra,w);
        keep(xs,w);retain(full,w.up);
    }
    cout<<"anchors "<<anchors.size()<<" s "<<far.size()<<" v "<<v.size()
        <<" u "<<u.size()<<" y "<<y.size()<<" x "<<xs.size()<<" full "<<full.size()<<endl;

    auto rs0=three_gaps::arms(strong,rest,true);
    int reroot=0,pairs=0;
    auto check_free=[&](const Virt& x,const Virt* branch){
        ++pairs;
        auto c=endpoint(A,{save(x.up)});
        for(auto& r:rs0)if(!plain(r,c)){
            auto d=endpoint(A,{save(r.up)});
            if(plain(x,d))continue;
            ++reroot;
            check(branch&&plain(*branch,side({save(d.up)})));
        }
    };
    for(auto& x:extra)check_free(x,nullptr);
    for(auto& b:branches)check_free(endpoint(B,{save(b.up)}),&b);
    cout<<"isolated r "<<rs0.size()<<" sides "<<pairs<<" reroot "<<reroot<<endl;
    for(int q:{A,B}){
        auto loose=q==A?extras(P[B]):rest;
        auto req=three_gaps::required(q==A?collect({L,Y}):P[J]);
        auto rs=three_gaps::arms(far,rest,q==A);
        vector<Context> tests;
        for(auto& w:rs)tests.emplace_back(w);
        auto passes=[&](const Virt& w){
            return all_of(tests.begin(),tests.end(),[&](auto& t){return t.ok(w);});
        };
        map<Kids,bool> ready;
        auto add=[](Kids t,int i){t.insert(t.begin(),i);return t;};
        for(int j:req)for(auto& t:loose){
            auto g=add(t,j);
            ready[g]=passes(centre(q,g));
        }
        int direct=0,small=0;
        for(int i:full)for(auto& t:loose)if(!t.empty()){
            vector<Kids> reductions;
            for(int m=0;m<(1<<t.size());m++){
                Kids p={i},r;
                for(int k=0;k<int(t.size());k++)(m>>k&1?p:r).push_back(t[k]);
                if(loop(p)>=0)reductions.push_back(r);
            }
            for(int j:req){
                if(any_of(reductions.begin(),reductions.end(),
                          [&](auto& r){return ready.at(add(r,j));})){
                    ++small;continue;
                }
                ++direct;
                check(passes(centre(q,add(add(t,i),j))));
            }
        }
        int flipped=0;
        for(auto& x:xs){
            int i=save(x.up);
            for(int j:req){
                auto c=centre(q,{j,i});
                for(auto& r:rs)if(!plain(r,c)){
                    ++flipped;
                    check(plain(q==A?x:outside(x),centre(q,{j,save(r.up)})));
                }
            }
        }
        cout<<"centre "<<name(q)<<" mates "<<req.size()<<" r "<<rs.size()
            <<" reduced "<<small<<" direct "<<direct<<" bare "
            <<xs.size()*rs.size()*req.size()<<" flipped "<<flipped<<endl;
    }
}
}
int main(){
    induction();
    seven_path::run();
}
