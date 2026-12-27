// TwoMarks.md. Use one target at y and another at s or v.
// Retain the ordinary induction, the left arm and the centre with a mate.
#define CHECK_SEVEN_PATH
#include "check_three_pair_hub.cpp"

namespace two_marks {
using namespace common_target;
using three_pair_hub::centre;
using Lists=vector<Kids>;

Kids full(const Ends& a){
    Kids ids;
    for(auto& v:a)retain(ids,v.up);
    return ids;
}

// Beyond the required child keep at least one of u and the ordinary
// children. A nonnegative loop may discard u and at most one more.
Lists remaining(const Kids& u,const Lists& rest){
    Lists lists;
    for(auto& t:rest)if(!t.empty())lists.push_back(t);
    for(int i:u)for(auto t:rest){
        if(t.size()>=1&&loop({i})>=0)continue;
        if(t.size()==2&&(loop({i,t[0]})>=0||loop({i,t[1]})>=0))continue;
        t.insert(t.begin(),i);lists.push_back(t);
    }
    return lists;
}

Virt outside(Virt x){
    for(int j=0;j<N;j++)if(j/D>=W||j%D>=W)x.down.cells[j]=none;
    return x;
}

// At the fork restore every choice which could have been weakened
// to this x. Try xy with c on the x side and the original y tables.
struct Fork{
    const Ends& marked;
    const Lists& sets;
    const Kids& y;
    void restore(const Virt& bad,const Virt& c)const{
        int k=save(c.up),weak=0,third=0;
        for(int i:y)for(auto t:sets){
            t.insert(t.begin(),i);
            auto w=left(t);
            if(!w.above(bad))continue;
            ++weak;
            if(plain(c.up.tag==A?w:outside(w),c))continue;
            t[0]=k;
            auto h=centre(B,t);
            int count=0;
            for(auto& b:marked)if(b.up.above(T[i])){
                ++count;
                check(plain(b,h));
            }
            check(count>0);
            ++third;
        }
        cout<<"restore "<<weak<<" third "<<third<<endl;
    }
};

void matched(int q,const Ends& left_end,const Ends& xs,const Lists& rest,
             const Fork* fork=nullptr){
    auto loose=q==A?extras(P[B]):rest;
    auto req=three_gaps::required(q==A?collect({L,Y}):P[J]);
    auto rs=three_gaps::arms(left_end,rest,q==A);
    vector<Context> tests;
    for(auto& r:rs)tests.emplace_back(r);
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
    for(int i:full(xs))for(auto& t:loose)if(!t.empty()){
        Lists reductions;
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
            for(int k=0;k<int(rs.size());k++)if(!tests[k].ok(c)){
                ++flipped;
                auto d=centre(q,{j,save(rs[k].up)});
                if(plain(q==A?x:outside(x),d))continue;
                check(fork);
                fork->restore(x,d);
            }
        }
    }
    cout<<"centre "<<name(q)<<" mates "<<req.size()<<" r "<<rs.size()
        <<" reduced "<<small<<" direct "<<direct<<" bare "
        <<xs.size()*rs.size()*req.size()<<" flipped "<<flipped<<endl;
}

void path(bool mark_s,const Ends& marked,const Ends& nonleaf,
          const Ends& ordinary,const Kids& anchors,const Lists& rest){
    const Ends& s=mark_s?marked:ordinary;
    auto v=full(mark_s?ordinary:marked);
    auto u=common_target::arm(v,rest);
    auto sets=remaining(u,rest);
    Ends ys,xs,extra;
    for(auto t:sets){
        t.insert(t.begin(),0);
        for(int a:anchors){
            t[0]=a;
            keep(ys,centre(B,t));
        }
    }
    auto y=full(ys);
    for(int i:y)for(auto t:rest){
        t.insert(t.begin(),i);
        auto w=endpoint(B,t);
        if(t.size()>1)keep(extra,w);
        keep(xs,w);
    }
    cout<<"path "<<(mark_s?"sy":"yv")<<" s "<<s.size()<<" v "<<v.size()
        <<" u "<<u.size()<<" lists "<<sets.size()<<" both "<<ys.size()
        <<" y "<<y.size()<<" x "<<xs.size()<<" full "<<full(xs).size()<<endl;

    auto rs=three_gaps::arms(mark_s?nonleaf:ordinary,rest,true);
    int reroot=0,pairs=0;
    auto isolated=[&](const Virt& x,const Virt* branch){
        ++pairs;
        auto c=endpoint(A,{save(x.up)});
        for(auto& r:rs)if(!plain(r,c)){
            auto d=endpoint(A,{save(r.up)});
            if(plain(x,d))continue;
            ++reroot;
            check(branch&&plain(*branch,side({save(d.up)})));
        }
    };
    for(auto& x:extra)isolated(x,nullptr);
    for(auto& b:ys)isolated(endpoint(B,{save(b.up)}),&b);
    cout<<"isolated r "<<rs.size()<<" sides "<<pairs<<" reroot "<<reroot<<endl;
    for(int q:{A,B})matched(q,s,xs,rest);
}

void branch(bool mark_s,const Ends& marked,const Ends& nonleaf,
            const Ends& ordinary,const Lists& rest){
    const Ends& s=mark_s?marked:ordinary;
    auto v=full(mark_s?ordinary:marked);
    auto u=common_target::arm(v,rest);
    auto sets=remaining(u,rest);
    auto y=full(marked);
    Ends xs;
    for(int i:y)for(auto t:sets){
        t.insert(t.begin(),i);
        keep(xs,left(t));
    }
    cout<<"fork "<<(mark_s?"sy":"yv")<<" s "<<s.size()<<" v "<<v.size()
        <<" u "<<u.size()<<" lists "<<sets.size()<<" y "<<y.size()
        <<" x "<<xs.size()<<" full "<<full(xs).size()<<endl;
    Fork fork{marked,sets,y};
    auto rs=three_gaps::arms(mark_s?nonleaf:ordinary,rest,true);
    int flipped=0,third=0;
    for(auto& x:xs){
        auto c=endpoint(A,{save(x.up)});
        for(auto& r:rs)if(!plain(r,c)){
            ++flipped;
            auto d=endpoint(A,{save(r.up)});
            if(plain(x,d))continue;
            ++third;
            fork.restore(x,d);
        }
    }
    cout<<"isolated r "<<rs.size()<<" flipped "<<flipped<<" restore "<<third<<endl;
    for(int q:{A,B})matched(q,s,xs,rest,&fork);
}

void run(string mode){
    auto rest=extras(collect({A,B}));
    Kids anchors=P[A];
    for(auto t:extras(P[B]))for(int i:P[L]){
        auto s=t;s.insert(s.begin(),i);retain(anchors,go(A,s,Branch,true));
    }
    Ends ordinary,marked,nonleaf;
    for(auto& t:rest)keep(ordinary,side(t));
    for(int a:anchors)for(auto t:rest){
        t.insert(t.begin(),a);
        auto z=side(t);
        if(T[a].gain()==none)keep(nonleaf,z);
        keep(marked,z);
    }
    cout<<"anchors "<<anchors.size()<<" ordinary "<<ordinary.size()
        <<" marked "<<marked.size()<<" nonleaf "<<nonleaf.size()<<endl;
    for(bool mark_s:{true,false}){
        if(mode=="all"||mode=="path")path(mark_s,marked,nonleaf,ordinary,anchors,rest);
        if(mode=="all"||mode==(mark_s?"sy":"yv"))branch(mark_s,marked,nonleaf,ordinary,rest);
    }
}
}
int main(int argc,char** argv){
    string mode=argc==1?"all":argv[1];
    check(argc<=2&&(mode=="path"||mode=="sy"||mode=="yv"||mode=="all"));
    induction();
    two_marks::run(mode);
}
