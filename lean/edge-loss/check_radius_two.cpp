// RadiusTwo.md. Reconstruct up to two reductions at the branching
// point. Every reduced child list has at least one checked preimage.
#define CHECK_INTERNAL_SPLIT
#include "check_internal_split.cpp"

namespace radius_two {
using namespace internal_split;
using outer_join::outside;
using outer_join::ListsWithArm;
using outer_join::Side;

// Keep the full table of each surviving arm, and remember one full
// representative assigned to each possible joint representative.
struct Cut {
    int q;
    map<int,vector<int>> witnesses;
    vector<Virt> actual;
    Kids stored;
    long long tries=0,recovered=0;
    explicit Cut(int centre):q(centre){}
    int add(const Virt& y){
        int j=actual.size();
        check(y.up.tag==y.down.tag&&(q==B||y.up.tag==B));
        actual.push_back(y);
        stored.push_back(save(y.up));
        return j;
    }
    Kids ids(const Ends& group){
        auto a=full(group);
        for(auto& y:group){
            auto it=find_if(a.begin(),a.end(),[&](int i){
                return y.up.tag==T[i].tag&&y.up.above(T[i]);
            });
            check(it!=a.end());
            witnesses[*it].push_back(add(y));
        }
        for(int i:a)check(witnesses.count(i));
        return a;
    }

    // Close a minimal group containing the new arm. No arm can be
    // mistaken for an ordinary child because its index is fresh.
    Kids shrink(const Kids& old,int i){
        int n=old.size();check(n<=3);
        for(int m=0;m<1<<n;m++){
            Kids t={i},r;
            for(int k=0;k<n;k++)(m>>k&1?t:r).push_back(old[k]);
            if(t.size()<=3&&loop(t)>=0)return r;
        }
        return prepend(i,old);
    }
    Virt centre(const Kids& g){
        check(g.size()<=4);
        return with_mate(q,g);
    }
    void move(Virt& y,const Kids& g,int k,int at){
        if(g.size()<=2)reroot(y,actual[at],g.size()==2?g[1-k]:-1);
    }
    Virt filter(Virt a,int tag){return q==tag?outside(a):a;}
    bool match(const Virt& z,int at){
        int h=actual[at].up.tag;
        return plain(filter(z,h),filter(actual[at],h));
    }

    // Test another cut. With the exact joint witness we may also
    // return to the original cut and strengthen the arm there.
    bool pivot(const Kids& g,int end){
        ++tries;
        for(int k=0;k<int(g.size());k++)if(witnesses.count(g[k])){
            auto u=g;
            u[k]=stored[end];
            auto z=centre(u);
            move(z,u,k,end);
            bool ok=true;
            for(int at:witnesses.at(g[k])){
                ++recovered;
                if(match(z,at))continue;
                auto h=g;
                h[k]=stored[at];
                auto y=centre(h);
                move(y,h,k,at);
                if(!match(y,end)){ok=false;break;}
            }
            if(ok)return true;
        }
        return false;
    }

    void run(const string& label,const Lists& loose,const Ends& left,const Ends& right,const Ends& last){
        auto first=ids(left),second=ids(right);
        vector<Context> ctx;
        Kids ends;
        for(auto& z:last){
            ends.push_back(add(z));
            ctx.emplace_back(filter(z,z.up.tag));
        }
        for(auto& g:loose)for(int i:g)check(!witnesses.count(i));
        map<Kids,Lists> one,two;
        for(auto& g:loose)for(int i:first)
            one[shrink(g,i)].push_back(prepend(i,g));
        for(auto& [g,raw]:one)for(int j:second)
            two[shrink(g,j)].push_back(prepend(j,g));
        check(!two.empty()&&!last.empty());
        long long cases=0,raw=0,undo=0,before=0,again=0,full_cases=0,fail=0;
        for(auto& [g,v]:two){
            auto z=filter(centre(g),last[0].up.tag);
            Kids miss;
            for(int k=0;k<int(last.size());k++){
                ++cases;
                check(last[k].up.tag==last[0].up.tag);
                if(ctx[k].ok(z))continue;
                ++raw;
                if(pivot(g,ends[k]))continue;
                ++undo;
                miss.push_back(k);
            }
            if(miss.empty())continue;
            for(auto& t:v){
                auto y=filter(centre(t),last[0].up.tag);
                for(int k:miss){
                    ++before;
                    if(ctx[k].ok(y)||pivot(t,ends[k]))continue;
                    ++again;
                    auto old=t;
                    old.erase(old.begin());
                    for(auto& u:one.at(old)){
                        ++full_cases;
                        auto all=prepend(t[0],u);
                        if(ctx[k].ok(filter(centre(all),last[0].up.tag))||pivot(all,ends[k]))continue;
                        ++fail;
                    }
                }
            }
        }
        cout<<"case "<<label<<" pairs "<<cases<<" weak "<<raw
            <<" undo "<<undo<<" input "<<before<<" again "<<again
            <<" original "<<full_cases<<" pivots "<<tries<<" witnesses "
            <<recovered<<" failures "<<fail<<endl;
        check(!fail);
    }
};

struct Radius: Internal {
    // The edge between the two near connectors is matched. The
    // centre is not matched to any of its three neighbours.
    void external_centre(const Ends& l,const Ends& r,const Ends& x,const Ends& y){
        ListsWithArm one(ordinary[B],l);
        Side w(B,one.kept,r);
        auto improved=w.refine(x);
        cout<<"retry "<<w.retry.size()<<endl;
        pair_test("outside A",improved,x,false);
        pair_test("outside B",w.all,y,true);
    }

    void run(){
        auto bare_pair=extend(B,bare),chosen_pair=seeds();
        Ends inner[2],chosen[2],outer[2],marked_outer[2];
        for(int q:{A,B}){
            inner[q]=extend(q,bare_pair);
            chosen[q]=extend(q,chosen_pair);
            outer[q]=external(q,full(bare_pair),{&bare_pair});
            marked_outer[q]=external(q,full(chosen_pair),{&chosen_pair});
        }
        auto loose=bare_a(bare_pair),fixed=bare_a(chosen_pair);
        auto test=[&](int q,const string& label,const Ends& x,const Ends& y,const Ends& z){
            Cut(q).run(label,ordinary[q],x,y,z);
        };
        // The centre has a partner in one of the three arms.
        test(A,"far-ABB",outer[B],outer[B],chosen[B]);
        for(int i:{A,B})for(int j:{A,B})if(i<=j)
            test(B,"far-B"+name(i)+name(j),outer[i],outer[j],chosen[A]);
        for(int i:{A,B})
            test(B,"far-B"+name(i)+"U",outer[i],loose,fixed);
        test(B,"far-BUU",loose,fixed,fixed);
        test(A,"near-ABB",inner[B],outer[B],marked_outer[B]);
        for(int i:{A,B}){
            for(int j:{A,B})test(B,"near-B"+name(i)+name(j),marked_outer[i],outer[j],inner[A]);
            test(B,"near-B"+name(i)+"U",marked_outer[i],loose,fixed);
        }
        // The two near connectors are partners.
        test(B,"cross",inner[A],chosen[B],chosen[A]);
        external_centre(inner[A],chosen[B],marked_outer[A],marked_outer[B]);
    }
};
}
#ifndef CHECK_RADIUS_TWO
int main(){
    induction();
    radius_two::Radius v;
    v.run();
}
#endif
