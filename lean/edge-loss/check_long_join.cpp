// LongJoin.md. Any number of connector vertices with separate mates.
// A is in the target, B outside it, U an uncovered singleton arm.
#define CHECK_SPLIT_JOIN
#include "check_split_join.cpp"

namespace long_join {
using namespace split_join;
using outer_join::with_mate;

// After reducing the ordinary children, add one incoming arm. As
// in ListsWithArm, close a minimal sublist containing the arm, if
// possible. If only the entire list closes, record the input too.
struct Parts {
    Lists kept,restored;
    Parts(const Lists& ordinary,const Kids& arms):kept(ordinary){
        for(int i:arms)for(auto& t:ordinary){
            check(t.size()<=2);
            if(!t.empty()&&loop({i})>=0)continue;
            if(t.size()==2&&(loop({i,t[0]})>=0||loop({i,t[1]})>=0))continue;
            auto g=prepend(i,t);
            (loop(g)>=0?restored:kept).push_back(g);
        }
    }
};

Kids incoming(int q,const Kids h[2]){
    Kids out=h[B];
    if(q==B)out.insert(out.end(),h[A].begin(),h[A].end());
    return out;
}

struct Chain: Test {
    Kids h[2],active[2];
    Ends coarse[2];

    // Search for a finite inductive family of full-arm tables.
    void prepare(){
        auto seed=extend(B,bare);
        h[B]=full(seed);
        set<Kids> seen[2];
        for(int round=0;;round++){
            check(round<50);
            Kids old[2]={h[A],h[B]};
            for(int q:{A,B}){
                Parts p(ordinary[q],incoming(q,old));
                for(auto& t:p.kept)for(int m:mate[q]){
                    auto y=prepend(m,t);
                    if(!seen[q].insert(y).second)continue;
                    auto z=with_mate(q,y).up;
                    check(z.tag==q&&z.decomp.empty());
                    for(int& v:z.cells)v=v< -cutoff?none:min(cap,v);
                    retain(h[q],z);
                }
            }
            cout<<"round "<<round+1<<" A "<<h[A].size()<<" B "<<h[B].size()<<endl;
            if(old[A]==h[A]&&old[B]==h[B])break;
        }
        // Recheck every case on the final families without clipping
        // or the history of the search. Also save joint representatives.
        auto covered=[&](const Table& z){
            auto& candidates=h[z.tag];
            return any_of(candidates.begin(),candidates.end(),
                          [&](int i){return T[i].tag==z.tag&&z.above(T[i]);});
        };
        for(auto& z:seed)check(covered(z.up));
        cout<<"seed "<<seed.size()<<endl;
        for(int q:{A,B}){
            Parts p(ordinary[q],incoming(q,h));
            for(auto& t:p.kept)for(int m:mate[q]){
                auto z=with_mate(q,prepend(m,t));
                check(z.up.tag==q&&covered(z.up));
                keep(coarse[q],z);
            }
            active[q]=full(coarse[q]);
            // refined() distinguishes a surviving arm from an
            // ordinary child by its freshly assigned identifier.
            for(auto& g:ordinary[A])for(int i:g)
                check(find(active[q].begin(),active[q].end(),i)==active[q].end());
            cout<<"closure "<<name(q)<<" lists "<<p.kept.size()<<" mates "<<mate[q].size()
                <<" sides "<<coarse[q].size()<<" full "<<active[q].size()<<endl;
        }
    }

    // For a few mates do not allow the last remaining child other
    // than the mate to disappear. For all others use the coarse rule.
    // Any choice of the subset is sound. The final tests must pass.
    Ends refined(int q,const Parts& p,bool longer){
        Ends out;
        for(int i=0;i<int(mate[q].size());i++){
            bool restore=i==0||(q==A&&(i==1||i==26||i==48));
            if(longer&&q==A&&set<int>{8,12,15,17,19,20}.count(i))restore=true;
            // On this one mate use joint representatives instead of
            // the full table alone when the other child is the arm.
            bool move=longer&&q==A&&i==0;
            if(move)for(auto& y:coarse[B]){
                int m=mate[q][i];
                auto z=endpoint(q,{m,save(y.up)});
                reroot(z,y,m);
                keep(out,z);
            }
            auto add=[&](const Kids& t){
                if(move&&t.size()==1&&find(active[B].begin(),active[B].end(),t[0])!=active[B].end())return;
                keep(out,with_mate(q,prepend(mate[q][i],t)));
            };
            for(auto& t:p.kept)if(!restore||!t.empty())add(t);
            if(restore)for(auto& t:p.restored)add(t);
        }
        cout<<"refined "<<name(q)<<" lists "<<p.kept.size()<<" restored "<<p.restored.size()
            <<" sides "<<out.size()<<endl;
        return out;
    }
    void path(){
        Ends any[2],longer[2];
        for(int q:{A,B}){
            any[q]=extend(B,refined(q,Parts(ordinary[q],incoming(q,h)),false));
            longer[q]=extend(B,refined(q,Parts(ordinary[q],incoming(q,active)),true));
        }
        auto u=extend(B,uncovered());
        for(int i:{A,B}){
            for(int j:{A,B})pair_test(name(i)+name(j),longer[i],any[j],true);
            pair_test(name(i)+"U",longer[i],u,true);
        }
    }
    void fork(){
        auto u=uncovered();
        auto y=full(marked);
        for(int i:{A,B}){
            auto x=join(B,y,coarse[i]);
            for(int j=i;j<2;j++)pair_test(name(i)+name(j),x,coarse[j],j==B);
            pair_test(name(i)+"U",x,u,false);
        }
    }
};
}
#ifndef CHECK_LONG_JOIN
int main(int argc,char** argv){
    check(argc==2);
    string mode=argv[1];
    induction();
    long_join::Chain v;
    v.prepare();
    if(mode=="path")v.path();
    else if(mode=="fork")v.fork();
    else check(false);
}
#endif
