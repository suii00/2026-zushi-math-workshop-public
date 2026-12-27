// InsideCentre.md. The centre h is itself an endpoint of a pair hy.
// Use the paired-arm calculations of CommonCentre.md on the other arms.
#define CHECK_COMMON_CENTRE
#include "check_common_centre.cpp"

namespace inside_centre {
using namespace common_centre;

// Both roots are outside the target. One is an arm with a designation
// at its near end. The other is an unmarked endpoint or a complete arm.
Ends combine(const Together& full_pair,const Ends& near,const Ends& other){
    Together open(true);
    Ends result;
    for(auto& x:near)for(auto& y:other){
        Virt v;
        v.up=full_pair.combine(x.up,y.up);
        v.down=open.combine(x.down,y.up);
        plus_table(v.down,open.combine(y.down,x.up),0);
        v.down.cells[0]=none;
        keep(result,v);
    }
    cout<<"combine "<<near.size()<<" "<<other.size()<<" kept "<<result.size()<<endl;
    check(!result.empty());
    return result;
}

struct Inside:Hub {
    // In batch() a compulsory child is called a mate. Here it will be
    // the marked endpoint y or a designated neighbour of h.
    void all(const string& label,const Ends& first,const Lists& input,bool compulsory=true){
        cout<<"test "<<label<<" cut "<<first.size()<<endl;
        batch(B,compulsory,first,{},input,{});
    }

    // A matching of all near ends. One arm of the first pair of
    // arms has a designation. The endpoint y has another designation.
    // When the original cut fails, retain its full part and cut at hy.
    void complete(const Ends& cut,const Lists& ordinary_only,const Kids& extra){
        all("complete",cut,ordinary_only);
        set<Kids> valid(ordinary_only.begin(),ordinary_only.end());
        vector<Context> tests;
        for(auto& v:cut)tests.emplace_back(outside(v));
        int lists=0,projected=0,misses=0,changed=0,restored=0;
        for(int i:extra)for(auto& r:ordinary_only){
            ++lists;
            int n=int(r.size());
            bool closed=false;
            for(int m=0;m<(1<<n);m++){
                Kids p={i},t;
                for(int j=0;j<n;j++)(m>>j&1?p:t).push_back(r[j]);
                if(closes(p)){
                    check(valid.count(t));
                    closed=true;
                    break;
                }
            }
            if(closed)continue;
            auto g=prepend(i,r);
            for(int y:mate[B]){
                ++projected;
                auto c=outside(with_mate(B,prepend(y,g)));
                bool failed=false;
                for(int j=0;j<int(cut.size());j++)if(!tests[j].ok(c)){
                    failed=true;
                    ++changed;
                    auto d=outside(with_mate(B,prepend(save(cut[j].up),g)));
                    int witnesses=0;
                    for(auto& u:marked)if(u.up.above(T[y])){
                        check(plain(outside(u),d));
                        ++witnesses;
                    }
                    check(witnesses);
                    restored+=witnesses;
                }
                misses+=failed;
            }
        }
        cout<<"complete with extra "<<lists<<" direct "<<projected<<" misses "<<misses
            <<" recut "<<changed<<" restored "<<restored<<endl;
    }

    // If all near ends have the same unique target as y, they form a
    // clique. After reserving one, reduce the remaining arms in pairs
    // or fours. With an odd number keep one arm, or three for which
    // every pair resists closure. Use the largest label as a singleton.
    void clique(const Ends& cut,const Lists& normal,const Kids& b,
                const PairTypes& kinds,const Together& pair){
        mate[B]=anchors;
        Lists inputs;
        for(auto& t:normal){
            inputs.push_back(t);
            for(int i:b)inputs.push_back(prepend(i,t));
            for(int i:kinds.weak)inputs.push_back(prepend(i,t));
        }
        all("clique",cut,inputs);

        Lists three;
        for(auto& g:kinds.failed)for(int k:b)if(k>=g[1]&&
            kinds.failed.count({g[0],k})&&kinds.failed.count({g[1],k})){
            int v=save(pair.combine(T[g[0]],T[g[1]]));
            for(auto& t:normal)three.push_back(prepend(k,prepend(v,t)));
        }
        all("clique triple",cut,three);
    }

    void run(){
        Together pair(false);
        auto blank=extend(B,bare),near=join(B,anchors,bare);
        auto b=full(blank),n=full(near);
        PairTypes kinds;
        remaining(pair,b,kinds);
        kinds.build(pair,blank,b);
        auto normal=residual(collect({A,B}));
        auto loose=residual(cat(collect({A,B}),n));

        Lists reserved,plus;
        for(int i:n)for(auto& r:loose){
            reserved.push_back(prepend(i,r));
            for(int j:kinds.weak)plus.push_back(prepend(i,prepend(j,r)));
        }
        mate[B]=full(marked);
        all("unmatched",near,reserved);
        all("single pair",kinds.first,reserved);
        all("pair with extra",kinds.preferred,plus);

        auto short_cut=inside_centre::combine(pair,near,bare);
        reserved.insert(reserved.end(),plus.begin(),plus.end());
        all("edge to y",short_cut,reserved,false);

        auto mixed=inside_centre::combine(pair,near,blank);
        complete(mixed,normal,kinds.weak);
        clique(short_cut,normal,b,kinds,pair);
    }
};
}

int main(){
    induction();
    inside_centre::Inside v;
    v.run();
}
