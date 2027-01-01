// Four.md. Run the entire closure before testing extra root conditions.
#define main verify_closure
#include "../cover/check_all.cpp"
#undef main

namespace {

// A single word gives a lower bound on 2*(3*tau-2*h). The average
// of two words can also witness a strict inequality for some play.
bool strict_cost(const Table& t) {
    array<int,W> correction{};
    for (int i=0; i<W; ++i) {
        for (char c:words[i]) {
            if (c=='U') correction[i]+=4;
            if (c=='C' || c=='L') correction[i]-=4;
        }
        if (t[i]!=missing && t[i]+correction[i]>0) return true;
    }
    for (int i=W; i<N; ++i) {
        auto [a,b]=slots[i-W];
        if (t[i]!=missing && t[i]+correction[a]+correction[b]>0) return true;
    }
    return false;
}

void without_d() {
    Count outside = 0, multiple = 0;
    for (int bit:{0,1}) for (Single c:{A,B,F,E,White,Black,SpecialPair}) {
        for (const auto& x:single[bit][c].members) {
            const auto& t = x.t;
            assert(t[1]>=4 || t[2]>=-4 || t[W]>=0);
            if (c==E) assert(t[2]>=-4);
            assert(strict_cost(t));
            if (c==SpecialPair || c==F) assert(t[W]>=0);
            add_count(outside);
        }
    }
    assert(single[0][T].members.empty() && single[1][G].members.empty());
    for (const auto& x:single[1][T].members) if (x.t[0]==missing)
        for (const auto& y:single[0][G].members) {
            if (x.t.q_used && !y.t.q_used) continue;
            auto z = combine(x.t,y.t);
            round_table(z,0);
            assert(z[2]>=-4 && strict_cost(z));
            add_count(multiple);
        }
    assert(outside && multiple);
    cout<<"outside T "<<outside<<", multiple "<<multiple<<'\n';
}

// The visible letters after creating the prescribed holes must all
// turn into ordinary jumps. See round 32, matching/Prescribed.md.
using Rules = set<pair<int,int>>;
array<Rules,3> prescribed() {
    array<Rules,3> starts;
    array<set<string>,W> lists;
    for (int i=0; i<W; ++i) lists[i]=expand(words[i],6);
    auto jump=[](char x,char y) {
        if (x=='C') return y=='U';
        if (x=='U') return y=='C';
        if (x=='D') return y=='L';
        return x=='L' && y=='D';
    };
    for (int g=0; g<3; ++g) {
        size_t l=(g!=1), r=(g!=0);
        for (int i=0; i<W; ++i) for (int j=0; j<W; ++j)
            for (const auto& a:lists[i]) for (const auto& b:lists[j]) {
                if (l && (a.empty() || a.front()!='D')) continue;
                if (r && (b.empty() || b.front()!='D')) continue;
                if (a.size()-l!=b.size()-r) continue;
                if (equal(a.begin()+l,a.end(),b.begin()+r,jump)) starts[g].emplace(i,j);
            }
        assert(!starts[g].empty());
    }
    return starts;
}

// free: this endpoint is white, empty: its neighbor across the edge is white.
// The two plays may choose different colors.
int side(const Choice& p,bool a,bool b,int i,int j) {
    if (a==b) return sum_bound(a?p.y:p.x,i,j);
    return a?p.sum_mixed(j,i):p.sum_mixed(i,j);
}
void critical_edge(const array<Rules,3>& starts) {
    assert(paired[1][II].members.empty() && !paired[0][II].members.empty());
    array<int,3> low;
    low.fill(1000000);
    Count count=0;
    for (const auto& x:paired[0][II].members)
        for (const auto& y:paired[0][II].members) {
            int h=0;
            for (int f=0; f<3; ++f) for (int g=f+1; g<3; ++g) {
                int best=missing;
                for (auto [i,j]:starts[f]) for (auto [k,l]:starts[g])
                    for (bool a:{false,true}) for (bool b:{false,true})
                        best=max(best,both(side(x.t,a,b,i,k),side(y.t,!a,!b,j,l)));
                assert(best>=-4);
                low[h]=min(low[h],best);
                ++h;
            }
            add_count(count);
        }
    cout<<"starts";
    for (const auto& s:starts) cout<<" "<<s.size();
    cout<<", products "<<count<<", minima";
    for (int b:low) cout<<" "<<b;
    cout<<'\n';
}

// x in T with at least two neighbors. Hold the specified child y back,
// even when its Q mark would have placed it earlier in a different proof.
void neighbor(const array<Rules,3>& starts) {
    int low=1000000;
    Count count=0, ties=0;
    for (const auto& x:single[1][T].members) if (x.t[0]==missing)
        for (const auto& y:single[0][G].members) {
            int best=missing;
            for (auto [i,j]:starts[1]) for (auto [k,l]:starts[2])
                best=max(best,both(sum_bound(x.t,i,k),sum_bound(y.t,j,l)));
            assert(best>=-4);
            low=min(low,best);
            add_count(count);
            if (x.t.q_used && !y.t.q_used) continue;
            auto t=combine(x.t,y.t);
            round_table(t,0);
            if (t[W]<0 && t[1]<=0 && t[2]<=-4 && t[7]<=0) add_count(ties);
        }
    assert(count);
    cout<<"specified neighbors "<<count<<", minimum "<<low
        <<", inconclusive with only D,U,UC in ordered products "<<ties<<'\n';
}
} // namespace

int main() {
    if (verify_closure()!=0) return 1;
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    without_d();
    const auto starts=prescribed();
    critical_edge(starts);
    neighbor(starts);
}
