// Leaf.md. Use a whole rooted graph at each contact of the leaf's neighbor.
#define main verify_closure
#include "../cover/check_all.cpp"
#undef main

namespace {
struct Contact {
    Single kind;
    Table scores;
};

// Same test as in Four.md. A positive corrected score, even on average,
// gives a play cheaper than three halves of the cover number.
bool strict(const Table& t) {
    array<int,W> bonus{};
    for(int i=0;i<W;++i) {
        for(char c:words[i])bonus[i]+=4*((c=='U')-(c=='C')-(c=='L'));
        if(t[i]!=missing && t[i]+bonus[i]>0)return true;
    }
    for(int j=W;j<N;++j) {
        auto [a,b]=slots[j-W];
        if(t[j]!=missing && t[j]+bonus[a]+bonus[b]>0)return true;
    }
    return false;
}

void leaves() {
    assert(slots[0]==make_pair(1,2));
    vector<Contact> children;
    Family<Table> parts;
    for(int bit:{0,1})for(Single k:{A,B,F,T,E,White,Black,SpecialPair})
        for(const auto& a:single[bit][k].members) {
            Table t=a.t;
            if(t[0]!=missing) {
                assert(k==T);
                continue;
            }
            assert(t[W]>=-4);
            t.q_used=0;
            children.push_back({k,t});
            parts.store(t,0);
        }
    const auto occupied=leaf(true,true), empty=leaf(false,false);
    const Choice base(leaf(true,false),empty);
    Family<Choice> prefix;
    prefix.store(base,0);
    Count products=0;
    auto step=[&](int gen) {
        auto old=prefix;
        bool changed=false;
        for(const auto& a:old.members)for(const auto& b:parts.members) {
            auto y=a.t.append(b.t);
            round_choice(y,1);
            if(gen<0)add_count(products);
            changed|=prefix.store(y,gen);
        }
        return changed;
    };
    for(int g=1;step(g);++g)assert(g<40);
#ifdef AUDIT_LEAF
    audit=true;
#endif
    assert(!prefix.store(base,-1));
    assert(!step(-1));
    Count tested=0, inconclusive=0;
    Table pair_only;
    pair_only.fill(missing);
    pair_only[W]=-4;
    int low=100;
    for(const auto& a:prefix.members) {
        auto at_leaf=[&](const Table& t) {
            auto y=a.t.append(t);
            round_choice(y,1);
            auto x=y.close(empty,occupied,4,0);
            round_table(x,0);
            return x;
        };
        auto b=at_leaf(pair_only);
        assert(b[W]>=-4);
        low=min(low,b[W]);
        for(const auto& c:children) {
            add_count(tested);
            auto z=at_leaf(c.scores);
            if(strict(z))continue;
            add_count(inconclusive);
            assert(c.kind==T || c.kind==White);
            int f=c.scores[1],m=c.scores[2];
            assert(f>=-2 && f<=2 && f+m==-4);
            assert(c.kind==T || f==0);
        }
    }
    assert(tested && products);
    cout<<"children "<<children.size()<<", minimal "<<parts.members.size()
        <<", prefixes "<<prefix.members.size()<<", products "<<products
        <<", minimum "<<low<<'\n';
    cout<<"last contacts "<<tested<<", strict inconclusive "<<inconclusive<<'\n';
}
} // namespace

int main() {
    if(verify_closure()!=0)return 1;
    leaves();
    return 0;
}
