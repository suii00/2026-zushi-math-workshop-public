// Clique representatives and additional independent vertices linking the cliques.
#define CHECK_CLIQUE_LINKS
#include "check_star_cover.cpp"

namespace {
using Bag = set<Table>;
using Family = array<Bag,3>;
enum Kind { A, T, H };
bool covered(const Bag& b, const Table& t) {
    for (const auto& x:b) if (weak(x,t)) return true;
    return false;
}
void admit(Bag& b, const Table& t) {
    if (covered(b,t)) return;
    erase_if(b,[&](const Table& x){return weak(t,x);});
    b.insert(t);
}
int type(const Table& t) {
    if (max({t[4],t[9],t[14]})>=0) return 0;       // DD, UL or UCU
    if (t[1]>=0) return 1;                          // D
    if (t[2]>=-2 && max(t[5],t[12])>=2) return 2; // U and one of DL, UCD
    assert(t[2]>=-2 && t[13]>=4);                  // U and UCL
    return 3;
}
Table leaf(bool independent) {
    Table t;
    t.fill(missing);
    if (independent) {
        t[0]=t[3]=1;
        t[1]=-4;
    } else t[1]=1;
    return t;
}

using List = vector<int>;
struct Cliques {
    map<Table,int> ids;
    vector<Table> tables;
    map<List,Table> cache;

    int label(const Table& t) {
        auto [it,new_label]=ids.emplace(t,static_cast<int>(ids.size()));
        if (new_label) tables.push_back(t);
        return it->second;
    }
    // The first element specifies the root. Try every split and each
    // possible second root, taking componentwise maxima over the results.
    const Table& combine(List rows) {
        if (rows.size()==1) return tables[rows[0]];
        sort(rows.begin()+1,rows.end());
        if (auto it=cache.find(rows); it!=cache.end()) return it->second;
        Table out;
        out.fill(missing);
        int n=static_cast<int>(rows.size());
        for (int mask=1; mask<(1<<(n-1)); ++mask) {
            List x{rows[0]},y;
            for (int j=1; j<n; ++j)
                (mask>>(j-1)&1 ? y : x).push_back(rows[j]);
            const auto& lhs=combine(x);
            for (size_t i=0; i<y.size(); ++i) {
                swap(y[0],y[i]);
                Table z=add(lhs,combine(y));
                for (int k=0; k<N; ++k) out[k]=max(out[k],z[k]);
                swap(y[0],y[i]);
            }
        }
        return cache.emplace(rows,out).first->second;
    }

    vector<List> remainders(const Bag& a) {
        vector<List> rem(1);
        List singles,others;
        for (const auto& t:a) {
            int i=label(t);
            rem.push_back({i});
            int k=type(t);
            if (k==1) singles.push_back(i);
            if (k>=2) others.push_back(i);
        }
        for (int i:singles) for (int j:singles) if (j<=i) rem.push_back({i,j});
        for (int i:singles) for (int j:others) rem.push_back({i,j});
        for (int i:others) for (int j:others) if (i<=j) {
            rem.push_back({i,j});
            for (int k:singles) rem.push_back({i,j,k});
            for (int k:others) if (k>=j && max({type(tables[i]),type(tables[j]),type(tables[k])})==3)
                rem.push_back({i,j,k});
        }
        return rem;
    }
};
constexpr array<Triple,3> arcs={{{A,T,A},{A,H,A},{H,T,H}}};

Family find_family() {
    Family sets;
    sets[A].insert(leaf(false));
    sets[H].insert(leaf(true));
    Cliques cl;
    int e=cl.label(leaf(true));
    for (;;) {
        auto old=sets;
        for (auto [a,b,c]:arcs) for (const auto& x:old[a]) for (const auto& y:old[b])
            admit(sets[c],add(x,y));
        auto rem=cl.remainders(sets[A]);
        for (const auto& x:sets[A]) for (auto y:rem) {
            y.push_back(e);
            y.insert(y.begin(),cl.label(x));
            admit(sets[T],cl.combine(y));
        }
        if (sets==old) return sets;
    }
}
void verify(const Family& sets) {
    assert(covered(sets[A],leaf(false)));
    assert(covered(sets[H],leaf(true)));
    int pairs=0;
    for (auto [a,b,c]:arcs) for (const auto& x:sets[a]) for (const auto& y:sets[b]) {
        ++pairs;
        assert(covered(sets[c],add(x,y)));
    }
    array<int,4> types{};
    for (const auto& x:sets[A]) ++types[type(x)];
    cout << "tables " << sets[A].size() << ' ' << sets[T].size() << ' ' << sets[H].size()
         << " joins " << pairs << '\n';
    cout << "types";
    for (int i:types) cout << ' ' << i;
    cout << '\n';
    for (int c:{T,H}) {
        int low=10000;
        for (const auto& t:sets[c]) low=min(low,score(t));
        cout << "minimum " << c << ' ' << low << '\n';
        assert(low>=(c==T?2:1));
    }
    Cliques cl;
    int e=cl.label(leaf(true));
    auto rem=cl.remainders(sets[A]);
    array<int,4> lo{10000,10000,10000,10000};
    const auto leaf_p=leaf(false), leaf_x=leaf(true);
    const auto at_p=[&](const Table& u){return score(add(leaf_x,u));};
    const auto at_h=[&](const Table& v){return at_p(add(leaf_p,v));};
    const auto at_q=[&](const Table& w){return at_h(add(leaf_x,w));};
    // In the root edge x-p, p needs one child in H. Such a child
    // needs one child in T. Try either order for the last two children.
    assert(at_p(leaf_p)>0 && at_h(leaf_x)>0);
    for (const auto& x:sets[A]) for (const auto& y:sets[T])
        assert(at_p(add(x,y))>0);
    auto check_two=[](const Bag& left, const Bag& right, auto value) {
        int count=0;
        for (const auto& x:left) for (const auto& y:right) for (const auto& z:right) {
            assert(value(add(add(x,y),z))>0 || value(add(add(x,z),y))>0);
            ++count;
        }
        return count;
    };
    int np=check_two(sets[A],sets[H],at_p);
    int nh=check_two(sets[H],sets[T],at_h);
    cout << "last two children " << np << ' ' << nh << '\n';
    array<int,4> qlo{10000,10000,10000,10000};
    int cores=0;
    for (const auto& x:sets[A]) for (auto y:rem) {
        ++cores;
        y.push_back(e);
        y.insert(y.begin(),cl.label(x));
        assert(covered(sets[T],cl.combine(y)));
        int w=at_q(cl.combine(y));
        qlo[y.size()-2]=min(qlo[y.size()-2],w);
        if (y.size()>=3) assert(w>0);
        swap(y.front(),y.back());
        int v=score(cl.combine(y));
        assert(v>=0);
        if (y.size()>=3) assert(v>0);
        lo[y.size()-2]=min(lo[y.size()-2],v);
    }
    cout << "remainders " << rem.size() << " cores " << cores << " minima";
    for (int i:lo) cout << ' ' << i;
    cout << "\nnext clique minima";
    for (int i:qlo) cout << ' ' << i;
    cout << '\n';
}
}
#ifndef CHECK_CLIQUE_RIGIDITY
int main() {
    build_rules();
    build_pairs();
    cout << "rules " << single_rules.size() << ' ' << double_rules.size() << '\n';
    verify(find_family());
}
#endif
