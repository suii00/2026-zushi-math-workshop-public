// Cactus bounds at a fixed cycle count, with CHECK_CACTUS_DENSE=2, 4 or 13.
// 2d < n - 2 beta. For nontrivial triangle-only cacti, d <= -1.
// 4d <= n - beta, strictly if n - beta vanishes modulo 8.
// 13d <= 3n - 2 beta, with a margin of four if d is even and n >= 2.
#ifndef CHECK_CACTUS_DENSE
#define CHECK_CACTUS_DENSE 2
#endif
#include "check_cactus_rank.cpp"

namespace {
vector<Triple> tri_s;
vector<Double> tri_d;

// Join the roots by one edge and use BOTH as the output boundary.
void together(const string &a, const string &b, string c, int i, int j,
              set<Triple> &rules) {
    if (c.size()+max(a.size(),b.size())-min(a.size(),b.size()) > 4) return;
    if (b.empty() || a.empty()) {
        c += a+b;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it-words.begin()), i, j});
        return;
    }
    together(a.substr(1),b,c+a[0],i,j,rules);
    together(a,b.substr(1),c+b[0],i,j,rules);
    const string pair = a.substr(0,1)+b[0];
    if (pair == "DD") c += 'U';
    else if (pair == "DC" || pair == "CD") c += 'L';
    else if (pair != "CU" && pair != "DL" && pair != "LD" && pair != "UC") return;
    together(a.substr(1),b.substr(1),c,i,j,rules);
}

void pair_rules() {
    array<set<string>,W> expanded;
    for (int i = 0; i < W; ++i) {
        expanded[i] = expand(words[i],6);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : expanded[i]) for (auto &b : expanded[j])
            together(a,b,"",i,j,rules);

    array<vector<pair<int,int>>,S> inputs;
    for (auto [k,i,j] : rules) {
        inputs[2*k].push_back({2*i+1,2*j});
        inputs[2*k].push_back({2*i,2*j+1});
        inputs[2*k+1].push_back({2*i+1,2*j+1});
    }
    for (int k = 0; k < S; ++k) for (auto [i,j] : inputs[k])
        tri_s.push_back({k,i,j});
    map<pair<int,int>,int> ids;
    for (int k = S; k < N; ++k) {
        ids.emplace(slots[k-S],k);
    }
    auto encode = [&](int x, int y) -> pair<int,int> {
        auto it = ids.find(minmax(x,y));
        if (it != ids.end()) return {it->second,-1};
        return minmax(x,y);
    };
    set<Double> pairs;
    for (int k = 0; k < N; ++k) {
        auto [i,j] = k < S ? pair{k,k} : slots[k-S];
        for (auto [x1,y1] : inputs[i]) for (auto [x2,y2] : inputs[j]) {
            auto [a,b] = encode(x1,x2);
            auto [c,d] = encode(y1,y2);
            if (b < 0 || d < 0) pairs.insert({k,a,b,c,d});
        }
    }
    tri_d.assign(pairs.begin(), pairs.end());
}

Profile both(const Profile &x, const Profile &y) {
    Profile z;
    z.t = max(x.t,y.t);
#if CHECK_CACTUS_DENSE == 4
    z.odd = (x.odd + y.odd + 7) % 8;
#elif CHECK_CACTUS_DENSE == 13
    z.odd = (x.odd + y.odd + 24) % 26;
#endif
    int bonus = peg_weight*x.t*y.t + cycle_weight;
    for (auto [k,i,j] : tri_s) {
        if (x.v[i] == missing || y.v[j] == missing) continue;
        z.v[k] = max(z.v[k], x.v[i]+y.v[j]+bonus);
    }
    for (auto [k,a,b,c,d] : tri_d) {
        int left = x.total(a,b), right = y.total(c,d);
        if (left == missing || right == missing) continue;
        int bound = left+right+2*bonus;
        if (k < S) bound = (bound+(bound>0))/2;  // ceil, also for negatives
        z.v[k] = max(z.v[k],bound);
    }
    z.normalize();
    return z;
}

// Search. In triangle_only mode, the initial star must be a singleton.
void saturate(Family &f, const Family &paths, const Twin &twin, bool triangle_only,
              Family &branches, Family prev = {}) {
    Family old = branches;
    for (;;) {
        Family g = f;
        vector<bool> fresh;
        for (const auto &p : f) fresh.push_back(!covers(prev,p));
        for (size_t i = 0; i < f.size(); ++i) {
            const auto &p = f[i];
            for (size_t j = 0; j < f.size(); ++j) if (fresh[i] || fresh[j]) {
                if (i <= j) add_ac(branches,both(p,f[j]));
                if (!triangle_only && !f[j].singleton) add_ac(g,merge_at_root(p,f[j]));
            }
            if (triangle_only || !fresh[i]) continue;
            add_ac(branches,twin(p));
            for (const auto &q : paths) add_ac(g,cycle(p,q));
        }
        for (size_t i = 0; i < f.size(); ++i) for (const auto &q : branches)
            if (fresh[i] || !covers(old,q)) add_ac(g,merge_at_root(f[i],q));
        if (all_of(g.begin(),g.end(),[&](const auto &p) { return covers(f,p); })) break;
        prev = std::move(f);
        f = std::move(g);
        old = branches;
    }
}

Family generate(Family f, const Family &paths, const Twin &twin, bool triangle_only) {
    Family branches;
    saturate(f,paths,twin,triangle_only,branches);
    if (triangle_only) return f;
    Cycles seed(f,{});
    Family more;
#if CHECK_CACTUS_DENSE == 4
    // Only search seeds. Every cycle is rechecked below without this list.
    if (f.size() <= 86) return {};
    for (Row u : Rows{{0,1,28},{0,1,172},{1,28,59},{2,1,2},{28,1,28}})
        if (!seed.complete(u,1,&more)) return {};
#elif CHECK_CACTUS_DENSE == 13
    if (f.size() <= 347) return {};
    for (Row u : Rows{{0,1,30},{0,1,552},{1,0,11},{1,30,69},{1,30,695},{1,50,9},
                      {2,1,2},{9,50,9},{552,1,552},{0,1,50,1,0}})
        if (!seed.complete(u,1,&more)) return {};
    for (Row u : Rows{{1,0,9},{2,1,2}})
        if (!seed.complete(u,0,&more)) return {};
#else
    auto rows = seed.pairs();
    vector<Row> following(2*f.size());
    for (const auto &u : rows) following[u[0]].push_back(u[1]);
    for (const auto &u : seed.extend(rows,following)) {
        if (Row(u.rbegin(),u.rend()) < u) continue;
        if (seed.at(u.front()).singleton && seed.at(u.back()).singleton) continue;
        for (int a : {0,1}) if (!seed.complete(u,a,&more)) return {};
    }
#endif
    Family prev = f;
    for (const auto &p : more) add_ac(f,p);
    saturate(f,paths,twin,false,branches,std::move(prev));
    return f;
}

// Final checks use no information about how either family was found.
bool test(const Family &f, const Family &stars, const Family &paths,
          const Twin &twin, bool triangle_only) {
    if (!covers(f,leaf())) return false;
    Family right, branches;
    for (const auto &p : f) {
        if (p.singleton != (p.v[0] != missing)) return false;
        if (!(peg_weight == 13 && p.singleton) && !p.good()) return false;
#if CHECK_CACTUS_DENSE == 13
        if (p.singleton && (p.odd != 3 || p.t != 1)) return false;
        // UX is auxiliary and can only be used in a right input.
        if (p.v[index_of("UX")] != missing || p.v[index_of("UX_")] != missing)
            return false;
#endif
        if (triangle_only && !p.singleton) {
            bool ok = false;
            for (int i = 0; i < W; ++i)
                if (p.v[2*i] >= fee[i]+3) ok = true;
            if (!ok) return false;
        }
        if (!p.singleton) right.push_back(p);
        for (const auto &q : f) add_ac(branches,both(p,q));
        if (!triangle_only) add_ac(branches,twin(p));
    }
    for (const auto &p : f) {
        for (const auto &q : f) if (!covers(branches,both(p,q))) return false;
        for (const auto &q : branches) if (!covers(f,merge_at_root(p,q))) return false;
    }
    cout << (triangle_only ? "triangles" : "cacti") << " profiles " << f.size()
         << " branches " << branches.size() << '\n';
    if (triangle_only) return true;
    const auto e = leaf();
    if (!covers(stars,e) || !covers(paths,merge_at_root(e,merge_at_root(e,e)))) return false;
    for (const auto &p : stars)
        if (!covers(stars,merge_at_root(p,e)) || !covers(f,p)) return false;
    for (const auto &q : paths) if (!covers(paths,merge_at_root(e,q))) return false;
    for (const auto &p : f) {
        if (!covers(branches,twin(p))) return false;
        for (const auto &q : paths) if (!covers(f,cycle(p,q))) return false;
        for (const auto &q : right) if (!covers(f,merge_at_root(p,q))) return false;
    }
    Cycles cycles(f,right);
    cout.flush();
    return cycles.check();
}
} // namespace

int main() {
    build_rules();
    pair_rules();
    const Twin twin;
    const auto e = leaf();
    Family stars, paths;
    for (auto p = e; !covers(stars,p); p = merge_at_root(p,e)) stars.push_back(p);
    // Bare cycles of lengths >= 5. Lengths 3,4 have direct transfers.
    for (auto p = merge_at_root(e,merge_at_root(e,e)); !covers(paths,p);
         p = merge_at_root(e,p)) paths.push_back(p);
    cout << "bridge rules " << single_rules.size() << ' ' << double_rules.size()
         << " pair rules " << tri_s.size() << ' ' << tri_d.size()
         << " stars " << stars.size() << " paths " << paths.size() << '\n';
    for (bool triangle_only : {true,false}) {
        if (triangle_only && peg_weight != 2) continue;
        auto f = generate(triangle_only ? Family{e} : stars,paths,twin,triangle_only);
        if (!test(f,stars,paths,twin,triangle_only)) return 1;
    }
}
