// Finite verification for rooted cacti and six-vertex paths. See CactusEars.md.
// This includes the common move generator, with one extra word DUC.
#define CHECK_CACTUS_EARS
#include "check_unicyclic_sharp.cpp"

namespace {
using Family = vector<Profile>;

bool good(const Profile &p) {
    for (int i = 0; i < W; ++i)
        if (p.v[2*i] >= fee[i]) return true;
    for (int k = S; k < N; ++k) {
        auto [i,j] = slots[k-S];
        if (p.v[k] >= fee[i/2] + fee[j/2]) return true;
    }
    return false;
}

// The low bit is the vertex next to the attachment. At the other end,
// charge now for repairing a possible future conflict with the missing edge.
Profile six() {
    Profile p;
    p.t = 0;
    for (int i = 0; i < W; ++i) {
        vector<pair<int,int>> todo{{0,63}};
        bool seen[5][64] = {};
        while (!todo.empty()) {
            auto [a,s] = todo.back();
            todo.pop_back();
            if (seen[a][s]) continue;
            seen[a][s] = true;
            for (int j = 0; j < 4; ++j) {
                int u = (s >> j) & 7;
                if (u == 3 || u == 6) todo.emplace_back(a,s ^ (7 << j));
            }
            if (a == static_cast<int>(words[i].size())) {
                if (s & (s >> 1)) continue;
                int cost = s & 32 ? 1 + ((s >> 3) & 1) : 0;
                int f = 6 + 5 * (__builtin_popcount(s) - cost - 3);
                p.v[2*i] = max(p.v[2*i],f);
                if (!(s & 1)) p.v[2*i+1] = max(p.v[2*i+1],f);
                continue;
            }
            const auto c = words[i][a];
            if ((c == 'C' && !(s & 1)) || (c == 'D' && (s & 1)))
                todo.emplace_back(a+1,s ^ 1);
            if ((c == 'U' && (s & 3) == 3) || (c == 'L' && (s & 3) == 1))
                todo.emplace_back(a+1,s ^ 3);
        }
    }
    p.normalize();
    return p;
}

// Add two leaves to y. The outside vertex will touch both new leaves.
// tab[j][i] is the best contribution 5 * (# occupied new leaves) using
// input i at y and output j on the two leaves as a joint boundary.
struct Twin {
    int tab[S][S];

    Twin() {
        for (auto &row : tab) for (int &value : row) value = missing;
        for (int i = 0; i < W; ++i)
            for (const auto &w : expand(words[i],8))
                for (int j = 0; j < W; ++j) record(i,w,j);
    }

    void record(int i, const string &w, int j) {
        const auto &d = words[j];
        vector<array<int,3>> todo{{0,0,3}};
        bool seen[9][5][4] = {};
        while (!todo.empty()) {
            auto [a,b,s] = todo.back();
            todo.pop_back();
            if (seen[a][b][s]) continue;
            seen[a][b][s] = true;
            char in = a == static_cast<int>(w.size()) ? 0 : w[a];
            char out = b == static_cast<int>(d.size()) ? 0 : d[b];
            if (!in && !out) {
                int score = 5 * __builtin_popcount(s);
                for (int t = 0; t <= !s; ++t)
                    for (int k = !!s; k <= 1; ++k) {
                        int &v = tab[2*j+t][2*i+k];
                        v = max(v,score);
                    }
                continue;
            }
            for (int h : {1,2}) {
                if (s & h) {
                    if (in == 'L') todo.push_back({a+1,b,s^h});
                    if (in == 'D' && s != 3) todo.push_back({a+1,b,s^3});
                    if (out == 'D') todo.push_back({a,b+1,s^h});
                    if ((out == 'U' && in == 'D') || (out == 'L' && in == 'C'))
                        todo.push_back({a+1,b+1,s^h});
                } else {
                    if (in == 'U') todo.push_back({a+1,b,s^h});
                    if (out == 'C') todo.push_back({a,b+1,s^h});
                }
            }
        }
    }

    Profile operator()(const Profile &p) const {
        Profile q;
        q.t = 1;
        int shift = 2 + 5 * (p.t - 2);
        for (int a = 0; a < S; ++a)
            for (int i = 0; i < S; ++i)
                if (p.v[i] != missing && tab[a][i] != missing)
                    q.v[a] = max(q.v[a],p.v[i] + shift + tab[a][i]);
        for (int a = 0; a < N; ++a)
            for (int i = S; i < N; ++i) if (p.v[i] != missing) {
                auto [j,k] = slots[i-S];
                auto [b,c] = a < S ? pair(a,a) : slots[a-S];
                for (int pass = 0; pass < 2; ++pass) {
                    if (tab[b][j] != missing && tab[c][k] != missing) {
                        int v = p.v[i] + 2*shift + tab[b][j] + tab[c][k];
                        if (a < S) v = (v + (v > 0)) / 2;
                        q.v[a] = max(q.v[a],v);
                    }
                    swap(j,k);
                }
            }
        q.normalize();
        return q;
    }
};

// Add a cycle, sharing just the root. The long arc r is a nonempty path.
Profile cycle(const Profile &p, const Profile &r) {
    const auto e = leaf();
    auto a = merge_at_root(merge_at_root(p,drop_full(e)),r);
    auto b = merge_at_root(p,merge_at_root(e,r));
    return max_v(shift_v(a,r.t),lift_B(b,p.t*r.t),0);
}

Family generate(const Family &paths, const Twin &twin, const Profile &h) {
    Family f{leaf()}, prev, branches, old_branches;
    for (;;) {
        Family g = f;
        vector<bool> fresh;
        for (const auto &p : f) {
            fresh.push_back(!covers(prev,p));
            if (fresh.back()) add_ac(branches,twin(p));
        }
        for (size_t i = 0; i < f.size(); ++i) {
            const auto &p = f[i];
            for (size_t j = 0; j < f.size(); ++j)
                if (fresh[i] || fresh[j]) add_ac(g,merge_at_root(p,f[j]));
            for (const auto &q : branches)
                if (fresh[i] || !covers(old_branches,q)) add_ac(g,merge_at_root(p,q));
            if (fresh[i]) {
                add_ac(g,merge_at_root(p,h));
                for (const auto &q : paths) add_ac(g,cycle(p,q));
            }
        }
        if (all_of(g.begin(),g.end(),[&](const auto &p) { return covers(f,p); })) return f;
        prev = std::move(f);
        f = std::move(g);
        old_branches = branches;
    }
}
} // namespace

int check_cactus_ears(Family &f) {
    build_rules();
    const auto e = leaf(), h = six();
    const Twin twin;
    Family paths;
    for (auto p = e; !covers(paths,p); p = merge_at_root(e,p)) paths.push_back(p);
    f = generate(paths,twin,h);
    Family branches, dropped;
    for (const auto &p : f) {
        add_ac(branches,twin(p));
        add_ac(dropped,drop_full(p));
    }
    // Final verification is independent of the search order.
    if (!covers(paths,e) || !covers(f,e)) return 1;
    for (const auto &p : paths)
        if (!covers(paths,merge_at_root(e,p))) return 1;
    size_t slack_zero = 0, pairs = 0;
    Family left;
    for (const auto &p : f) {
        if (!good(p) || !covers(branches,twin(p)) || !covers(dropped,drop_full(p))) return 1;
        if (!p.good1()) ++slack_zero;
        if (p.v[0] != missing) {
            if (!weaker(e,p) || !weaker(p,e)) return 1;
        } else if (best_8pattern(p) < 0) return 1;
        auto path = p;
        for (int i = 0; i < 6; ++i) path = merge_at_root(e,path);
        if (!path.good1()) return 1;
        auto a = merge_at_root(p,h);
        if (!covers(f,a) || !a.good1()) return 1;
        for (const auto &q : paths) {
            auto z = cycle(p,q);
            if (!covers(f,z) || !z.good1()) return 1;
        }
        for (const auto &q : branches) {
            auto z = merge_at_root(p,q);
            if (!covers(f,z) || !z.good1()) return 1;
        }
        for (const auto &q : f) {
            auto z = merge_at_root(p,q);
            if (!covers(f,z) || (p.v[0] == missing && !z.good1())) return 1;
            ++pairs;
        }
    }
    // Additional cycle with nothing attached at the chosen root.
    for (const auto &q : dropped) add_ac(left,merge_at_root(e,q));
    for (const auto &q : dropped) if (!covers(left,merge_at_root(e,q))) return 1;
    for (const auto &a : left) for (const auto &q : f)
        if (!good(merge_at_root(a,q))) return 1;
    cout << "rules " << single_rules.size() << ' ' << double_rules.size() << '\n';
    cout << "profiles " << f.size() << " ordered_pairs " << pairs
         << " zero_margin " << slack_zero << '\n';
    cout << "paths " << paths.size() << " square_branches " << branches.size()
         << " extra_cycle " << left.size()*f.size() << '\n';
    return 0;
}

#ifndef CHECK_CACTUS_ALL
int main() {
    Family f;
    return check_cactus_ears(f);
}
#endif
