// Finite verification for rooted cacti and six-vertex paths. See CactusEars.md.
// This includes the common move generator, with one extra word DUC.
#define CHECK_CACTUS_EARS
#include "check_unicyclic_sharp.cpp"
#include "cactus_twin.hpp"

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

using Twin = TwinTable<5,2>;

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

[[maybe_unused]] int check_cactus_ears(Family &f) {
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
