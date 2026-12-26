// A certificate for 31 d <= 6 n + 2 beta - 1 on rooted cacti.
// With CHECK_CACTUS_PARITY, prove 51 d <= 10 n + 2 beta - (odd ? 1 : 5).
#define CHECK_TREE_OPTIMAL
#include "check_tree_cost.cpp"
#include "cactus_twin.hpp"

namespace {
using Family = vector<Profile>;
#ifdef CHECK_CACTUS_DENSE
constexpr int cycle_weight = peg_weight == 4 ? -1 : -2;
#else
constexpr int cycle_weight = 2;
#endif
struct Twin : TwinTable<peg_weight,2*size_weight+cycle_weight> {
    Profile operator()(const Profile &p) const {
        auto q = TwinTable<peg_weight,2*size_weight+cycle_weight>::operator()(p);
#if CHECK_CACTUS_DENSE == 4
        q.odd = (p.odd + 1) % 8; // two added vertices and one cycle
#elif CHECK_CACTUS_DENSE == 13
        q.odd = (p.odd + 4) % 26;
#else
        q.odd = p.odd;
#endif
        return q;
    }
};

Profile drop_full(const Profile &p) {
    Profile q;
    q.t = p.t;
    q.odd = p.odd;
    for (int i = 0; i < W; ++i)
        if (p.v[2 * i + 1] != missing) q.v[2 * i] = q.v[2 * i + 1] = p.v[2 * i + 1];
    assert(saved[5].first == "U_" && saved[5].second == "DL_");
    if (p.v[S + 5] != missing) q.v[S + 5] = p.v[S + 5];
    q.normalize();
    return q;
}

Profile lift_B(const Profile &tb, int delta) {
    Profile q;
    q.t = tb.t - delta;
    q.odd = tb.odd;
    for (int i = 0; i < W; ++i) {
        if (tb.v[2 * i + 1] != missing) {
            q.v[2 * i + 1] = tb.v[2 * i + 1] + peg_weight * delta;
            q.v[2 * i] = max(q.v[2 * i], q.v[2 * i + 1]);
        }
        if (tb.v[2 * i] != missing)
            q.v[2 * i] = max(q.v[2 * i], tb.v[2 * i] - 2*peg_weight + peg_weight * delta);
    }
    for (int k = S; k < N; ++k) {
        if (tb.v[k] == missing) continue;
        auto [a, b] = slots[k - S];
        int loss = ((a % 2 == 0) ? 2*peg_weight : 0) + ((b % 2 == 0) ? 2*peg_weight : 0);
        q.v[k] = max(q.v[k], tb.v[k] - loss + 2*peg_weight * delta);
    }
    q.normalize();
    return q;
}

Profile shift_v(const Profile &p, int delta) {
    if (delta == 0) return p;
    Profile q;
    q.t = p.t;
    q.odd = p.odd;
    for (int i = 0; i < N; ++i) {
        int scale = i < S ? 1 : 2;
        if (p.v[i] != missing) q.v[i] = p.v[i] + peg_weight * delta * scale;
    }
    q.normalize();
    return q;
}

Profile max_v(const Profile &a, const Profile &b, int t_out) {
    Profile z;
    z.t = t_out;
    z.odd = b.odd;
    for (int i = 0; i < N; ++i) z.v[i] = max(a.v[i], b.v[i]);
    z.normalize();
    return z;
}

void add_ac(vector<Profile> &vec, const Profile &p) {
    if (any_of(vec.begin(), vec.end(), [&](auto &q) { return weaker(q, p); })) return;
    erase_if(vec, [&](auto &q) { return weaker(p, q); });
    vec.push_back(p);
}

// Count the cycle exactly once. The artificial excluded vertex is
// a normal right input even when the underlying component was a single point.
Profile count_cycle(Profile a) {
    for (int i = 0; i < N; ++i)
        if (a.v[i] != missing) a.v[i] += cycle_weight * (i < S ? 1 : 2);
#if CHECK_CACTUS_DENSE == 4
    a.odd = (a.odd + 7) % 8;
#elif CHECK_CACTUS_DENSE == 13
    a.odd = (a.odd + 24) % 26;
#endif
    a.singleton = false;
    a.normalize();
    return a;
}
} // namespace
#if CHECK_CACTUS_DENSE == 13
#include "cactus_square_pair.hpp"
#endif
#include "cactus_intervals.hpp"

namespace {
// Add a cycle, sharing just the root. The long arc r is a nonempty path.
Profile cycle(const Profile &p, const Profile &r) {
    const auto e = leaf();
    auto a = merge_at_root(merge_at_root(p,drop_full(e)),r);
    auto b = merge_at_root(p,merge_at_root(e,r));
    return count_cycle(max_v(shift_v(a,r.t),lift_B(b,p.t*r.t),0));
}

} // namespace

#ifndef CHECK_CACTUS_DENSE
namespace {
// Search only. Start with the star-first tree family, known to be
// closed for ordinary bridges. The final verification does not assume this.
Family generate(const Family &stars, const Family &paths, const Twin &twin) {
    Family f = find_family(stars,false);
    Family prev, branches, old_branches;
    for (;;) {
        Family g = f;
        vector<bool> fresh;
        for (const auto &p : f) {
            fresh.push_back(!covers(prev,p));
            if (fresh.back()) add_ac(branches,twin(p));
        }
        for (size_t i = 0; i < f.size(); ++i) {
            const auto &p = f[i];
            if (!prev.empty()) for (size_t j = 0; j < f.size(); ++j)
                if ((fresh[i] || fresh[j]) && !f[j].singleton)
                    add_ac(g,merge_at_root(p,f[j]));
            for (const auto &q : branches)
                if (fresh[i] || !covers(old_branches,q)) add_ac(g,merge_at_root(p,q));
            if (fresh[i])
                for (const auto &q : paths) add_ac(g,cycle(p,q));
        }
        if (all_of(g.begin(),g.end(),[&](const auto &p) { return covers(f,p); })) break;
        prev = std::move(f);
        f = std::move(g);
        old_branches = branches;
    }
    // Extra seeds found by the short-cycle search. These indices refer to
    // this deterministic search order, not to an input file.
    Family more;
    Cycles seed(f,{});
#ifdef CHECK_CACTUS_PARITY
    if (f.size() <= 1927) return {};
    if (!seed.complete({1,992},0,&more) || !seed.complete({1,1278},0,&more) ||
        !seed.complete({1,0,855},0,&more) || !seed.complete({3188,1,3188},1,&more) ||
        !seed.complete({3188,1,3854},1,&more) || !seed.complete({3854,1,3854},1,&more))
        return {};
#else
    if (f.size() <= 817) return {};
    if (!seed.complete({1,398},0,&more) || !seed.complete({1634,1,1634},1,&more))
        return {};
#endif
    for (const auto &p : more) add_ac(f,p);
    return f;
}
} // namespace

int check_cactus_rank(Family &f) {
    build_rules();
    const auto e = leaf();
    const Twin twin;
    Family stars, paths;
    for (auto p = e; !covers(stars,p); p = merge_at_root(p,e)) stars.push_back(p);
    for (auto p = e; !covers(paths,p); p = merge_at_root(e,p)) paths.push_back(p);
    f = generate(stars,paths,twin);

    // From here on, regard f as an arbitrary family of proposed bounds.
    if (!covers(stars,e) || !covers(paths,e)) return 1;
    for (const auto &p : stars)
        if (!covers(stars,merge_at_root(p,e)) || !covers(f,p)) return 1;
    for (const auto &p : paths)
        if (!covers(paths,merge_at_root(e,p))) return 1;
    Family right, branches;
    for (const auto &p : f) {
        if (!p.good() || p.singleton != (p.v[0] != missing)) return 1;
        if (!p.singleton) right.push_back(p);
        add_ac(branches,twin(p));
    }
    for (const auto &p : f) {
        if (!covers(branches,twin(p))) return 1;
        for (const auto &q : branches)
            if (!covers(f,merge_at_root(p,q))) return 1;
        for (const auto &q : paths)
            if (!covers(f,cycle(p,q))) return 1;
        for (const auto &q : right)
            if (!covers(f,merge_at_root(p,q))) return 1;
    }
    cout << "rules " << single_rules.size() << ' ' << double_rules.size()
         << " stars " << stars.size() << " paths " << paths.size() << '\n';
    cout << "profiles " << f.size() << " ordered_pairs " << f.size()*right.size()
         << " square_branches " << branches.size() << endl;
    Cycles cycles(f,right);
    return cycles.check() ? 0 : 1;
}

#ifndef CHECK_CACTUS_LOCAL
int main() {
    Family f;
    return check_cactus_rank(f);
}
#endif
#endif
