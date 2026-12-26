// See BranchingCactus.md. Reuse the profile arithmetic and cycle intervals.
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"
namespace {
Profile count_cycle(const Profile &p) { return p; }
}
#include "cactus_intervals.hpp"

namespace {
bool bare(const Profile &p) { return p.v[0] != missing; }

// A marked singleton. It contributes zero to the nominal independent
// set and must finish empty. A single D gives f = 1.
Profile mark() {
    Profile b;
    b.v[index_of("D")] = b.v[index_of("D_")] = 1;
    b.normalize();
    return b;
}

Profile two_children(const Profile &p, const Profile &q) {
    static const auto b = mark();
    auto left = merge_at_root(merge_at_root(b,p),q);
    auto right = merge_at_root(merge_at_root(b,q),p);
    return max_v(left,right,0);
}

// Generate candidates. Every operation is retested independently below.
Family candidates(const Family &paths, const Twin &twin) {
    auto f = generate(paths,twin,six());
    Family old;
    for (;;) {
        Family next = f, branches;
        bool changed = false;
        auto add = [&](const Profile &p) {
            if (covers(next,p)) return;
            add_ac(next,p);
            changed = true;
        };
        vector<bool> fresh;
        for (const auto &p : f) {
            fresh.push_back(!covers(old,p));
            add_ac(branches,twin(p));
        }
        for (size_t i = 0; i < f.size(); ++i) {
            const auto &p = f[i];
            for (size_t j = 0; j < f.size(); ++j) {
                if (!fresh[i] && !fresh[j]) continue;
                add(merge_at_root(p,f[j]));
                if (i <= j) add(two_children(p,f[j]));
            }
            for (const auto &q : branches) add(merge_at_root(p,q));
            for (const auto &q : paths) add(cycle(p,q));
        }
        if (!changed) return f;
        old = std::move(f);
        f = std::move(next);
    }
}

// In a triangle, avoid using any vertex of an attached component to repair
// a conflict. Either cut at the entry or force an endpoint to be empty.
bool triangles(const Family &f) {
    Cycles cache(f,f);
    size_t hard_pairs = 0, stars = 0;
    for (size_t i = 0; i < f.size(); ++i) for (size_t j = 0; j <= i; ++j) {
        const auto &u = f[i], &v = f[j];
        if (bare(u) && bare(v)) continue; // bare cycles checked separately
        int t = max(u.t,v.t);
        Profile arm;
        if (u.t == t) arm = max_v(arm,merge_at_root(u,lift_B(v,v.t)),t);
        if (v.t == t) arm = max_v(arm,merge_at_root(v,lift_B(u,u.t)),t);
        if (cache.joins_any_parent(arm)) continue;
        ++hard_pairs;
        for (const auto &p : f) {
            auto z = merge_at_root(p,arm);
            if (covers(f,z)) continue;
            ++stars;
            // Same two cuts, now charging the entry for possible repair.
            auto charge = [&](const Profile &a, const Profile &b) {
                auto path = merge_at_root(p,merge_at_root(a,b));
                int delta = path.t - z.t;
                if (delta < 0 || delta > 1) return false;
                z = max_v(z,lift_B(path,delta),z.t);
                return true;
            };
            if (!charge(u,v) || !charge(v,u)) return false;
            auto use = [&](const Profile &a, const Profile &b) {
                auto c = drop_full(b);
                auto left = merge_at_root(merge_at_root(p,a),c);
                auto right = merge_at_root(merge_at_root(p,c),a);
                auto q = shift_v(max_v(left,right,z.t),u.t*v.t);
                z = max_v(z,q,z.t);
            };
            use(u,v);
            use(v,u);
            if (!covers(f,z)) return false;
        }
    }
    cout << "triangle_pairs " << hard_pairs << " stars " << stars << '\n';
    return true;
}

bool verify(const Family &f, const Family &paths, const Twin &twin) {
    auto e = leaf();
    if (!covers(f,e) || !covers(paths,e)) return false;
    if (none_of(f.begin(),f.end(),bare)) return false;
    for (const auto &q : paths) if (!covers(paths,merge_at_root(e,q))) return false;
    Family branches;
    for (const auto &p : f) add_ac(branches,twin(p));
    size_t two = 0;
    if (!good(mark())) return false;
    for (const auto &p : f) {
        if (!good(p) || !covers(branches,twin(p))) return false;
        if (bare(p) && (!weaker(p,e) || !weaker(e,p))) return false;
        for (const auto &q : paths) if (!covers(f,cycle(p,q))) return false;
        for (const auto &q : branches) if (!covers(f,merge_at_root(p,q))) return false;
        if (!good(merge_at_root(mark(),p))) return false;
        for (const auto &q : f) {
            if (!covers(f,merge_at_root(p,q))) return false;
            if (&p > &q) continue;
            ++two;
            if (!covers(f,two_children(p,q))) return false;
        }
    }
    cout << "tables " << f.size() << " pairs " << f.size()*f.size()
         << " paths " << paths.size() << " twins " << branches.size()
         << " two_children " << two << '\n';
    if (!triangles(f)) return false;
    // The length-two part of this test is redundant. All triangles were
    // checked above, without the potentially unsafe opposite-edge repair.
    Cycles cycles(f,f);
    return cycles.check();
}
} // namespace

int main() {
    build_rules();
    const Twin twin;
    Family paths;
    for (auto q = leaf(); !covers(paths,q); q = merge_at_root(leaf(),q)) paths.push_back(q);
    return verify(candidates(paths,twin),paths,twin) ? 0 : 1;
}
