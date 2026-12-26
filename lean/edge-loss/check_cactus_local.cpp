// Local bounds for CactusPrice.md. Run both builds, with and without -DRANK_PRICE.
#define CHECK_CACTUS_LOCAL
#ifdef RANK_PRICE
#include "check_cactus_rank.cpp"
constexpr int c_size = 6, c_cycle = 2, c_peg = 31;
#else
#include "check_cactus_all.cpp"
constexpr int c_size = 1, c_cycle = 0, c_peg = 5;
#endif

namespace {
// Require a single column. For W <= 2 + phi, the counts (unit, golden)
// satisfy u + g <= 3, g <= 2, and g = 2 requires u = 0.
bool enough(const Profile &p, int lower, bool vacant) {
    for (int i = 0; i < W; ++i) {
        if (p.v[2*i + vacant] < lower) continue;
        int u = 0, g = 0;
        for (char a : words[i]) {
            if (a == 'D' || a == 'C') ++g;
            else if (a == 'U' || a == 'L') ++u;
            else return false;
        }
        if (vacant) {
            if (u+g <= 3 && (g <= 1 || (g == 2 && !u))) return true;
        } else if (u+g <= 4 && g <= 2) return true;
    }
    return false;
}

bool check_local(const Family &f) {
    Family dropped, left;
    size_t optional = 0, bridges = 0, cycles = 0;
    for (const auto &p : f) {
        if (!enough(p,-c_peg*p.t,true)) return false;
        if (!p.t) {
            if (!enough(p,c_size,false)) return false;
            ++optional;
        }
        add_ac(dropped,drop_full(p));
    }
    for (const auto &q : f)
        if (!covers(dropped,drop_full(q))) return false;
    // The empty word is possible only on a singleton.
    for (const auto &p : f) if (p.t && p.v[0] == missing) {
        for (const auto &q : f) if (!q.t) {
            if (!enough(merge_at_root(p,q),c_size,false)) return false;
            ++bridges;
        }
        for (const auto &q : dropped) add_ac(left,merge_at_root(p,q));
    }
    for (const auto &p : f) if (p.t && p.v[0] == missing)
        for (const auto &q : dropped)
            if (!covers(left,merge_at_root(p,q))) return false;
    for (const auto &s : left) for (const auto &r : f) if (!r.t) {
        if (!enough(merge_at_root(s,r),c_size-c_cycle,false)) return false;
        ++cycles;
    }
    cout << "vacant " << f.size() << " optional_root " << optional
         << " bridge " << bridges << " cycle " << cycles << '\n';
    return true;
}
} // namespace

int main() {
    Family f;
#ifdef RANK_PRICE
    if (check_cactus_rank(f)) return 1;
#else
    if (check_cactus_all(f)) return 1;
#endif
    return check_local(f) ? 0 : 1;
}
