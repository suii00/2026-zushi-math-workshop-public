// Rooted cacti. See CactusAll.md. The earlier certificate runs in full.
#define CHECK_CACTUS_ALL
#include "check_cactus_ears.cpp"

namespace {
Profile count_cycle(const Profile &p) { return p; }
}
#include "cactus_intervals.hpp"

namespace {
bool strict_cycle_root(const Family &f) {
    Family dropped, left;
    for (const auto &q : f) {
        if (!q.t && !q.good1()) return false;
        add_ac(dropped,drop_full(q));
    }
    for (const auto &p : f) if (p.t)
        for (const auto &q : dropped) add_ac(left,merge_at_root(p,q));
    size_t checks = 0;
    for (const auto &p : left) for (const auto &r : f) if (!r.t) {
        if (!merge_at_root(p,r).good1()) return false;
        ++checks;
    }
    cout << "mandatory_cycle_root " << checks << '\n';
    return true;
}
} // namespace

int check_cactus_all(Family &f) {
    if (check_cactus_ears(f)) return 1;
    Cycles cycles(f,f);
    return cycles.check() && strict_cycle_root(f) ? 0 : 1;
}

#ifndef CHECK_CACTUS_LOCAL
int main() {
    Family f;
    return check_cactus_all(f);
}
#endif
