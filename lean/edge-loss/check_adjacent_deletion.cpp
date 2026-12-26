// The prescribed root and a neighbour leave a forest of cacti.
// See AdjacentDeletion.md.
#define main tricyclic_contact_program
#include "check_tricyclic_contact.cpp"
#undef main

int main() {
    positive_limit = 14;
    Family f;
    if (check_cactus_all(f)) return 1;
    auto e = leaf();
    auto cut = [&](const Profile &s) {
        return lift_B(merge_at_root(e,s),0);
    };
    size_t split = 0, common = 0, single = 0, attached = 0;
    for (const auto &p : f) {
        if (!p.t) {
            auto h = merge_at_root(cut(p),paid(e));
            h.t = 1;
            if (!good(cut(h))) return 1;
            ++single;
        }
        for (const auto &q : f) {
            if (!p.t) {
                auto z = lift_B(merge_at_root(p,drop_full(q)),0);
                if (!good(shift_v(z,q.t))) return 1;
                ++common;
            }
            if (!many(p) || !many(q)) continue;
            if (!good(lift_B(merge_at_root(p,paid(q)),0))) return 1;
            ++split;

            auto s = merge_at_root(p,q);
            if (!good(cut(cut(lift_B(s,s.t))))) return 1;
            ++attached;
        }
    }
    cout << "split " << split << " common " << common << " single " << single
         << " attached " << attached << '\n';
}
