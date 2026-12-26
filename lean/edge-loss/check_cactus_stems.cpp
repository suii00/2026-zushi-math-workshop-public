// A path consisting of bridges from the apex to the root. See CactusStems.md.
#define CHECK_CACTUS_LOCAL
#include "check_cactus_all.cpp"

namespace {
bool nonsingleton(const Profile &p) { return p.v[0] == missing; }

struct Certificate {
    const Family &f;
    Family extra;
    bool generating = true;
    size_t coarse = 0, refined = 0, further = 0;

    explicit Certificate(const Family &cacti) : f(cacti) {}

    // A heuristic only for building the candidate family. The second pass
    // checks the actual family and does not use any of these indices.
    bool promising(const Profile &p) const {
        static const vector<vector<int>> tests = {
            {486,73,486,188,486}, {486,486,188,486,188,486}, {486,142,486,188,486}, {486}, {486,188,486},
            {78,486,188,486}, {486,194,486}, {188,486,188,486}, {188,486,190,486}, {188,486,486,486},
            {194,486,486,486}, {188,486,116,486,188,486}
        };
        if (!good(p)) return false;
        for (const auto &row : tests) {
            auto z = p;
            for (int k : row) z = merge_at_root(f.at(k),z);
            if (!good(z)) return false;
        }
        return true;
    }

    bool covered(const Profile &z) const { return covers(f,z) || covers(extra,z); }

    bool accept(const Profile &z, bool may_refine = false) {
        if (covered(z)) return true;
        if (!generating || (may_refine && !promising(z))) return false;
        add_ac(extra,z);
        return true;
    }

    // H-q has one component S with the other contacts. We have h = 0.
    // The edge qv into S is unique, or v is incident with a bridge in S.
    bool revisit(const Profile &q, int r, const Profile &z) {
        ++further;
        auto e = leaf();
        Family alt, edge;
        for (const auto &v : f) if (nonsingleton(v)) {
            auto j = merge_at_root(q,v);
            if (!j.t) add_ac(alt,lift_B(merge_at_root(e,j),1-r));
        }
        for (const auto &u : f) for (const auto &v : f)
            add_ac(edge,merge_at_root(u,v));
        for (const auto &v : edge) {
            auto j = merge_at_root(q,v);
            add_ac(alt,lift_B(merge_at_root(e,lift_B(j,j.t)),1-r));
        }
        for (const auto &v : alt) if (!accept(max_v(z,v,z.t))) return false;
        return true;
    }

    bool at_contact(const Family &inner, Family &residual) {
        auto e = leaf();
        for (int a : {0,1}) for (int r : {0,1}) for (int h = 0; h <= a; ++h) {
            int delta = (1-r)*(1-h);
            Family b;
            for (const auto &p : f) if (p.t == h && nonsingleton(p))
                add_ac(b,lift_B(merge_at_root(e,p),delta));
            for (const auto &q : f) if (q.t == a) {
                Family first, third;
                for (const auto &v : inner) if (v.t == r) {
                    auto w = merge_at_root(v,drop_full(q));
                    w = max_v(w,shift_v(merge_at_root(v,q),-2),w.t);
                    add_ac(first,shift_v(w,a*delta));
                }
                for (const auto &v : f) if (nonsingleton(v)) {
                    auto j = merge_at_root(q,v);
                    if (j.t < h) continue;
                    j = lift_B(j,j.t-h);
                    add_ac(third,lift_B(merge_at_root(e,j),delta));
                }
                for (const auto &w : first) for (const auto &y : b) {
                    auto z = max_v(w,y,r*(1-h));
                    ++coarse;
                    if (accept(z,true)) continue;
                    ++refined;
                    if (third.empty()) return false;
                    for (const auto &v : third) {
                        auto t = max_v(z,v,z.t);
                        if (accept(t,true)) continue;
                        if (h) add_ac(residual,t);
                        else if (!revisit(q,r,t)) return false;
                    }
                }
            }
        }
        return true;
    }

    bool start() {
        coarse = refined = further = 0;
        auto e = leaf();
        Family inner, branches, dropped, left, residual;
        for (const auto &v : f) {
            if (nonsingleton(v)) for (int r = 0; r <= 1-v.t; ++r)
                add_ac(inner,lift_B(merge_at_root(e,v),1-v.t-r));
            add_ac(branches,merge_at_root(e,lift_B(v,v.t)));
            add_ac(dropped,drop_full(v));
        }
        if (!at_contact(inner,residual)) return false;
        cout << "contact pairs " << coarse << " refined " << refined
             << " revisited " << further << " residual " << residual.size() << '\n';

        // Here h = 1. The cut beyond the leaf, or one of the
        // local alternatives if a leaf cut is not available.
        auto combine = [&](const Profile &z) {
            if (covered(z)) return true;
            for (const auto &w : residual)
                if (!accept(max_v(z,w,0))) return false;
            return true;
        };
        for (const auto &q : branches) for (const auto &v : inner) {
            auto z = merge_at_root(v,q);
            if (!accept(z,true) && !combine(z)) return false;
        }
        auto direct = [&](const Profile &p) {
            return combine(lift_B(merge_at_root(e,p),1-p.t));
        };
        for (const auto &p : f) {
            if (nonsingleton(p)) {
                if (!direct(merge_at_root(e,merge_at_root(p,e)))) return false;
            } else if (!direct(merge_at_root(merge_at_root(e,e),e))) return false;
            if (p.t) for (const auto &q : dropped) add_ac(left,merge_at_root(p,q));
        }
        for (const auto &u : f) if (u.t && nonsingleton(u))
            for (const auto &v : f) if (!v.t)
                if (!direct(merge_at_root(u,v))) return false;
        for (const auto &u : left) for (const auto &v : f) if (!v.t) {
            auto j = merge_at_root(u,v);
            j.t = 1;
            if (!direct(j)) return false;
        }

        // More than one component at the apex.
        size_t multi = 0;
        for (const auto &p : f) if (nonsingleton(p))
            for (const auto &q : f) if (nonsingleton(q)) {
                auto v = merge_at_root(p,q);
                for (int d = 0; d <= v.t; ++d) {
                    if (!accept(lift_B(v,d))) return false;
                    ++multi;
                }
            }
        cout << "disconnected " << multi << " extra " << extra.size() << endl;
        return true;
    }

    bool close() {
        Family prev;
        for (;;) {
            auto cur = extra;
            for (const auto &v : cur) if (!covers(prev,v))
                for (const auto &u : f) {
                    auto z = merge_at_root(u,v);
                    if (!good(z) || !accept(z)) return false;
                }
            if (all_of(extra.begin(),extra.end(),
                       [&](const auto &p) { return covers(cur,p); })) break;
            prev = std::move(cur);
        }
        return true;
    }

    bool verify() {
        generating = false;
        if (!start()) return false;
        size_t pairs = 0;
        for (const auto &v : extra) {
            if (!good(v)) return false;
            for (const auto &u : f) {
                if (!covered(merge_at_root(u,v))) return false;
                ++pairs;
            }
        }
        cout << "verified stem pairs " << pairs << '\n';
        return true;
    }
};
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    sort(f.begin(),f.end(),[](const auto &a,const auto &b) {
        return tie(a.t,a.v) < tie(b.t,b.v);
    });
    Certificate c(f);
    return c.start() && c.close() && c.verify() ? 0 : 1;
}
