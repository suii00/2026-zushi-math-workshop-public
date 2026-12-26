// Attach one decorated cycle to a graph handled by CactusStems.
// See LoopPath.md. Recheck all of DistantPath with the additional candidates.
#define CHECK_LOOP_PATH
#include "check_distant_path.cpp"

namespace {
struct LoopProof : PathProof {
    Family pendant, parents[3];
    size_t near_splits = 0, far_splits = 0, exceptions = 0;

    LoopProof(const Family& f, const Family& extra) : PathProof(f,extra) {
        for (const auto& p : f) add_ac(parents[nonsingleton(p) ? p.t : 2],p);
        for (const auto& y : core) for (const auto& branch : f)
            add_ac(pendant,link_at(y,branch));
        cout << "pendant " << pendant.size() << endl;
    }

    bool chosen(const Profile& z) {
        if (covers(f,z) || covers(hard,z)) return true;
        // Additional short probes for the cuts used only in this file.
        const auto e = leaf();
        auto w = link_at(e,z);
        for (int i : {144,145,190}) if (!good(link_at(e,link_at(f.at(i),w))))
            return false;
        if (!promising(z)) return false;
        add_ac(hard,z);
        return true;
    }

    // p is adjacent to y = v. The first cut at q has the same formulas
    // as before, but now S_v itself can be the graph attached at y.
    void at_y() {
        Family paid;
        for (const auto& q : f) add_ac(paid,lift_B(q,0));
        for (int type : {1,2}) {
            Family left[2], extra, via;
            for (const auto& p : parents[type]) {
                for (const auto& s : core) {
                    if (!s.t || type == 2) add_ac(left[s.t],link_at(p,s));
                }
                for (const auto& s : pendant) if (!s.t)
                    add_ac(extra,link_at(p,s));
            }
            Family direct;
            // t = 0, q optional, P a singleton.
            for (const auto& r : left[1]) for (const auto& q : paid) if (!q.t)
                add_ac(direct,link_at(r,q));
            // t = 1, cycle length at least four.
            for (const auto& r : extra) for (const auto& q : paid) {
                auto z = link_at(r,q);
                z.t = 1;
                add_ac(direct,z);
            }
            for (const auto& z : direct) use(z);
            // t = 1, triangle. H_q has bit zero, S_v has bit zero,
            // hence Q also has bit zero.
            Family triangles;
            for (const auto& r : left[0]) for (const auto& q : paid) if (!q.t)
                add_ac(triangles,link_at(r,q));
            for (const auto& z : triangles) {
                if (chosen(z)) continue;
                if (via.empty()) {
                    for (const auto& p : parents[type]) for (const auto& h : arms[0])
                        add_ac(via,lift_B(link_at(p,h),0));
                }
                for (const auto& b : via) use(max_v(z,b,1));
            }
        }
    }

    void small() {
        auto e = leaf();
        Twin twin;
        Family pairs;
        for (const auto& y : core) add_ac(pairs,twin(y));
        for (int type : {0,2}) {
            Family result;
            for (const auto& p : parents[type]) {
                for (const auto& y : core) {
                    auto z = lift_B(link_at(p,link_at(y,e)),p.t);
                    add_ac(result,max_v(cycle(p,y),z,0));
                }
                for (const auto& pair : pairs) add_ac(result,link_at(p,pair));
            }
            for (const auto& z : result) use(z);
        }
    }

    // C at u, optionally combined with B via the same decoration u.
    // If u is y, the other component is a cactus; otherwise it is in core.
    bool compare(const Family& ps, const Family& left, const Profile& u, bool is_y, int h) {
        Family first, need;
        auto reserve = reserve_at_u(u);
        for (const auto& r : left) add_ac(first,cut_at_u(r,reserve));
        for (const auto& z : first) if (!chosen(z)) need.push_back(z);
        if (need.empty()) return true;
        if (is_y) ++far_splits; else ++near_splits;
        Family hs, via;
        auto e = leaf();
        for (const auto& w : (is_y ? f : core)) if (nonsingleton(w)) {
            auto s = link_at(u,w);
            if (s.t == 1-h) add_ac(hs,link_at(e,s));
        }
        if (hs.empty()) return false;
        for (const auto& p : ps) for (const auto& v : hs)
            add_ac(via,lift_B(link_at(p,v),p.t*(1-h)));
        for (const auto& b : via) if (!chosen(b))
            for (const auto& a : need) if (!chosen(max_v(a,b,0))) return false;
        return true;
    }

    bool longer() {
        // The longer side toward q has at least three edges.
        auto e = leaf();
        for (int type : {2,0}) {
            Family left[2];
            for (const auto& p : parents[type]) for (const auto& t : core)
                add_ac(left[t.t],link_at(p,t));
            for (const auto& u : f) for (int h = 1-u.t; h <= 1; ++h)
                for (int j : {0,1}) if (!compare(parents[type],left[j],u,false,h)) {
                    if (type != 2 || nonsingleton(u) || !j) {
                        cerr << "unexpected " << type << ' ' << h << ' ' << j << endl;
                        return false;
                    }
                    ++exceptions;
                }
        }
        // Only P = Q = U = e and j = 1 can reach this point.
        auto r = reserve_at_u(e);
        Family out, reverse;
        for (const auto& y : core) if (y.t) {
            // The square p-q-u-y-p. All cuts have the same reference.
            auto a = cut_at_u(link_at(e,y),r);
            auto b = lift_B(link_at(e,link_at(e,link_at(e,y))),0);
            auto c = lift_B(link_at(e,link_at(y,link_at(e,e))),0);
            add_ac(out,max_v(max_v(a,b,0),c,0));
        }
        for (const auto& t : pendant) if (t.t)
            add_ac(out,cut_at_u(link_at(e,t),r));
        for (const auto& z : out) use(z);
        // When v is between p and y, reverse the orientation. V is a
        // singleton and j = 1, so the new h is one.
        for (const auto& a : f) add_ac(reverse,link_at(e,link_at(e,a)));
        for (const auto& y : core) if (!compare(parents[2],reverse,y,true,1)) {
            cerr << "reversed cut" << endl;
            return false;
        }
        return true;
    }

    bool loop() {
        at_y();
        small();
        if (!longer()) return false;
        for (const auto& z : hard) use(z);
        cout << "other cuts " << near_splits << ' ' << far_splits << " exceptions "
             << exceptions << " combined " << candidates.size() << endl;
        return true;
    }
};
} // namespace

int main() {
    Family f;
    if (check_cactus_all(f)) return 1;
    sort(f.begin(),f.end(),[](const auto& a,const auto& b) {
        return tie(a.t,a.v) < tie(b.t,b.v);
    });
    Certificate c(f);
    if (!c.start() || !c.close() || !c.verify()) return 1;
    LoopProof proof(f,c.extra);
    return proof.start() && proof.loop() && proof.close() ? 0 : 1;
}
