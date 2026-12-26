// A tree with one additional vertex joined to arbitrarily many contacts. Use the profile algebra of UnicyclicAll.md.
// The unicyclic classification itself is not needed.
#include <stdexcept>
#define main unicyclic_main
#include "check_unicyclic_all.cpp"
#undef main

namespace {
using Family = vector<Profile>;
void require(bool b) {
    if (!b) throw runtime_error("certificate check failed");
}

Profile attach(const Profile &root, const Profile &h, int t) {
    Profile q = merge_at_root(root, h);
    require(0 <= t && t <= q.t);
    return lift_B(q, q.t - t);
}

struct Cases {
    const Family &trees;
    Family inner;
    size_t bare = 0, decorated = 0;
    explicit Cases(const Family &f) : trees(f) {
        // A bare root joined to two or more vertices of a tree.
        // Deleting the root leaves at least two vertices.
        for (size_t j = 1; j < f.size(); ++j) {
            for (int t = 0; t <= 1 - f[j].t; ++t)
                add_antichain(inner, attach(f[0],f[j],t));
        }
    }

    template<class Visit> void generate(Visit visit) {
        bare = decorated = 0;
        // A nontrivial tree at p.
        for (size_t i = 1; i < trees.size(); ++i)
            for (size_t j = 1; j < trees.size(); ++j)
                for (int k = 0; k <= trees[i].t * (1 - trees[j].t); ++k) {
                    visit(attach(trees[i],trees[j],k));
                    ++decorated;
                }
        // Trivial tree at p. Group the alternatives by alpha data.
        Family left[2][2], right[2][2];
        for (auto &q : trees) {
            auto empty = drop_full(q);
            for (auto &r : inner)
                add_antichain(left[q.t][r.t], merge_at_root(r, empty));
        }
        for (size_t i = 1; i < trees.size(); ++i) {
            auto &h = trees[i];
            for (int k = 0; k <= 1; ++k)
                add_antichain(right[k][h.t],attach(trees[0], h, k * (1 - h.t)));
        }
        for (auto &q : trees) {
            auto empty = drop_full(q);
            for (auto &r : inner)
                require(covers(left[q.t][r.t], merge_at_root(r, empty)));
        }
        for (size_t i = 1; i < trees.size(); ++i) {
            auto &h = trees[i];
            for (int k = 0; k <= 1; ++k)
                require(covers(right[k][h.t], attach(trees[0], h, k * (1 - h.t))));
        }
        for (int a : {0,1}) for (int r : {0,1}) for (int h = 0; h <= a; ++h)
            for (auto &x : left[a][r]) {
                auto first = shift_v(x, a * (1 - r) * (1 - h));
                for (auto &y : right[r][h]) {
                    visit(max_v(first, y, r * (1 - h)));
                    ++bare;
                }
            }
    }
};

// Generate a possible family by depth-first search. The subsequent
// verification is independent of the search order and stopping rule.
struct Search {
    Family family, path;
    void insert(const Profile &p) {
        if (covers(family,p) || covers(path,p)) return;
        require(p.good0_single());
        path.push_back(p);
        for (auto &q : trees) insert(merge_at_root(q, p));
        path.pop_back();
        add_antichain(family,p);
    }
    const Family &trees;
};
} // namespace

static Family verify_branches(bool include_triangle) {
    build_rules();
    auto trees = find_tree_family();
    require(trees.size() == 270 && trees[0].v[0] == 1);
    require(weaker(trees[0],leaf()) && weaker(leaf(),trees[0]));
    for (size_t i = 0; i < trees.size(); ++i) {
        if (i > 0) require(trees[i].v[0] == missing);
        for (auto &b : trees)
            require(covers(trees,merge_at_root(trees[i],b)));
    }
    Cases cases(trees);
    Search search{{},{},trees};
    cases.generate([&](const Profile &p){ search.insert(p); });
    auto triangle = max_v(
        shift_v(merge_at_root(merge_at_root(leaf(),drop_full(leaf())),leaf()),1),
        lift_B(merge_at_root(leaf(),merge_at_root(leaf(),leaf())),1),0);
    if (include_triangle) search.insert(triangle);
    auto &fam = search.family;
    if (include_triangle) require(covers(fam,triangle));
    require(!fam.empty());
    // Check the actual final family, including every ordered extension.
    for (size_t i = 1; i < trees.size(); ++i)
        for (int t = 0; t <= 1 - trees[i].t; ++t)
            require(covers(cases.inner,attach(trees[0],trees[i],t)));
    cases.generate([&](const Profile &p){ require(covers(fam,p)); });
    size_t strict = 0;
    for (auto &u : fam) {
        require(u.good0_single());
        strict += u.good1_single();
        for (auto &tr : trees)
            require(covers(fam,merge_at_root(tr,u)));
    }
    cout << "inner " << cases.inner.size()
         << " decorated " << cases.decorated << " bare " << cases.bare << '\n';
    cout << "profiles " << fam.size() << " strict " << strict
         << " stem pairs " << fam.size() * trees.size() << '\n';
    return fam;
}

#ifndef CHECK_PARALLEL
int main() {
    verify_branches(false);
}
#endif
