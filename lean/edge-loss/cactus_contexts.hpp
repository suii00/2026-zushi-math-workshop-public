#pragma once

// Optional extra verification for CactusUnique.md. Included in the
// anonymous namespace of check_cactus_order.cpp, after family().
struct Contexts {
    const Bounds &f;

    // For an order s, exceptions[s] must be exactly the indices that
    // fail a test in ANY of its prescribed contexts. Verify this below.
    const map<int,vector<int>> exceptions = {
        {1,{0}}, {4,{8,9}}, {5,{16}}, {6,{28}}, {11,{338}}, {12,{398}},
        {13,{443}}, {25,{1368}}, {37,{2498}}, {49,{3721}}
    };
    // All bridges failing at this order must split at the two given orders.
    const map<int,pair<int,int>,greater<int>> split = {
        {5,{1,4}}, {6,{1,5}}, {11,{6,5}}, {12,{1,11}},
        {13,{1,12}}, {25,{13,12}}, {37,{25,12}}, {49,{37,12}}
    };

    // A step attaches a fixed sibling to the variable part, keeping
    // either the variable root or the sibling root. Apply steps backwards.
    struct Step { bool keep; int sibling; };
    using Context = vector<Step>;
    array<vector<Context>,limit+1> tests;
    vector<bool> marked;

    explicit Contexts(const Bounds &family) : f(family), marked(f.size(),false) {}

    bool succeeds(Profile p, const Context &context) const {
        for (auto i = context.rbegin(); i != context.rend(); ++i) {
            const auto &q = f[i->sibling].p;
            p = i->keep ? merge_at_root(p,q) : merge_at_root(q,p);
        }
        return p.good1();
    }

    bool prepare() {
        if (limit != 49 || f.empty() || f[0].p.v[0] == missing) return false;
        for (const auto &[n,ids] : exceptions) for (int i : ids) {
            if (i >= static_cast<int>(f.size()) || f[i].n != n) return false;
            marked[i] = true;
        }
        // Restore the initial leaf. Then work downwards from order 49.
        tests[49].push_back({Step{false,0}});
        for (const auto &[n,children] : split) {
            auto [l,r] = children;
            if (l+r != n || tests[n].empty()) return false;
            for (const auto &c : tests[n]) {
                auto extend = [&](int size, bool keep, int sibling) {
                    auto d = c;
                    d.push_back({keep,sibling});
                    tests[size].push_back(std::move(d));
                };
                if (l > 1) for (int j : exceptions.at(r)) extend(l,true,j);
                if (r > 1) for (int i : exceptions.at(l)) extend(r,false,i);
            }
        }
        size_t count = 0;
        for (const auto &[n,ids] : exceptions) if (n > 1) {
            if (tests[n].empty()) return false;
            for (const auto &c : tests[n]) {
                ++count;
                for (int i = 0; i < static_cast<int>(f.size()); ++i) {
                    if (f[i].n > n || f[i].n % 2 != n % 2) continue;
                    bool exception = find(ids.begin(),ids.end(),i) != ids.end();
                    if (exception == succeeds(f[i].p,c)) return false;
                }
            }
        }
        cout << "contexts " << count << '\n';
        return true;
    }

    // Require ordinary coverage and success at order z.n. At any larger
    // order of the same parity, ordinary coverage already implies success.
    bool clean(const Bound &z) const {
        bool covered = false;
        for (size_t i = 0; i < f.size(); ++i) if (below(f[i],z)) {
            if (f[i].n < z.n || !marked[i]) return true;
            covered = true;
        }
        if (!covered) return false;
        for (const auto &c : tests[z.n]) if (!succeeds(z.p,c)) return false;
        return true;
    }

    bool check() const {
        const Twin twin;
        const Bound e{leaf(),1};
        Bounds paths, twins;
        for (Bound p = e; p.n <= limit && !has(paths,p); p = merge(e,p))
            paths.push_back(p);
        for (const auto &p : f) twins.push_back({twin(p.p),p.n+2});

        size_t bridges = 0, bare = 0, opposite = 0;
        for (size_t i = 0; i < f.size(); ++i) {
            const auto &p = f[i];
            for (size_t j = 0; j < f.size(); ++j) {
                const auto &q = f[j];
                int n = p.n+q.n;
                if (n > limit || tests[n].empty()) continue;
                auto z = merge(p,q);
                if (clean(z)) continue;
                if (!has(f,z) || !split.contains(n) || split.at(n) != pair(p.n,q.n)
                    || !marked[i] || !marked[j]) return false;
                ++bridges;
            }
            for (const auto &q : paths) {
                int n = p.n+q.n+1;
                if (n > limit || tests[n].empty()) continue;
                Bound z{cycle(p.p,q.p),n};
                if (clean(z)) continue;
                if (!has(f,z) || n != 4 || i != 0) return false;
                ++bare;
            }
            for (size_t j = 0; j < f.size(); ++j) {
                int n = p.n+twins[j].n;
                if (n > limit || tests[n].empty()) continue;
                auto z = merge(p,twins[j]);
                if (clean(z)) continue;
                if (!has(f,z) || n != 4 || i != 0 || j != 0) return false;
                ++opposite;
            }
        }
        cout << "exceptions bridges " << bridges << " bare " << bare
             << " opposite " << opposite << '\n';
        return true;
    }
};
