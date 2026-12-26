// Standalone certified proof of the unicyclic component bound:
//   1. Root on cycle (r = 0):  5 * d(B_0, v_0) <= |B_0| - 1  (77,760 pairs).
//   2. Arbitrary root (r >= 0): 5 * d(A, x) <= |A|           (3,912 profiles).
//
// Uses only the 270 rooted-tree profiles of TreeCost.md and monotone
// profile operations (cut-edge merge, root-empty restriction, two-jump
// cycle-edge resolution, alpha-drop shift, and pointwise max on B_0).

#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using namespace std;
constexpr int W = 16, S = 2 * W, N = S + 6, missing = -1000;
const array<string, W> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC"
};
const array<pair<string, string>, N - S> saved = {{
    {"D", "U_"}, {"D", "UC"}, {"D", "UCU_"},
    {"U_", "DD"}, {"U_", "DL"}, {"U_", "DL_"}
}};
array<int, W> fee{};
array<pair<int, int>, N - S> slots{};

int index_of(string s) {
    bool empty_root = s.ends_with('_');
    if (empty_root) s.pop_back();
    auto it = find(words.begin(), words.end(), s);
    assert(it != words.end());
    return 2 * static_cast<int>(it - words.begin()) + empty_root;
}

set<string> expand(string w, size_t limit) {
    set<string> all;
    vector<string> todo{w};
    while (!todo.empty()) {
        string a = todo.back();
        todo.pop_back();
        if (!all.insert(a).second || a.size() + 2 > limit) continue;
        for (size_t i = 0; i <= a.size(); ++i) {
            auto insert_loop = [&](bool full) {
                todo.push_back(a.substr(0, i) + (full ? "DC" : "CD") + a.substr(i));
            };
            insert_loop(i == 0 || a[i - 1] == 'C');
            if (i < a.size()) insert_loop(a[i] != 'C');
        }
    }
    return all;
}

using Triple = array<int, 3>;
using Double = array<int, 5>;
vector<Triple> single_rules;
vector<Double> double_rules;

void join(const string &a, const string &b, string c, int i, int j,
          set<Triple> &rules) {
    if (a.size() < b.size() || c.size() + a.size() - b.size() > 4) return;
    if (b.empty()) {
        c += a;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it - words.begin()), i, j});
        return;
    }
    join(a.substr(1), b, c + a[0], i, j, rules);
    const string pair_s = a.substr(0, 1) + b[0];
    if (pair_s == "DD") c += 'U';
    else if (pair_s == "DC") c += 'L';
    else if (pair_s != "CU" && pair_s != "DL" && pair_s != "LD" && pair_s != "UC") return;
    join(a.substr(1), b.substr(1), c, i, j, rules);
}

void build_rules() {
    array<set<string>, W> left, right;
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i], 10);
        right[i] = expand(words[i], 6);
        for (char letter : words[i])
            fee[i] += letter == 'U' ? -5 : letter == 'D' ? 0 : 5;
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i)
        for (int j = 0; j < W; ++j)
            for (auto &a : left[i])
                for (auto &b : right[j])
                    join(a, b, "", i, j, rules);

    array<vector<pair<int, int>>, S> inputs;
    for (auto [k, i, j] : rules) {
        inputs[2 * k].push_back({2 * i + 1, 2 * j});
        inputs[2 * k].push_back({2 * i, 2 * j + 1});
        inputs[2 * k + 1].push_back({2 * i + 1, 2 * j});
    }
    for (int k = 0; k < S; ++k)
        for (auto [i, j] : inputs[k])
            single_rules.push_back({k, i, j});
    map<pair<int, int>, int> ids;
    for (int k = S; k < N; ++k) {
        auto [a, b] = saved[k - S];
        int x = index_of(a), y = index_of(b);
        slots[k - S] = minmax(x, y);
        ids.emplace(slots[k - S], k);
    }
    auto encode = [&](int x, int y) -> pair<int, int> {
        auto it = ids.find(minmax(x, y));
        if (it != ids.end()) return {it->second, -1};
        return minmax(x, y);
    };
    set<Double> pairs;
    for (int k = 0; k < N; ++k) {
        auto [i, j] = k < S ? pair{k, k} : slots[k - S];
        for (auto [x1, y1] : inputs[i])
            for (auto [x2, y2] : inputs[j]) {
                auto [a, b] = encode(x1, x2);
                auto [c, d] = encode(y1, y2);
                if (b < 0 || d < 0) pairs.insert({k, a, b, c, d});
            }
    }
    double_rules.assign(pairs.begin(), pairs.end());
}

struct Profile {
    int t = 0;
    array<int, N> v;
    Profile() { v.fill(missing); }
    int total(int i, int j) const {
        if (j < 0) return v[i];
        if (v[i] == missing || v[j] == missing) return missing;
        return v[i] + v[j];
    }
    void normalize() {
        for (int k = S; k < N; ++k) {
            auto [i, j] = slots[k - S];
            v[k] = max(v[k], total(i, j));
        }
        for (int i = 0; i < N; ++i) {
            int scale = i < S ? 1 : 2;
            v[i] = v[i] < -16 * scale ? missing : min(v[i], 8 * scale);
        }
    }
    bool good1_single() const {
        for (int i = 0; i < W; ++i)
            if (v[2 * i] > fee[i]) return true;
        return false;
    }
    bool good1() const {
        if (good1_single()) return true;
        for (int k = S; k < N; ++k) {
            auto [i, j] = slots[k - S];
            if (v[k] > fee[i / 2] + fee[j / 2]) return true;
        }
        return false;
    }
    bool good0_single() const {
        for (int i = 0; i < W; ++i)
            if (v[2 * i] != missing && v[2 * i] >= fee[i]) return true;
        return false;
    }
};

Profile leaf() {
    Profile p;
    p.t = 1;
    p.v[index_of("")] = p.v[index_of("DC")] = 1;
    p.v[index_of("D")] = p.v[index_of("D_")] = -4;
    p.normalize();
    return p;
}

Profile merge_at_root(const Profile &x, const Profile &y) {
    Profile z;
    z.t = x.t * (1 - y.t);
    int bonus = 5 * x.t * y.t;
    for (auto [k, i, j] : single_rules) {
        if (x.v[i] == missing || y.v[j] == missing) continue;
        z.v[k] = max(z.v[k], x.v[i] + y.v[j] + bonus);
    }
    for (auto [k, a, b, c, d] : double_rules) {
        int left = x.total(a, b), right = y.total(c, d);
        if (left == missing || right == missing) continue;
        int bound = left + right + 2 * bonus;
        if (k < S) bound = (bound + (bound > 0)) / 2;
        z.v[k] = max(z.v[k], bound);
    }
    z.normalize();
    return z;
}

inline bool weaker(const Profile &a, const Profile &b) {
    if (a.t != b.t) return false;
    for (int i = 0; i < N; ++i) if (a.v[i] > b.v[i]) return false;
    return true;
}

inline bool weaker_v(const Profile &a, const Profile &b) {
    for (int i = 0; i < N; ++i) if (a.v[i] > b.v[i]) return false;
    return true;
}

bool covers(const vector<Profile> &fam, const Profile &z) {
    for (const auto &p : fam) if (weaker(p, z)) return true;
    return false;
}

bool covers_v(const vector<Profile> &fam, const Profile &z) {
    for (const auto &p : fam) if (weaker_v(p, z)) return true;
    return false;
}

vector<Profile> find_tree_family() {
    struct Cand : Profile { int born; };
    vector<Cand> cur{{leaf(), 0}};
    for (int round = 0;; ++round) {
        auto next = cur;
        bool changed = false;
        for (auto &x : cur)
            for (auto &y : cur) {
                if (x.born != round && y.born != round) continue;
                auto z = merge_at_root(x, y);
                if (any_of(next.begin(), next.end(), [&](auto &p) { return weaker(p, z); }))
                    continue;
                erase_if(next, [&](auto &p) { return weaker(z, p); });
                next.push_back({z, round + 1});
                changed = true;
            }
        if (!changed) return {cur.begin(), cur.end()};
        cur.swap(next);
    }
}

Profile drop_full(const Profile &p) {
    Profile q;
    q.t = p.t;
    for (int i = 0; i < W; ++i) {
        if (p.v[2 * i + 1] != missing) {
            q.v[2 * i + 1] = p.v[2 * i + 1];
            q.v[2 * i] = q.v[2 * i + 1];
        }
    }
    assert(saved[5].first == "U_" && saved[5].second == "DL_");
    if (p.v[S + 5] != missing) q.v[S + 5] = p.v[S + 5];
    q.normalize();
    return q;
}

Profile lift_B(const Profile &tb, int delta) {
    Profile q;
    q.t = tb.t - delta;
    for (int i = 0; i < W; ++i) {
        if (tb.v[2 * i + 1] != missing) {
            q.v[2 * i + 1] = tb.v[2 * i + 1] + 5 * delta;
            q.v[2 * i] = max(q.v[2 * i], q.v[2 * i + 1]);
        }
        if (tb.v[2 * i] != missing)
            q.v[2 * i] = max(q.v[2 * i], tb.v[2 * i] - 10 + 5 * delta);
    }
    for (int k = S; k < N; ++k) {
        if (tb.v[k] == missing) continue;
        auto [a, b] = slots[k - S];
        int loss = ((a % 2 == 0) ? 10 : 0) + ((b % 2 == 0) ? 10 : 0);
        q.v[k] = max(q.v[k], tb.v[k] - loss + 10 * delta);
    }
    q.normalize();
    return q;
}

Profile shift_v(const Profile &p, int delta) {
    if (delta == 0) return p;
    Profile q;
    q.t = p.t;
    for (int i = 0; i < N; ++i) {
        int scale = i < S ? 1 : 2;
        if (p.v[i] != missing) q.v[i] = p.v[i] + 5 * delta * scale;
    }
    q.normalize();
    return q;
}

Profile max_v(const Profile &a, const Profile &b, int t_out) {
    Profile z;
    z.t = t_out;
    for (int i = 0; i < N; ++i) z.v[i] = max(a.v[i], b.v[i]);
    z.normalize();
    return z;
}

void add_antichain(vector<Profile> &vec, const Profile &p) {
    if (any_of(vec.begin(), vec.end(), [&](auto &q) { return weaker(q, p); })) return;
    erase_if(vec, [&](auto &q) { return weaker(p, q); });
    vec.push_back(p);
}

void add_antichain_v(vector<Profile> &vec, const Profile &p) {
    if (any_of(vec.begin(), vec.end(), [&](auto &q) { return weaker_v(q, p); })) return;
    erase_if(vec, [&](auto &q) { return weaker_v(p, q); });
    vec.push_back(p);
}

vector<Profile> close_under_stems(const vector<Profile> &init,
                                  const vector<Profile> &trees) {
    struct Cand : Profile { int born; };
    vector<Cand> cur;
    for (auto &p : init) cur.push_back({p, 0});
    for (int round = 0;; ++round) {
        auto next = cur;
        bool changed = false;
        for (auto &u : cur) {
            if (u.born != round) continue;
            for (auto &tr : trees) {
                auto z = merge_at_root(tr, u);
                if (any_of(next.begin(), next.end(), [&](auto &q) { return weaker(q, z); }))
                    continue;
                erase_if(next, [&](auto &q) { return weaker(z, q); });
                next.push_back({z, round + 1});
                changed = true;
            }
        }
        cur.swap(next);
        if (!changed) return {cur.begin(), cur.end()};
    }
}

} // namespace

static int verify_unicyclic_all(vector<Profile> *out) {
    build_rules();
    auto trees = find_tree_family();
    int T = static_cast<int>(trees.size());
    if (T != 270) return 1;
    if (!weaker(trees[0], leaf()) || !weaker(leaf(), trees[0])) return 1;
    if (trees[0].v[index_of("")] != 1) return 1;
    for (int i = 1; i < T; ++i)
        if (trees[i].v[index_of("")] != missing) return 1;

    // 1. Certify T_270 closure.
    if (!covers(trees, leaf())) return 1;
    for (auto &x : trees) {
        if (!x.good1()) return 1;
        for (auto &y : trees)
            if (!covers(trees, merge_at_root(x, y))) return 1;
    }

    // 2. Certify root-on-cycle bound: 5 * d(B_0, v_0) <= |B_0| - 1.
    vector<Profile> df_of(T), df_set;
    for (int i = 0; i < T; ++i) {
        df_of[i] = drop_full(trees[i]);
        add_antichain(df_set, df_of[i]);
    }
    for (int i = 0; i < T; ++i)
        if (!covers(df_set, df_of[i])) return 1;

    vector<Profile> L_set;
    for (int i0 = 0; i0 < T; ++i0)
        for (int i1 = 0; i1 < T; ++i1)
            add_antichain(L_set, merge_at_root(trees[i0], df_of[i1]));
    for (auto &t0 : trees)
        for (auto &d : df_set)
            if (!covers(L_set, merge_at_root(t0, d))) return 1;

    size_t cycle_root_pairs = 0;
    for (auto &l : L_set)
        for (auto &r : trees) {
            auto z = merge_at_root(l, r);
            if (!z.good1_single()) return 1;
            cycle_root_pairs++;
        }

    // 3. Build intermediate antichains for general unicyclic bound 5 * d(A, x) <= |A|.
    vector<vector<Profile>> Q_set(T);
    for (int i1 = 0; i1 < T; ++i1)
        for (int ir = 0; ir < T; ++ir)
            add_antichain(Q_set[i1], merge_at_root(trees[i1], trees[ir]));

    vector<vector<Profile>> PA_tR0(L_set.size()), PA_tR1(L_set.size()), PA_all(L_set.size());
    for (size_t lid = 0; lid < L_set.size(); ++lid) {
        for (int ir = 0; ir < T; ++ir) {
            auto z = merge_at_root(L_set[lid], trees[ir]);
            add_antichain_v(PA_all[lid], z);
            if (trees[ir].t == 0) add_antichain_v(PA_tR0[lid], z);
            else add_antichain_v(PA_tR1[lid], z);
        }
    }

    vector<Profile> B0_init;
    auto c3_pure = max_v(
        shift_v(merge_at_root(merge_at_root(trees[0], df_of[0]), trees[0]), 1),
        lift_B(merge_at_root(trees[0], merge_at_root(trees[0], trees[0])), 1),
        0);
    add_antichain(B0_init, c3_pure);

    vector<vector<int>> L_cover_id(T, vector<int>(T, -1));
    for (int i0 = 0; i0 < T; ++i0) {
        for (int i1 = 0; i1 < T; ++i1) {
            auto l_exact = merge_at_root(trees[i0], df_of[i1]);
            for (size_t k = 0; k < L_set.size(); ++k) {
                if (weaker(L_set[k], l_exact)) {
                    L_cover_id[i0][i1] = static_cast<int>(k);
                    break;
                }
            }
            if (L_cover_id[i0][i1] < 0) return 1;
        }
    }

    // Case I: (i0, i1) != (0, 0).
    for (int i0 = 0; i0 < T; ++i0) {
        for (int i1 = 0; i1 < T; ++i1) {
            if (i0 == 0 && i1 == 0) continue;
            int lid = L_cover_id[i0][i1];
            vector<Profile> PBs_d0_t0, PBs_d0_t1, PBs_d1_t0;
            for (auto &q : Q_set[i1]) {
                auto tb = merge_at_root(trees[i0], q);
                auto d0 = lift_B(tb, 0);
                if (d0.t == 0) add_antichain(PBs_d0_t0, d0);
                else add_antichain(PBs_d0_t1, d0);
                if (tb.t == 1) add_antichain(PBs_d1_t0, lift_B(tb, 1));
            }
            for (auto &pa : PA_all[lid])
                for (auto &pb : PBs_d0_t0)
                    add_antichain(B0_init, max_v(pa, pb, 0));
            for (auto &pa : PA_tR0[lid])
                for (auto &pb : PBs_d0_t1)
                    add_antichain(B0_init, max_v(pa, pb, 1));
            int dA = (trees[i0].t == 1 && trees[i1].t == 1) ? 1 : 0;
            const auto &pa_d1 = (trees[i0].t == 1 && trees[i1].t == 1) ? PA_tR1[lid] : PA_all[lid];
            for (auto &pa : pa_d1) {
                auto pas = shift_v(pa, dA);
                for (auto &pb : PBs_d1_t0)
                    add_antichain(B0_init, max_v(pas, pb, 0));
            }
        }
    }

    // Case II: l >= 4 and T_0 = T_1 = T_{l-1} = leaf.
    auto L00 = merge_at_root(trees[0], df_of[0]);
    vector<Profile> PA_c2_all, PA_c2_tR0, PA_c2_tR1;
    for (int ir = 0; ir < T; ++ir) {
        auto R = merge_at_root(trees[0], trees[ir]);
        auto z = merge_at_root(L00, R);
        add_antichain_v(PA_c2_all, z);
        if (R.t == 0) add_antichain_v(PA_c2_tR0, z);
        else add_antichain_v(PA_c2_tR1, z);
    }
    vector<Profile> PB_c2_d0_t0, PB_c2_d0_t1, PB_c2_d1_t0;
    for (int iq = 1; iq < T; ++iq) {
        auto q = merge_at_root(trees[0], trees[iq]);
        auto tb = merge_at_root(trees[0], q);
        auto d0 = lift_B(tb, 0);
        if (d0.t == 0) add_antichain(PB_c2_d0_t0, d0);
        else add_antichain(PB_c2_d0_t1, d0);
        if (tb.t == 1) add_antichain(PB_c2_d1_t0, lift_B(tb, 1));
    }
    for (auto &pa : PA_c2_all)
        for (auto &pb : PB_c2_d0_t0)
            add_antichain(B0_init, max_v(pa, pb, 0));
    for (auto &pa : PA_c2_tR0)
        for (auto &pb : PB_c2_d0_t1)
            add_antichain(B0_init, max_v(pa, pb, 1));
    for (auto &pa : PA_c2_tR1) {
        auto pas = shift_v(pa, 1);
        for (auto &pb : PB_c2_d1_t0)
            add_antichain(B0_init, max_v(pas, pb, 0));
    }

    // 4. Close under arbitrary stems and run direct end-to-end verification.
    auto U = close_under_stems(B0_init, trees);
    array<vector<Profile>, 2> U_by_t;
    for (auto &u : U) U_by_t[u.t].push_back(u);

    for (int i1 = 0; i1 < T; ++i1)
        for (int ir = 0; ir < T; ++ir)
            if (!covers(Q_set[i1], merge_at_root(trees[i1], trees[ir]))) return 1;
    for (int i0 = 0; i0 < T; ++i0)
        for (int i1 = 0; i1 < T; ++i1)
            if (!weaker(L_set[L_cover_id[i0][i1]], merge_at_root(trees[i0], df_of[i1])))
                return 1;
    for (size_t lid = 0; lid < L_set.size(); ++lid) {
        for (int ir = 0; ir < T; ++ir) {
            auto z = merge_at_root(L_set[lid], trees[ir]);
            if (!covers_v(PA_all[lid], z)) return 1;
            if (trees[ir].t == 0 && !covers_v(PA_tR0[lid], z)) return 1;
            if (trees[ir].t == 1 && !covers_v(PA_tR1[lid], z)) return 1;
        }
    }
    for (int ir = 0; ir < T; ++ir) {
        auto R = merge_at_root(trees[0], trees[ir]);
        auto z = merge_at_root(L00, R);
        if (!covers_v(PA_c2_all, z)) return 1;
        if (R.t == 0 && !covers_v(PA_c2_tR0, z)) return 1;
        if (R.t == 1 && !covers_v(PA_c2_tR1, z)) return 1;
    }
    for (int iq = 1; iq < T; ++iq) {
        auto tb = merge_at_root(trees[0], merge_at_root(trees[0], trees[iq]));
        auto d0 = lift_B(tb, 0);
        if (d0.t == 0 && !covers(PB_c2_d0_t0, d0)) return 1;
        if (d0.t == 1 && !covers(PB_c2_d0_t1, d0)) return 1;
        if (tb.t == 1 && !covers(PB_c2_d1_t0, lift_B(tb, 1))) return 1;
    }

    size_t base_checks = 0;
    if (!covers(U_by_t[0], c3_pure)) return 1;
    base_checks++;
    for (int i0 = 0; i0 < T; ++i0) {
        for (int i1 = 0; i1 < T; ++i1) {
            if (i0 == 0 && i1 == 0) continue;
            int lid = L_cover_id[i0][i1];
            vector<Profile> PBs_d0_t0, PBs_d0_t1, PBs_d1_t0;
            for (auto &q : Q_set[i1]) {
                auto tb = merge_at_root(trees[i0], q);
                auto d0 = lift_B(tb, 0);
                if (d0.t == 0) add_antichain(PBs_d0_t0, d0);
                else add_antichain(PBs_d0_t1, d0);
                if (tb.t == 1) add_antichain(PBs_d1_t0, lift_B(tb, 1));
            }
            for (auto &q : Q_set[i1]) {
                auto tb = merge_at_root(trees[i0], q);
                auto d0 = lift_B(tb, 0);
                if (d0.t == 0 && !covers(PBs_d0_t0, d0)) return 1;
                if (d0.t == 1 && !covers(PBs_d0_t1, d0)) return 1;
                if (tb.t == 1 && !covers(PBs_d1_t0, lift_B(tb, 1))) return 1;
            }
            for (auto &pa : PA_all[lid])
                for (auto &pb : PBs_d0_t0) {
                    if (!covers(U_by_t[0], max_v(pa, pb, 0))) return 1;
                    base_checks++;
                }
            for (auto &pa : PA_tR0[lid])
                for (auto &pb : PBs_d0_t1) {
                    if (!covers(U_by_t[1], max_v(pa, pb, 1))) return 1;
                    base_checks++;
                }
            int dA = (trees[i0].t == 1 && trees[i1].t == 1) ? 1 : 0;
            const auto &pa_d1 = (trees[i0].t == 1 && trees[i1].t == 1) ? PA_tR1[lid] : PA_all[lid];
            for (auto &pa : pa_d1) {
                auto pas = shift_v(pa, dA);
                for (auto &pb : PBs_d1_t0) {
                    if (!covers(U_by_t[0], max_v(pas, pb, 0))) return 1;
                    base_checks++;
                }
            }
        }
    }
    for (auto &pa : PA_c2_all)
        for (auto &pb : PB_c2_d0_t0) {
            if (!covers(U_by_t[0], max_v(pa, pb, 0))) return 1;
            base_checks++;
        }
    for (auto &pa : PA_c2_tR0)
        for (auto &pb : PB_c2_d0_t1) {
            if (!covers(U_by_t[1], max_v(pa, pb, 1))) return 1;
            base_checks++;
        }
    for (auto &pa : PA_c2_tR1) {
        auto pas = shift_v(pa, 1);
        for (auto &pb : PB_c2_d1_t0) {
            if (!covers(U_by_t[0], max_v(pas, pb, 0))) return 1;
            base_checks++;
        }
    }

    size_t cnt_good1 = 0, cnt_eq0 = 0;
    for (auto &u : U) {
        if (!u.good0_single()) return 1;
        if (u.good1()) cnt_good1++;
        else cnt_eq0++;
    }
    size_t stem_pairs = 0;
    for (auto &tr : trees)
        for (auto &u : U) {
            auto z = merge_at_root(tr, u);
            if (!covers(U_by_t[z.t], z)) return 1;
            stem_pairs++;
        }

    if (out) *out = U;
    cout << "cycle_root df_set=" << df_set.size()
         << " L_set=" << L_set.size()
         << " pairs=" << cycle_root_pairs << '\n';
    cout << "general B0_init=" << B0_init.size()
         << " U=" << U.size()
         << " good1=" << cnt_good1
         << " eq0=" << cnt_eq0
         << " base_checks=" << base_checks
         << " stem_pairs=" << stem_pairs << '\n';
    return 0;
}

int main() {
    return verify_unicyclic_all(nullptr);
}
