#pragma once

namespace {
// A letter is 2*profile_id + bit. The bit marks a selected vertex
// in a maximum independent set of the positive-weight cycle vertices.
using Row = vector<int>;
using Rows = set<Row>;

struct Cycles {
    const Family &f;
    Family attachable;
    size_t probes = 0, short_rows = 0, checks = 0;

    Cycles(const Family &family, const Family &initial) : f(family), attachable(initial) {}

    const Profile &at(int letter) const { return f[letter/2]; }

    // Nominally exclude the root from the independence-number calculation.
    // If its terminal vacancy is unknown, reserve two moves to restore
    // the cut edge after the entire cycle has been assembled.
    Profile excluded(int letter) const {
        const auto &p = at(letter);
        return count_cycle(lift_B(p,p.t));
    }

    // The full force of f-coverage is only needed AFTER adding a parent.
    bool joins_any_parent(const Profile &q) {
        if (covers(attachable,q)) return true;
        ++probes;
        for (const auto &p : f)
            if (!covers(f,merge_at_root(p,q))) return false;
        add_ac(attachable,q);
        return true;
    }

    // Read an interval from i towards j. The resulting root is at j.
    Profile arm(const Row &u, int i, int j, bool exclude_start) const {
        auto p = exclude_start ? excluded(u[i]) : at(u[i]);
        while (i != j) {
            i += i < j ? 1 : -1;
            p = merge_at_root(at(u[i]),p);
        }
        return p;
    }

    // Adjacent letters whose intervals of length one and two do not
    // already give a universal attachment. Consecutive 1s are forbidden.
    Rows pairs() {
        int n = static_cast<int>(f.size());
        vector<vector<bool>> bad(n,vector<bool>(n,false));
        for (int i = 0; i < n; ++i) {
            auto a = excluded(2*i);
            if (joins_any_parent(a)) continue;
            for (int j = 0; j < n; ++j)
                bad[i][j] = !joins_any_parent(merge_at_root(f[j],a));
        }
        Rows result;
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
            if (bad[i][j] && bad[j][i]) result.insert({2*i,2*j});
            if (bad[i][j] && f[j].t) result.insert({2*i,2*j+1});
            if (f[i].t && bad[j][i]) result.insert({2*i+1,2*j});
        }
        return result;
    }

    Rows extend(const Rows &rows, const vector<Row> &following) {
        Rows result;
        for (const auto &u : rows) for (int z : following[u.back()]) {
            Row v(u.begin()+1,u.end());
            v.push_back(z);
            if (!rows.contains(v)) continue;
            v.insert(v.begin(),u.front());
            int j = static_cast<int>(v.size()) - 1;
            if (!(v.front() & 1) && joins_any_parent(arm(v,0,j,true))) continue;
            if (!(v.back() & 1) && joins_any_parent(arm(v,j,0,true))) continue;
            result.insert(std::move(v));
        }
        return result;
    }

    // Weighted path independence number on the half-open range [i,j).
    int weight(const Row &u, int i, int j) const {
        int prev = 0, best = 0;
        for (; i < j; ++i) {
            int z = max(best,prev+at(u[i]).t);
            prev = best;
            best = z;
        }
        return best;
    }

#if defined(CHECK_CACTUS_PARITY) || CHECK_CACTUS_DENSE >= 4
    // Adding the ordinary opposite arm first can force a nonsingleton
    // left input with t=0. In that case the right input needs only this
    // restricted test. Cached negative answers only disable this shortcut.
    Family optional, declined;
    size_t shortcuts = 0;
    bool joins_optional(const Profile &q) {
        if (covers(optional,q)) return true;
        for (const auto &r : declined) if (weaker(q,r)) return false;
        for (const auto &p : f) if (!p.t && !p.singleton) {
            if (!covers(f,merge_at_root(p,q))) {
                declined.push_back(q);
                return false;
            }
        }
        add_ac(optional,q);
        return true;
    }
#endif

    // Check the whole remaining word as the interior of a cycle. The
    // entry vertex has profile p, with t_p=a. It is not a letter of u.
    bool complete(const Row &u, int a, Family *extras = nullptr) {
        int m = static_cast<int>(u.size());
        int avoid = weight(u,0,m);
        int opt = max(avoid,a+weight(u,1,m-1));
        int t = opt-avoid;
        int chosen = t;
        for (int letter : u) chosen += letter & 1;
        if (chosen != opt || (t && ((u.front() | u.back()) & 1))) return true;
        ++short_rows;
        bool exchange = m == 3 && a && at(u[0]).t && at(u[1]).t && at(u[2]).t;
#if defined(CHECK_CACTUS_PARITY) || CHECK_CACTUS_DENSE >= 4
        for (int i = 0; i < m; ++i) if (!(u[i] & 1)) {
            if ((i+1 < m && (!a || arm(u,i+1,m-1,false).t) && joins_optional(arm(u,i,0,true))) ||
                (i > 0 && (!a || arm(u,i-1,0,false).t) && joins_optional(arm(u,i,m-1,true)))) {
                ++shortcuts;
                return true;
            }
        }
#endif
        Family single;
        vector<pair<Profile,Profile>> split;
        for (int i = 0; i < m; ++i) if (exchange || !(u[i] & 1)) {
            // Exclude i. Cut either of its incident cycle edges.
            if (i == 0) single.push_back(arm(u,0,m-1,true));
            else split.emplace_back(arm(u,i-1,0,false),arm(u,i,m-1,true));
            if (i == m-1) single.push_back(arm(u,m-1,0,true));
            else split.emplace_back(arm(u,i,0,true),arm(u,i+1,m-1,false));
        }
        const Profile whole[2] = {arm(u,0,m-1,false),arm(u,m-1,0,false)};
        for (const auto &p : f) if (p.t == a) {
            ++checks;
            Profile z;
            // Each proposed profile now refers to the same independence
            // number. Set t to the TRUE value even in the exchange case.
            auto use = [&](const Profile &q) {
                z = max_v(z,q,t);
                return covers(f,z);
            };
#if CHECK_CACTUS_DENSE == 13
            if (m == 3 && p.singleton) {
                static const SquarePair side(true), opposite(false);
                if (at(u[0]).singleton && use(side.apply(at(u[1]),at(u[2])))) continue;
                if (at(u[2]).singleton && use(side.apply(at(u[1]),at(u[0])))) continue;
                if (at(u[1]).singleton && use(opposite.apply(at(u[0]),at(u[2])))) continue;
            }
#endif
            bool done = false;
            for (const auto &q : single) if (use(merge_at_root(p,q))) {
                done = true;
                break;
            }
            if (done) continue;
            for (const auto &[q,r] : split) {
                if (use(merge_at_root(merge_at_root(p,q),r)) ||
                    use(merge_at_root(merge_at_root(p,r),q))) {
                    done = true;
                    break;
                }
            }
            if (done) continue;
            // No excluded vertex. Instead cut at the entry and pay for
            // repair whenever the entry might be occupied.
            for (const auto &q : whole) {
                auto tree = merge_at_root(p,q);
                int delta = tree.t - t;
                if (delta < 0 || delta > 1) return false;
                if (use(count_cycle(lift_B(tree,delta)))) {
                    done = true;
                    break;
                }
            }
            if (!done) {
                // Search can collect missed outputs. The proof always
                // calls complete without a collector and fails on a miss.
                if (!extras) return false;
                add_ac(*extras,z);
            }
        }
        return true;
    }

    bool check() {
        auto rows = pairs();
        vector<Row> following(2*f.size());
        for (const auto &u : rows) following[u[0]].push_back(u[1]);
        for (int m = 2; m <= 20; ++m) {
            cout << "length " << m << " unresolved " << rows.size() << '\n';
            if (rows.empty()) break;
            for (const auto &u : rows) {
#ifdef CHECK_CACTUS_DENSE
                // The caller treats all triangles by a direct transfer.
                if (m == 2) continue;
#endif
                // Bare cycles and four-cycles with two bare opposite vertices
                // must be separately certified by the caller.
                auto bare = [&](int letter) { return at(letter).v[0] != missing; };
                if (all_of(u.begin(),u.end(),bare)) continue;
                if (m == 3 && bare(u[0]) && bare(u[2])) continue;
                if (Row(u.rbegin(),u.rend()) < u) continue;
                for (int a : {0,1}) if (!complete(u,a)) return false;
            }
            if (m == 20) return false;
            rows = extend(rows,following);
        }
        cout << "probes " << probes << " right_profiles " << attachable.size()
             << " rows_by_entry_bit " << short_rows << " entry_checks " << checks << '\n';
        // Independently recheck the final family of right-hand inputs.
        for (const auto &q : attachable) for (const auto &p : f)
            if (!covers(f,merge_at_root(p,q))) return false;
#if defined(CHECK_CACTUS_PARITY) || CHECK_CACTUS_DENSE >= 4
        cout << "optional_right " << optional.size() << " shortcuts " << shortcuts << '\n';
        for (const auto &q : optional) for (const auto &p : f)
            if (!p.t && !p.singleton && !covers(f,merge_at_root(p,q))) return false;
#endif
        return rows.empty();
    }
};
} // namespace
