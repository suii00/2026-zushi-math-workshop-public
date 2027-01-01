// 問題13。一つの例外に一駒分を割り当て、距離に制限のない閉性を検査する。
#define main one_more_bounded_main
#include "../../research-round-35/counter/check_one_more.cpp"
#undef main

namespace {
template<class Send>
void exception_start(const Sets& all, Send send) {
    // 例外は白い親があれば One、そうでなければ Complete。
    for (Type k : {One, Complete}) {
        for (const auto& family : all[k]) for (const Row& a : family) {
            Row c;
            c.t = a.t;
            for (int j = 0; j < singles; j += 2)
                c.t.f[j] = max(a.t.f[j+1], add(a.t.f[j], -5));
            for (int j = singles; j < slots; ++j) {
                auto [v, w] = pairs[j - singles];
                int cost = 5 * (int(v % 2 == 0) + int(w % 2 == 0));
                c.t.f[j] = add(a.t.f[j], -cost);
            }
            refresh_sums(c.t);
            // 先頭四点の保留点 3 としてもよい。
            if (k == One) c.path[0] = a.path[0];
            send(k, c);
        }
    }
}

void unrestricted(const Sets& all) {
    const Sets data = project(all);
    Sets all_paths;
    exception_start(all, [&](Type k, const Row& a) {
        keep(all_paths[k][a.residue()], a);
    });
    Sets fresh = all_paths;
    Count work = 0;
    truncate_values = true;
    for (int h = 1; ; ++h) {
        assert(h <= 120);
        Sets next;
        advance_path(data, fresh, [&](Type k, const Row& c) {
            inc(work);
            int i = c.residue();
            if (!covered(all_paths[k][i], c)) keep(next[k][i], c);
        });
        bool changed = false;
        for (Type k : {White, One, Complete})
            for (int i = 0; i < 5; ++i)
                for (const auto& a : next[k][i]) changed |= keep(all_paths[k][i], a);
        if (!changed) {
            cout << "stable " << h << " products " << work << endl;
            break;
        }
        fresh = std::move(next);
    }
    for (Type k : {White, One, Complete}) report_bound(all_paths, k);

    // ここからは切り下げなしで基底と全ての保存表の直積を再検査する。
    truncate_values = false;
    Count audit = 0;
    auto check = [&](Type k, const Row& c) {
        inc(audit);
        assert(covered(all_paths[k][c.residue()], c));
    };
    exception_start(all, check);
    advance_path(data, all_paths, check);
    cout << "initial and closed " << audit << endl;
}
}  // namespace

int main() {
    prepare_branches();
#ifdef REVERSE_PATH
    reverse(rules.begin(), rules.end());
    for (auto& v : on_left) reverse(v.begin(), v.end());
    for (auto& v : on_right) reverse(v.begin(), v.end());
#endif
    auto all = generate();
    verify(all);
    unrestricted(all);
}
