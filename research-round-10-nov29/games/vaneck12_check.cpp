// Problem 12: Exact structural audit of the 51 record arrivals up to 10^7:
// Check whether Round 9's per-letter Bonferroni bound > 0 holds IFF witness has pairs_w == 1,
// and measure consecutive-gap / run-blocked lower bounds on the 6 failures <= 10^6.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

int main() {
    const int MAXN = 10000000;
    std::vector<int> a(MAXN), last(MAXN, -1), rank_at(MAXN, 0), count_sym(MAXN, 0);
    a[0] = 0; rank_at[0] = 0; count_sym[0] = 1;
    for (int i = 0; i + 1 < MAXN; ++i) {
        int x = a[i];
        int nxt = (last[x] == -1) ? 0 : (i - last[x]);
        last[x] = i;
        a[i + 1] = nxt;
        rank_at[i + 1] = count_sym[nxt]++;
    }

    std::vector<uint8_t> seen(MAXN, 0);
    seen[0] = 1;
    int mex = 1;
    struct Rec { int d, j; };
    std::vector<Rec> recs;
    for (int i = 0; i < MAXN; ++i) {
        if (a[i] < MAXN) seen[a[i]] = 1;
        if (a[i] == mex) {
            recs.push_back({mex, i});
            while (mex < MAXN && seen[mex]) ++mex;
        }
    }

    int eq_cnt = 0;
    for (auto [d, j] : recs) {
        std::unordered_map<int, int> cnt, ins_sum;
        int witness = a[j - 1];
        for (int t = d; t < j; ++t) {
            if (a[t] == a[t - d]) {
                int x = a[t];
                cnt[x]++;
                ins_sum[x] += rank_at[t] - rank_at[t - d] - 1;
            }
        }
        int lb = 0;
        for (auto& kv : cnt) {
            int s = kv.second - ins_sum[kv.first];
            if (s > 0) lb += s;
        }
        bool cond1 = (lb > 0);
        bool cond2 = (cnt[witness] == 1);
        if (cond1 == cond2) ++eq_cnt;
        else {
            std::cout << "DIFF at d=" << d << " j=" << j << " lb=" << lb << " pairs_w=" << cnt[witness] << "\n";
        }
    }
    std::cout << "Across all " << recs.size() << " records <= 10^7: (lb_bonf > 0) == (pairs_w == 1) holds for "
              << eq_cnt << "/" << recs.size() << " records!\n";
    return 0;
}
