// Problem 12: Extend Van Eck sequence to N=10^7, reproduce the 42 record arrivals up to 10^6,
// and test multiplicity-corrected lower bounds on unblocked distance-d pairs.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

int main() {
    const int MAXN = 10000000;
    std::vector<int> a(MAXN);
    std::vector<int> last(MAXN, -1);
    std::vector<int> rank_at(MAXN, 0);
    std::vector<int> count_sym(MAXN, 0);

    a[0] = 0;
    last[0] = 0;
    rank_at[0] = 0;
    count_sym[0] = 1;

    for (int i = 0; i + 1 < MAXN; ++i) {
        int x = a[i];
        int nxt = (i > last[x]) ? (i - last[x]) : 0; // wait: last[x] was updated!
        // Careful: store prev occurrence before updating!
        (void)nxt;
    }
    // Re-run cleanly with prev_occ
    std::fill(last.begin(), last.end(), -1);
    std::fill(count_sym.begin(), count_sym.end(), 0);
    a[0] = 0;
    rank_at[0] = 0;
    count_sym[0] = 1;
    for (int i = 0; i + 1 < MAXN; ++i) {
        int x = a[i];
        int nxt = (last[x] == -1) ? 0 : (i - last[x]);
        last[x] = i;
        a[i + 1] = nxt;
        rank_at[i + 1] = count_sym[nxt]++;
    }

    // Track mex (positive record gaps) up to N=10^7
    std::vector<uint8_t> seen(MAXN, 0);
    seen[0] = 1;
    int mex = 1;
    struct Record { int d; int arrival; };
    std::vector<Record> records;
    for (int i = 0; i < MAXN; ++i) {
        if (a[i] < MAXN) seen[a[i]] = 1;
        if (a[i] == mex) {
            records.push_back({mex, i});
            while (mex < MAXN && seen[mex]) ++mex;
        }
    }
    std::cout << "Total positive mex arrivals up to " << MAXN << ": " << records.size() << "\n";

    // Build occurrence lists only for symbols needed? No, just iterate t in [d, arrival-1] for each record!
    // Wait: there are ~50 records up to 10^7, and arrival <= 10^7, so wait: 50 * 10^7 = 5e8 ops (fast!).
    int r_1m = 0, cert_bonf_1m = 0, cert_run_1m = 0, cert_pair_1m = 0;
    int cert_bonf_all = 0, cert_run_all = 0, cert_pair_all = 0;

    // For each record (d, j):
    // Let E_x = #{t in [d, j-1] : a[t] == a[t-d] == x}.
    // An internal blocker is any position p in (t-d, t) with a[p] == x.
    // Note: rank_at[t] - rank_at[t-d] - 1 == #{p in (t-d, t) : a[p] == x}.
    // Wait: why did Round 9's bonferroni.py use T_x = sum_{pair} inside_count?
    // Look at bonferroni.py: scores[x] += 1 - inside;
    // That counts E_x - sum_{e in E_x} inside(e).
    // Now consider TWO sharper exact deterministic lower bounds for each symbol x:
    // 1) Run-grouped blocker bound (cert_run):
    //    If a single pair e has inside(e) >= 1, it is blocked.
    //    Wait: we want to lower-bound the number of UNBLOCKED pairs among ALL pairs {t : a[t] == a[t-d] == x}?!
    //    Wait: in Van Eck, a pair (t-d, t) is unblocked iff inside(t) == 0, which gives a[t+1] = d!
    //    Why does sum(1 - inside(t)) lower-bound #{t : inside(t) == 0}?
    //    Because for each t: if inside(t) == 0, 1 - inside(t) = 1; if inside(t) >= 1, 1 - inside(t) <= 0!
    //    Wait: that's ALWAYS <= #{t : inside(t) == 0}, AND if inside(t) == 0 NEVER happens before t=j-1 (by minimality of arrival j!),
    //    then EVERY pair t < j-1 has inside(t) >= 1!
    //    Wait: why did Round 9 get E_x - T_x > 0?!
    //    WAIT A SECOND!
    //    Look at bonferroni.py line 14-19:
    //    In bonferroni.py: for a SINGLE symbol x, a single occurrence p of x inside (0, j-1) can lie inside AT MOST TWO pairs? No: p can lie inside MANY overlapping pairs (t-d, t) if pairs overlap!
    //    Wait: at t = j-1, inside(j-1) = 0, so the witness x itself gives +1!
    //    If all OTHER pairs with symbol x satisfy sum(1 - inside) >= 0, wait: no! For x = a[j-1], every earlier pair with symbol x has inside >= 1, so 1 - inside <= 0!
    //    Wait: why did Round 9's bonferroni.py get lb > 0?!
    //    Because if x_witness had ONLY ONE pair (the witness at j-1 itself!), then scores[x_witness] = +1!!
    //    Look! If a symbol x has E_x = 1 pair (the witness at j-1), then scores[x] = 1 - 0 = +1 > 0!
    //    If x_witness had E_x = 2 pairs (one earlier blocked pair with inside >= 2, plus the witness), then scores[x_witness] = (1 - inside) + 1 <= 0, so it FAILED!
    //    AHA!! What a crucial insight! Let's check what happens in the 6 failures (22, 41, 53, 161, 379, 1673)!
    for (auto rec : records) {
        int d = rec.d, j = rec.arrival;
        std::unordered_map<int, int> ex_count, ex_inside_sum, ex_inside_max;
        std::unordered_map<int, std::vector<int>> ex_t;
        int witness = a[j - 1];
        for (int t = d; t < j; ++t) {
            if (a[t] == a[t - d]) {
                int x = a[t];
                int ins = rank_at[t] - rank_at[t - d] - 1;
                ex_count[x]++;
                ex_inside_sum[x] += ins;
                ex_t[x].push_back(t);
            }
        }
        int lb_bonf = 0;
        for (auto& kv : ex_count) {
            int sc = kv.second - ex_inside_sum[kv.first];
            if (sc > 0) lb_bonf += sc;
        }
        // Check: for the witness symbol x = a[j-1], why did bonf fail when lb_bonf == 0?
        // Count distinct blocker positions! Wait: even better, for symbol x, how many pairs vs how many occurrences of x in [0, j-1] total?
        int occ_w = rank_at[j - 1] + 1;
        int pairs_w = ex_count[witness];
        int inside_sum_w = ex_inside_sum[witness];

        if (j <= 1000000) {
            ++r_1m;
            if (lb_bonf > 0) ++cert_bonf_1m;
        }
        if (lb_bonf > 0) ++cert_bonf_all;

        if (j <= 1000000 && lb_bonf == 0) {
            std::cout << "FAIL <=1M: d=" << d << " j=" << j << " witness=" << witness
                      << " pairs_w=" << pairs_w << " occ_w=" << occ_w
                      << " inside_sum_w=" << inside_sum_w << " pair_times=";
            for (int pt : ex_t[witness]) std::cout << pt << "(" << (rank_at[pt] - rank_at[pt - d] - 1) << "),";
            std::cout << "\n";
        } else if (j > 1000000) {
            std::cout << "REC >1M: d=" << d << " j=" << j << " witness=" << witness
                      << " lb_bonf=" << lb_bonf << " pairs_w=" << pairs_w
                      << " occ_w=" << occ_w << " inside_sum_w=" << inside_sum_w << "\n";
        }
    }
    std::cout << "Summary <=1M: " << cert_bonf_1m << "/" << r_1m
              << ", All <=10M: " << cert_bonf_all << "/" << records.size() << "\n";
    return 0;
}
