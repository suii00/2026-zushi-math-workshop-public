#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;

// Problem 11: Exhaustively check ALL modular 3-AP-free sets A subset [0, N-1] for N = 3..45 (Moy-Rolnick Conj 7.1)!
// A is modular mod N iff:
// (1) 0 in A, A is 3-AP-free;
// (2) greedy S(A) on [N, 2N-1] == N+A;
// (3) greedy S(A) on [2N, 3N-1] == empty;
// (4) greedy S(A) on [3N, 4N-1] == 3N+A.
// Wait: we can prune HUGE parts of the search using necessary condition (2):
// Actually, even better: if x in A and y in A (x < y), then 2y - x is FORBIDDEN!
// Notice if 2y - x lies in [N, 2N-1], then (2y - x - N) CANNOT be in A!!
// Wait: THAT'S AN INSTANT INCREMENTAL PRUNING RULE!!
// Whenever we add y to A, for every x < y in A:
//   f = 2*y - x.
//   If f < N: forbid f in A!
//   If N <= f < 2N: f - N CANNOT be in A! If f - N <= y and (f-N) is ALREADY in A -> PRUNE IMMEDIATELY!!
//                   If f - N > y -> forbid f - N in A!!
// WAIT A SECOND!! CHECK THAT!!
// If x, y in A (x < y) and f = 2y - x in [N, 2N-1], then f is forbidden in [N, 2N-1], so f CANNOT be in N + A,
// so (f - N) CANNOT be in A!!
// THAT MEANS A IS 3-AP-FREE EVEN IN THE CYCLIC GROUP Z / N Z? Wait: 2y - x == z (mod N) with x < y < N implies 2y - x in [1, 2N-2], so either 2y-x = z or 2y-x = N+z!
// Wait: what about 2x - y? If x < y, 2x - y could be negative (2x - y = z - N <=> 2x + N = y + z, wait: N+x and y?! Check (y, N+x, 2N+2x-y)!).
// Wait: we ONLY prune on the 100% SOUND condition: for all x < y in A, f = 2y - x: if f < N then f not in A; if N <= f < 2N then (f-N) not in A!
// AND for every z in [0, N-1] NOT in A, z MUST be forbidden at N+z (i.e., N+z = 2b - a for some a < b in A union (N+A))!
// Let's run with the 100% SOUND pruning rule (zero false negatives!) for N = 3..42!

int s_seq(int n) {
    int res = 0, p = 1;
    while (n > 0) {
        if (n & 1) res += p;
        p *= 3; n >>= 1;
    }
    return res;
}

int curN;
int mod_cnt = 0;
int lt_cnt = 0;
vector<int> sizes_found;

bool verify_modular(const vector<int>& A, int N) {
    vector<uint8_t> inA(N, 0);
    for (int a : A) inA[a] = 1;
    vector<uint8_t> forb(4*N, 0);
    vector<int> S = A;
    for (size_t i = 0; i < A.size(); i++)
        for (size_t j = i+1; j < A.size(); j++) {
            int f = 2*A[j] - A[i];
            if (f < 4*N) forb[f] = 1;
        }
    for (int x = N; x < 2*N; x++) {
        bool want = inA[x - N];
        if (want && forb[x]) return false;
        if (!want && !forb[x]) return false;
        if (want) {
            for (int y : S) { int f = 2*x - y; if (f < 4*N) forb[f] = 1; }
            S.push_back(x);
        }
    }
    for (int x = 2*N; x < 3*N; x++) if (!forb[x]) return false;
    for (int x = 3*N; x < 4*N; x++) {
        bool want = inA[x - 3*N];
        if (want && forb[x]) return false;
        if (!want && !forb[x]) return false;
        if (want) {
            for (int y : S) { int f = 2*x - y; if (f < 4*N) forb[f] = 1; }
            S.push_back(x);
        }
    }
    return true;
}

void bt(int cur, uint64_t forb_mask, uint64_t a_mask, vector<int>& A) {
    if (cur == curN) {
        if ((int)A.size() >= 2 && verify_modular(A, curN)) {
            mod_cnt++;
            int m = A.size();
            sizes_found.push_back(m);
            if (curN < s_seq(m)) {
                lt_cnt++;
                cout << "  !!! N=" << curN << " < s_" << m << "=" << s_seq(m) << " A={";
                for (int a : A) cout << a << ",";
                cout << "}\n";
            }
            if (curN != 3 && curN != 9 && curN != 27 && mod_cnt <= 3) {
                cout << "  [N=" << curN << ", m=" << m << ", s_m=" << s_seq(m) << "] A={";
                for (size_t i=0;i<A.size();i++) cout << (i?",":"") << A[i];
                cout << "}\n";
            }
        }
        return;
    }
    // Option 1: include cur if not forbidden
    if (!((forb_mask >> cur) & 1ULL)) {
        uint64_t nf = forb_mask;
        bool ok = true;
        for (int a : A) {
            int f = 2*cur - a;
            if (f < curN) {
                nf |= (1ULL << f);
            } else if (f < 2*curN) {
                int r = f - curN;
                if ((a_mask >> r) & 1ULL) { ok = false; break; }
                nf |= (1ULL << r);
            }
        }
        if (ok) {
            A.push_back(cur);
            bt(cur + 1, nf, a_mask | (1ULL << cur), A);
            A.pop_back();
        }
    }
    // Option 2: exclude cur
    bt(cur + 1, forb_mask, a_mask, A);
}

int main() {
    for (int N = 3; N <= 36; N++) {
        curN = N; mod_cnt = 0; lt_cnt = 0; sizes_found.clear();
        vector<int> A = {0};
        bt(1, 0, 1ULL, A);
        if (mod_cnt > 0) {
            int max_m = 0;
            for (int m : sizes_found) if (m > max_m) max_m = m;
            cout << "N=" << N << ": #modular=" << mod_cnt << ", max_m=" << max_m << " (s_m=" << s_seq(max_m) << "), N<s_m count=" << lt_cnt << "\n";
        }
    }
    cout << "Exhaustive check complete for ALL N in [3, 36]!\n";
    return 0;
}
