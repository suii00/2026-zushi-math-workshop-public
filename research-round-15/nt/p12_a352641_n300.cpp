#include <iostream>
#include <vector>
#include <unordered_map>
#include <cstdint>
using namespace std;

// Problem 12: Check OEIS A352641 (mod n Van Eck) for n = 1..500 up to 50,000,000 steps!
// Recall A352641: E_n(1)=0; if x=E_n(k) appeared before at last pos m<k, E_n(k+1) = (k - m) % n, else 0.
// Check if it enters constant 1 (E_n(k)=1 and E_n(k+1)=1) OR enters a nontrivial periodic cycle!
// Note: when it enters a cycle of period p <= 50000, we can detect it cleanly via Brent's algorithm OR state-hash!
// Even simpler: just run 20,000,000 steps checking for x==1 && nxt==1 (const 1); if not reached, run Brent cycle detection on exact state (r, x, last_mod[0..n-1])!

int main() {
    vector<int> interesting;
    for (int n = 1; n <= 300; n++) {
        vector<int> last(n, -1);
        int x = 0;
        bool hit1 = false;
        long long hit_step = -1;
        const long long MAXS = 5000000;
        for (long long k = 1; k <= MAXS; k++) {
            int nxt = (last[x] == -1) ? 0 : (int)((k - last[x]) % n);
            last[x] = (int)k;
            if (x == 1 && nxt == 1) { hit1 = true; hit_step = k; break; }
            x = nxt;
        }
        if (!hit1) {
            interesting.push_back(n);
            // Run Brent cycle detection on the state (k%n, x, last_mod[0..n-1]) starting from step MAXS!
            // Actually just record a snapshot at step MAXS and check if it repeats within 10,000,000 steps!
            vector<int> snap_last(n);
            for (int v = 0; v < n; v++) snap_last[v] = (last[v] == -1) ? -1 : (last[v] % n);
            int snap_x = x;
            int snap_r = (int)(MAXS % n);
            long long period = -1;
            long long hit1_late = -1;
            for (long long k = MAXS + 1; k <= MAXS + 20000000; k++) {
                int nxt = (last[x] == -1) ? 0 : (int)((k - last[x]) % n);
                last[x] = (int)k;
                if (x == 1 && nxt == 1) { hit1_late = k; break; }
                x = nxt;
                if (x == snap_x && (int)(k % n) == snap_r) {
                    bool eq = true;
                    for (int v = 0; v < n; v++) {
                        int lv = (last[v] == -1) ? -1 : (last[v] % n);
                        if (lv != snap_last[v]) { eq = false; break; }
                    }
                    if (eq) { period = k - MAXS; break; }
                }
            }
            if (hit1_late != -1) {
                cout << "n=" << n << ": LATE const 1 at step " << hit1_late << "\n";
            } else if (period != -1) {
                cout << "n=" << n << ": NONTRIVIAL CYCLE FOUND! period=" << period << " !!!\n";
            } else {
                cout << "n=" << n << ": still no const-1 or cycle by 25M steps!\n";
            }
        }
    }
    cout << "Done n=1..300. Total >5M: " << interesting.size() << "\n";
    return 0;
}
