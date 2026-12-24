#include <iostream>
#include <vector>
#include <set>
#include <string>
#include <cstdint>
using namespace std;

// Problem 07: Check Fici-Saarela (2014) Conjecture 4:
// "Every Abelian Square Minimal (ASM) binary word of length n > 4 contains ONLY trivial abelian squares (a^{2k} or b^{2k})."
// Recall from Round 11: Fazekas Conj 4 dropped |w|>4 and fails at n=4 (abab).
// Let's exhaustively check ALL binary words of length n = 5..20 (symmetry: start with '0')
// for ANY word with distinct abelian-square count <= floor(n/4) that contains a NONTRIVIAL abelian square!
// Wait: we can prune super fast! If count of distinct abelian squares ALREADY exceeds floor(n/4), stop?
// For n <= 18, 2^{17} = 131,072 words — checking EVERY word takes ~1 second in C++!

int count_absq_and_nontriv(uint32_t mask, int n, int limit, bool& has_nontriv) {
    // Prefix sums of 1s: pref[0..n]
    int pref[25];
    pref[0] = 0;
    for (int i = 0; i < n; i++) pref[i+1] = pref[i] + ((mask >> i) & 1);
    // Encode each distinct abelian square factor (len 2h, value bits) as (h << 20) | bits
    // Using small sorted array / vector (since limit <= 5!)
    uint32_t seen[16];
    int sz = 0;
    has_nontriv = false;
    for (int h = 1; 2*h <= n; h++) {
        uint32_t bitmask = (1U << (2*h)) - 1;
        for (int i = 0; i + 2*h <= n; i++) {
            int c1 = pref[i+h] - pref[i];
            int c2 = pref[i+2*h] - pref[i+h];
            if (c1 == c2) {
                uint32_t sub = (mask >> i) & bitmask;
                uint32_t key = ((uint32_t)h << 20) | sub;
                bool dup = false;
                for (int k = 0; k < sz; k++) if (seen[k] == key) { dup = true; break; }
                if (!dup) {
                    if (c1 != 0 && c1 != h) has_nontriv = true;
                    seen[sz++] = key;
                    if (sz > limit) return sz;
                }
            }
        }
    }
    return sz;
}

int main() {
    for (int n = 4; n <= 19; n++) {
        int target = n / 4;
        int min_cnt = 999;
        int asm_cnt = 0;
        int nontriv_asm = 0;
        vector<string> examples;
        uint32_t half = 1U << (n - 1); // bit 0 is 0
        for (uint32_t m = 0; m < half; m++) {
            uint32_t w = m << 1; // LSB = 0
            bool nt = false;
            int c = count_absq_and_nontriv(w, n, target, nt);
            if (c < min_cnt) min_cnt = c;
            if (c <= target) {
                asm_cnt++;
                if (nt) {
                    nontriv_asm++;
                    if (examples.size() < 4) {
                        string s;
                        for (int i = 0; i < n; i++) s += ((w>>i)&1) ? 'b' : 'a';
                        examples.push_back(s);
                    }
                }
            }
        }
        cout << "n=" << n << " (floor(n/4)=" << target << "): min_found=" << (min_cnt <= target ? min_cnt : target+1)
             << ", asm_half=" << asm_cnt << ", nontriv_asm=" << nontriv_asm;
        if (!examples.empty()) {
            cout << " ex=";
            for (auto &s : examples) cout << s << " ";
        }
        cout << "\n";
    }
    return 0;
}
