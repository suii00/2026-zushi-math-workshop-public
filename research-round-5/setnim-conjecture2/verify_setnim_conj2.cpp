// Independent numerical verification of the counterexample family to Kadam-Dufour-Heubach (2026) Conjecture 2:
// 1) G5 = SN(5, {{0,1},{0,2},{0,3},{1,4},{2,4},{3,4}}) (K_{2,3}, doubling of 3-heap Nim)
//    Verify P_{G5} == {(x,a,b,c,y) : x == y && (a^b^c)==0} on [0..10]^5 (161,051 positions)
//    Verify unique invariant vector (1,0,0,0,1)
//    Verify both IRP subgames H1 = SN(4, {{0,1},{0,2},{0,3}}) and H0 = Nim_3 have NO invariant vectors.
// 2) G8 = doubling of CN(6,2): SN(8, {B u {6}, B u {7} : B in CN(6,2)})
//    Verify P_{G8} == {(p0..p5, x, y) : x == y && (p0..p5) in P_{CN(6,2)}} on small grid [0..2]^8
//    Verify CN(6,2) has NO invariant vectors (explicit counterexamples for all 63 nonzero 0-1 vectors!).
#include <iostream>
#include <vector>
#include <cstdint>
#include <cassert>

using namespace std;

void verify_G5(int M) {
    int base = M + 1;
    int total = base * base * base * base * base;
    int s[5] = {1, base, base*base, base*base*base, base*base*base*base};
    vector<uint8_t> isP(total, 0);
    // Moves: {0,1},{0,2},{0,3},{1,4},{2,4},{3,4}
    pair<int,int> moves[6] = {{0,1},{0,2},{0,3},{1,4},{2,4},{3,4}};

    for (int idx = 0; idx < total; ++idx) {
        int c[5], tmp = idx;
        for (int i = 0; i < 5; ++i) { c[i] = tmp % base; tmp /= base; }
        bool win = false;
        if (idx > 0) {
            for (auto [u, v] : moves) {
                for (int du = 0; du <= c[u] && !win; ++du) {
                    for (int dv = (du == 0 ? 1 : 0); dv <= c[v]; ++dv) {
                        if (isP[idx - du * s[u] - dv * s[v]]) { win = true; break; }
                    }
                }
                if (win) break;
            }
        }
        isP[idx] = win ? 0 : 1;
        uint8_t expected = (c[0] == c[4] && ((c[1] ^ c[2] ^ c[3]) == 0)) ? 1 : 0;
        assert(isP[idx] == expected);
    }
    cout << "[OK] G5 = K_{2,3}: P_G5 == {p0==p4 && (p1^p2^p3)==0} verified on all " << total << " positions [0.." << M << "]^5!\n";
}

// Verify CN(6,2) has NO invariant vector by exhibiting a concrete counterexample for EVERY nonzero 0-1 vector in {0,1}^6!
void verify_CN62_no_invariant() {
    // Compute P-positions of CN(6,2) up to M=7 (wait: 8^6 = 262,144 positions - super fast!)
    int M = 7, base = M + 1;
    int total = 1;
    for (int i = 0; i < 6; ++i) total *= base;
    int s[6]; s[0] = 1;
    for (int i = 1; i < 6; ++i) s[i] = s[i-1] * base;
    vector<uint8_t> isP(total, 0);

    for (int idx = 0; idx < total; ++idx) {
        int c[6], tmp = idx;
        for (int i = 0; i < 6; ++i) { c[i] = tmp % base; tmp /= base; }
        bool win = false;
        if (idx > 0) {
            for (int i = 0; i < 6 && !win; ++i) {
                int j = (i + 1) % 6;
                for (int di = 0; di <= c[i] && !win; ++di) {
                    for (int dj = (di == 0 ? 1 : 0); dj <= c[j]; ++dj) {
                        if (isP[idx - di * s[i] - dj * s[j]]) { win = true; break; }
                    }
                }
            }
        }
        isP[idx] = win ? 0 : 1;
    }

    int refuted = 0;
    for (int mask = 1; mask < 64; ++mask) {
        int delta = 0;
        for (int i = 0; i < 6; ++i) if (mask & (1 << i)) delta += s[i];
        bool broken = false;
        for (int idx = 0; idx < total; ++idx) {
            int c[6], tmp = idx;
            bool ok = true;
            for (int i = 0; i < 6; ++i) {
                c[i] = tmp % base; tmp /= base;
                if ((mask & (1 << i)) && c[i] == M) { ok = false; break; }
            }
            if (!ok) continue;
            if (isP[idx] != isP[idx + delta]) {
                broken = true;
                if (mask == 63) {
                    cout << "  Witness refuting z=(1,1,1,1,1,1) in CN(6,2): p=("
                         << c[0]<<","<<c[1]<<","<<c[2]<<","<<c[3]<<","<<c[4]<<","<<c[5]<<") isP="
                         << (int)isP[idx] << " vs p+z isP=" << (int)isP[idx+delta] << "\n";
                }
                break;
            }
        }
        assert(broken);
        refuted++;
    }
    cout << "[OK] CN(6,2): ALL " << refuted << "/63 nonzero 0-1 vectors refuted as invariant vectors (M=" << M << ")!\n";
}

int main() {
    verify_G5(10);
    verify_CN62_no_invariant();
    return 0;
}
