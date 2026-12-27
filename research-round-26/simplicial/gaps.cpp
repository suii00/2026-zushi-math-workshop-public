// CN(6,2), in circular order (a,b,c,u,e,v). See README.md for the induction.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Assertions are required.
#endif

using namespace std;
constexpr int B = 32, W = B + 3, H = 1508, T = 768;
using Line = array<unsigned char, B + 1>;
using State = array<Line, W + 2>;
using Row = array<int, 5>; // -1 means no completing b

// A set of masks m = a + 2c + 4e is encoded by the bits at indices m.
int reflect(int set) {
    int result = 0;
    for (int m = 0; m < 8; ++m)
        if (set & (1 << m))
            result |= 1 << ((m & 4) | ((m & 1) << 1) | ((m & 2) >> 1));
    return result;
}

int losing(int b, int u, int v) {
    int p = 0;
    for (int m = 0; m < 8; ++m) {
        // Reduce b, u or v alone, or remove a singleton and optionally
        // reduce either of the two piles adjacent to that singleton.
        if ((b | u | v) & (1 << m)) continue;
        if ((m & 1) && ((p | b | v) & (1 << (m ^ 1)))) continue;
        if ((m & 2) && ((p | b | u) & (1 << (m ^ 2)))) continue;
        if ((m & 4) && ((p | u | v) & (1 << (m ^ 4)))) continue;
        p |= 1 << m;
    }
    return p;
}

Row step(State& state) {
    Line left{};
    Row row{-1, -1, -1, -1, -1};
    for (int d = 0; d <= W; ++d) {
        int below = 0;
        for (int b = 0; b <= B; ++b) {
            int up = state[d + 1][b]; // still the previous diagonal
            if (d == 0) left[b] = reflect(up);
            int p = losing(below, up, left[b]);
            if (d <= 4 && (p & (1 << 7))) {
                assert(row[d] == -1);
                row[d] = b;
            }
            below |= p;
            state[d][b] = up | p;
            left[b] |= p;
        }
        // From any larger b, reach a P by reducing b and at most one of a,c.
        if (d <= 4) assert(below & ((1 << 7) | (1 << 6) | (1 << 5)));
    }
    return row;
}

// Independent check. Use signed differences and six rectangle bits, without
// reflection or the three sets of completed heights. Include b=35 for d=5.
void rectangles(const vector<Row>& rows, const vector<State>& history) {
    constexpr int cap = 35, w = cap + 4, size = 2 * w + 1;
    using Grid = array<array<int, size>, 8 * (cap + 1)>;
    Grid prior{}, now{};
    vector<Line> seen(H + T + W + 1); // indexed by v, not by difference
    for (int h = 0; h <= H + T; ++h) {
        for (int b = 0; b <= cap; ++b) for (int m = 0; m < 8; ++m) {
            int j = 8 * b + m;
            for (int t = 0; t < size; ++t) {
                int d = t % 2 ? -(t + 1) / 2 : t / 2; // d = v-u
                int i = w + d;
                int edges = 0; // bits for ab, bc, cu, ue, ev, va
                if (m & 1) edges |= now[j - 1][i] & 33;
                if (b)     edges |= now[j - 8][i] & 3;
                if (m & 2) edges |= now[j - 2][i] & 6;
                if (m & 4) edges |= now[j - 4][i] & 24;
                edges |= (d < 0 ? now[j][i + 1] : prior[j][min(i + 1, 2 * w)]) & 12;
                edges |= (d > 0 ? now[j][i - 1] : prior[j][max(i - 1, 0)]) & 48;
                now[j][i] = edges ? edges : 63;
                if (b <= B && d >= 0 && d <= W) {
                    auto& mask = seen[h + d][b];
                    if (!edges) mask |= 1 << m;
                    assert(((mask ^ history[h][d][b]) & (1 << m)) == 0);
                }
                if (m == 7 && abs(d) <= 4) assert(!edges == (rows[h][abs(d)] == b));
                if (m == 7 && h == 18 && d == 5 && b == 35) assert(!edges);
            }
        }
        prior = now;
    }
}

int main(int argc, char** argv) {
    State state{}, first{};
    vector<Row> rows;
    vector<State> history;
    for (int h = 0; h <= H + T; ++h) {
        rows.push_back(step(state));
        history.push_back(state);
        if (h == H) first = state;
    }
    assert(state == first && rows[H] == rows[H + T]);
    rectangles(rows, history);
    cout << "closure 1508 2276; rectangles OK; d=5 h=18 b=35 P\n";

    constexpr Row start{1, 561, 109, 111, 578}, period{1, 64, 16, 64, 64};
    constexpr Row peak{1, 32, 15, 32, 28}, witness{1, 344, 28, 104, 513};
    for (int d = 0; d <= 4; ++d) {
        int a = start[d], t = period[d];
        assert(T % t == 0);
        assert(rows[a - 1][d] != rows[a - 1 + t][d]);
        bool shorter = t > 1;
        for (int h = 0; h < H + T; ++h) {
            int x = rows[h][d];
            assert(x <= peak[d]);
            bool absent = h == 0 || (d == 2 && h % 4 == 3)
                || (d == 3 && (h == 10 || h % 8 == 7)) || (d == 4 && h == 6);
            assert((x < 0) == absent);
            if (h >= a) {
                assert(x == rows[a + (h - a) % t][d]);
                if (x != rows[a + (h - a + t / 2) % t][d]) shorter = false;
            }
        }
        assert(!shorter && rows[witness[d]][d] == peak[d]);
        cout << d << " start " << a << " period " << t << " max " << peak[d]
             << " at " << witness[d] << '\n';
    }
    assert(rows[568][1] == 16 && rows[600][1] == 20);
    assert(history[530][1] == history[594][1]);
    for (int k = 1; k < 30; ++k) assert(rows[530+k][1] == rows[594+k][1]);
    assert(rows[560][1] == 22 && rows[624][1] == 24);
    constexpr array<int, 32> even{
        16,10,5,5,9,8,12,5,18,10,5,5,20,8,10,5,
        18,10,5,5,9,8,12,5,24,10,5,5,16,8,10,5};
    for (int h = 561; h < 625; ++h)
        assert(rows[h][1] == (h % 2 ? 2 : even[(h % 64) / 2]));

    // Future output starts at h+1. Keep each individual bit that distinguishes
    // every equal-gap-1 pair with different future output.
    auto phase = [](int h) { return h < 560 ? h + 1 : 561 + (h - 560) % 64; };
    State separates{};
    for (auto& line : separates) line.fill(255);
    int conflicts = 0;
    for (int h = 0; h < H + T; ++h) for (int g = 0; g < h; ++g) {
        const auto& x = history[g];
        const auto& y = history[h];
        if (x[1] != y[1]) continue;
        assert(rows[g+1][1] == rows[h+1][1]);
        if (phase(g) == phase(h)) continue;
        ++conflicts;
        for (int d = 2; d <= W; ++d)
            for (int b = 0; b <= B; ++b)
                separates[d][b] &= x[d][b] ^ y[d][b];
        assert(((x[2][18] ^ y[2][18]) | (x[2][20] ^ y[2][20])) & 128);
    }
    assert(conflicts == 44);
    for (int d = 2; d <= W; ++d)
        for (int b = 0; b <= B; ++b)
            assert(separates[d][b] == ((d == 4 || d == 6) && b == 24 ? 128 : 0));
    cout << "44 conflicts; single extra bit: (d,b,m)=(4,24,7) or (6,24,7)\n";
    if (argc == 2 && string(argv[1]) == "--table") {
        cout << "h d0 d1 d2 d3 d4\n";
        for (int h = 0; h < 642; ++h) {
            cout << h;
            for (int x : rows[h]) cout << ' ' << x;
            cout << '\n';
        }
    }
}
