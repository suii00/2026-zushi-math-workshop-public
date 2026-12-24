// Problem 01: Six-heap Circular Nim (a,b,c,u,e,v) with a,c<=1, e<=3, b<=bmax.
// Compute exact bitmask DP, diagonal period P(b), onset h0(b), saturation width w(b),
// and verify full closure equations for b=0..7.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Result {
    int bmax, onset, period, width;
    uint64_t closure_cases;
};

int main() {
    const int LIMIT = 280;
    const int SIDE = LIMIT + 1;
    // Slice indexing: (a in 0..1, b in 0..7, c in 0..1, e in 0..3) -> 2*8*2*4 = 128 slices
    auto key_id = [](int a, int b, int c, int e) -> int {
        return (((a * 8 + b) * 2 + c) * 4 + e);
    };

    std::vector<std::vector<uint8_t>> tables(128, std::vector<uint8_t>(SIDE * SIDE, 0));
    const int pos_map[4] = {0, 1, 2, 4};

    for (int a = 0; a <= 1; ++a) {
        for (int b = 0; b <= 7; ++b) {
            for (int c = 0; c <= 1; ++c) {
                for (int e = 0; e <= 3; ++e) {
                    int kid = key_id(a, b, c, e);
                    auto& board = tables[kid];
                    struct Dep { int dep_kid; uint8_t mask; };
                    std::vector<Dep> deps;
                    int vals[4] = {a, b, c, e};
                    for (int t = 0; t < 4; ++t) {
                        if (vals[t] > 0) {
                            int nv[4] = {a, b, c, e};
                            nv[t]--;
                            int pos = pos_map[t];
                            uint8_t m = static_cast<uint8_t>((1 << pos) | (1 << ((pos + 5) % 6)));
                            deps.push_back({key_id(nv[0], nv[1], nv[2], nv[3]), m});
                        }
                    }
                    for (int u = 0; u < SIDE; ++u) {
                        for (int v = 0; v < SIDE; ++v) {
                            int idx = u * SIDE + v;
                            uint8_t win = 0;
                            for (auto& d : deps) win |= tables[d.dep_kid][idx] & d.mask;
                            if (u > 0) win |= board[idx - SIDE] & 12; // bits 2,3
                            if (v > 0) win |= board[idx - 1] & 48;    // bits 4,5
                            board[idx] = win ? win : 127;
                        }
                    }
                }
            }
        }
    }

    // Analyze each bmax = 0..7
    for (int bmax = 0; bmax <= 7; ++bmax) {
        // Compute saturation width
        int width = 0;
        for (int a = 0; a <= 1; ++a)
            for (int b = 0; b <= bmax; ++b)
                for (int c = 0; c <= 1; ++c)
                    for (int e = 0; e <= 3; ++e) {
                        const auto& arr = tables[key_id(a, b, c, e)];
                        for (int u = 0; u < SIDE; ++u) {
                            for (int v = 0; v < SIDE; ++v) {
                                int d = std::abs(u - v);
                                if (d > width) {
                                    int i = u * SIDE + v;
                                    int prev = (u > v) ? i - SIDE : i - 1;
                                    if (arr[i] != arr[prev]) width = d;
                                }
                            }
                        }
                    }

        // Find minimal slice-wise periods on tail starting at cut=60 across d=0..width+1
        int total_lcm = 1;
        int cut = 60;
        bool unresolved = false;
        int max_slice_period = 0;
        for (int a = 0; a <= 1 && !unresolved; ++a)
            for (int b = 0; b <= bmax && !unresolved; ++b)
                for (int c = 0; c <= 1 && !unresolved; ++c)
                    for (int e = 0; e <= 3 && !unresolved; ++e) {
                        const auto& arr = tables[key_id(a, b, c, e)];
                        int p_found = 0;
                        for (int p = 1; p <= (LIMIT - cut - width - 2) / 2; ++p) {
                            bool ok = true;
                            for (int d = 0; d <= width + 1 && ok; ++d) {
                                for (int flip = 0; flip < (d == 0 ? 1 : 2) && ok; ++flip) {
                                    for (int m = cut; m + d + p <= LIMIT; ++m) {
                                        int u1 = m + (flip ? d : 0), v1 = m + (flip ? 0 : d);
                                        int u2 = u1 + p, v2 = v1 + p;
                                        if (arr[u1 * SIDE + v1] != arr[u2 * SIDE + v2]) {
                                            ok = false;
                                            break;
                                        }
                                    }
                                }
                            }
                            if (ok) { p_found = p; break; }
                        }
                        if (p_found == 0) unresolved = true;
                        else {
                            total_lcm = std::lcm(total_lcm, p_found);
                            max_slice_period = std::max(max_slice_period, p_found);
                        }
                    }

        if (unresolved) {
            std::cout << "bmax=" << bmax << " UNRESOLVED within LIMIT=" << LIMIT << "\n";
            continue;
        }

        int onset = 0;
        for (int a = 0; a <= 1; ++a)
            for (int b = 0; b <= bmax; ++b)
                for (int c = 0; c <= 1; ++c)
                    for (int e = 0; e <= 3; ++e) {
                        const auto& arr = tables[key_id(a, b, c, e)];
                        for (int d = 0; d <= width; ++d) {
                            for (int flip = 0; flip < (d == 0 ? 1 : 2); ++flip) {
                                for (int m = 0; m + d + total_lcm <= LIMIT; ++m) {
                                    int u1 = m + (flip ? d : 0), v1 = m + (flip ? 0 : d);
                                    int u2 = u1 + total_lcm, v2 = v1 + total_lcm;
                                    if (arr[u1 * SIDE + v1] != arr[u2 * SIDE + v2]) {
                                        onset = std::max(onset, m + 1);
                                    }
                                }
                            }
                        }
                    }

        // Verify full boundary closure equations
        auto project = [&](int u, int v, int& x, int& y) {
            int low = std::min(u, v);
            int base = (low < onset) ? low : (onset + (low - onset) % total_lcm);
            x = base + std::min(width, u - low);
            y = base + std::min(width, v - low);
        };
        uint64_t cases = 0;
        for (int a = 0; a <= 1; ++a)
            for (int b = 0; b <= bmax; ++b)
                for (int c = 0; c <= 1; ++c)
                    for (int e = 0; e <= 3; ++e) {
                        for (int low = 0; low <= onset + total_lcm; ++low) {
                            for (int d = 0; d <= width + 1; ++d) {
                                int pairs[2][2] = {{low, low + d}, {low + d, low}};
                                int np = (d == 0) ? 1 : 2;
                                for (int pi = 0; pi < np; ++pi) {
                                    int u = pairs[pi][0], v = pairs[pi][1];
                                    int xs[6] = {a, b, c, u, e, v};
                                    uint8_t win = 0;
                                    ++cases;
                                    for (int j = 0; j < 6; ++j) {
                                        if (xs[j] == 0) continue;
                                        xs[j]--;
                                        int px, py;
                                        project(xs[3], xs[5], px, py);
                                        uint8_t val = tables[key_id(xs[0], xs[1], xs[2], xs[4])][px * SIDE + py];
                                        xs[j]++;
                                        win |= val & ((1 << j) | (1 << ((j + 5) % 6)));
                                    }
                                    int px, py;
                                    project(u, v, px, py);
                                    uint8_t expected = tables[key_id(a, b, c, e)][px * SIDE + py];
                                    if ((win ? win : 127) != expected) {
                                        std::cerr << "CLOSURE FAILURE at bmax=" << bmax << "\n";
                                        return 1;
                                    }
                                }
                            }
                        }
                    }

        std::cout << "bmax=" << bmax << " period=" << total_lcm
                  << " max_slice_p=" << max_slice_period
                  << " onset=" << onset << " width=" << width
                  << " closure_cases=" << cases << " PASSED\n";

        // Identify which slices first achieve period > previous bmax's lcm
        if (bmax == 5 || bmax == 6 || bmax == 7) {
            std::vector<std::tuple<int,int,int,int,int>> p16_slices;
            for (int a = 0; a <= 1; ++a)
                for (int c = 0; c <= 1; ++c)
                    for (int e = 0; e <= 3; ++e) {
                        const auto& arr = tables[key_id(a, bmax, c, e)];
                        int p_found = 0;
                        for (int p = 1; p <= (LIMIT - cut - width - 2) / 2; ++p) {
                            bool ok = true;
                            for (int d = 0; d <= width + 1 && ok; ++d)
                                for (int flip = 0; flip < (d == 0 ? 1 : 2) && ok; ++flip)
                                    for (int m = cut; m + d + p <= LIMIT; ++m) {
                                        int u1 = m + (flip ? d : 0), v1 = m + (flip ? 0 : d);
                                        if (arr[u1 * SIDE + v1] != arr[(u1 + p) * SIDE + (v1 + p)]) {
                                            ok = false; break;
                                        }
                                    }
                            if (ok) { p_found = p; break; }
                        }
                        if (p_found > 8) p16_slices.push_back({a, bmax, c, e, p_found});
                    }
            std::cout << "  slices at b=" << bmax << " with p>8 (" << p16_slices.size() << "):";
            for (size_t i = 0; i < std::min<size_t>(6, p16_slices.size()); ++i) {
                auto [sa, sb, sc, se, sp] = p16_slices[i];
                std::cout << " (" << sa << "," << sb << "," << sc << "," << se << "):p=" << sp;
            }
            std::cout << "\n";
        }
    }
    return 0;
}
