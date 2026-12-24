#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using u64 = uint64_t;

std::string to_bin(int x, int width) {
    std::string s(width, '0');
    for (int i = 0; i < width; ++i) {
        if ((x >> (width - 1 - i)) & 1) s[i] = '1';
    }
    return s;
}

int main(int argc, char** argv) {
    const int N = (argc >= 2) ? std::stoi(argv[1]) : 32768;
    const int Words = (2 * N + 63) / 64 + 2;
    std::cout << "Streaming P04 F(a,b) up to N=" << N << " (row_bits="
              << ((size_t)N * Words * 8) / (1024 * 1024) << " MB)...\n" << std::flush;

    std::vector<u64> row_bits((size_t)N * Words, 0);
    std::vector<int> first_free_word(N, 0);

    std::vector<int> bstar(N, -1);
    std::vector<int> f_bstar(N, -1);
    std::vector<int> f_2a(N / 2 + 1, -1);
    std::vector<int> f_3a(N / 3 + 1, -1);
    std::vector<int> b_drop3(N / 4 + 1, -1); // first b >= 2.5*a where F(a, b) < b

    struct RayPt { int u, v, k, a, b, f; };
    std::vector<std::pair<int, int>> ray_dirs = {
        {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {5, 8}, {3, 8}, {5, 12}
    };
    std::vector<RayPt> ray_pts;

    for (int a = 0; a < N; ++a) {
        u64* ra = &row_bits[(size_t)a * Words];
        int p2 = 1;
        while (p2 <= a) {
            if (a % p2 == 0) {
                // fast check in inner loop
            }
            p2 <<= 1;
        }
        for (int b = a; b < N; ++b) {
            int mex;
            if (a == 0 && b == 0) {
                mex = 0;
            } else {
                const u64* rb = &row_bits[(size_t)b * Words];
                int forbid = a ^ b;
                int fw = forbid >> 6;
                u64 fb = 1ULL << (forbid & 63);
                int w0 = std::max(first_free_word[a], first_free_word[b]);
                mex = -1;
                for (int w = w0; w < Words; ++w) {
                    u64 mask = ra[w] | rb[w];
                    if (w == fw) mask |= fb;
                    if (~mask != 0ULL) { mex = (w << 6) + __builtin_ctzll(~mask); break; }
                }
            }
            int mw = mex >> 6;
            u64 mb = 1ULL << (mex & 63);
            ra[mw] |= mb;
            while (ra[first_free_word[a]] == ~0ULL) ++first_free_word[a];
            if (b != a) {
                row_bits[(size_t)b * Words + mw] |= mb;
                while (row_bits[(size_t)b * Words + first_free_word[b]] == ~0ULL) ++first_free_word[b];
            }

            if (a >= 1 && bstar[a] == -1 && mex >= b) {
                bstar[a] = b;
                f_bstar[a] = mex;
            }
            if (b == 2 * a && a < (int)f_2a.size()) f_2a[a] = mex;
            if (b == 3 * a && a < (int)f_3a.size()) f_3a[a] = mex;
            if (a < (int)b_drop3.size() && b >= (5 * a) / 2 + 10 && mex < b && b_drop3[a] == -1) {
                // Check only after F has jumped above b near 2.5a!
                if (b > 28 * a / 10) b_drop3[a] = b;
            }

            // Record rays: a = u * 2^{k-1}, b = v * 2^{k-1}
            if (a > 0) {
                int tz = __builtin_ctz(a);
                int u0 = a >> tz;
                if ((b & ((1 << tz) - 1)) == 0) {
                    int v0 = b >> tz;
                    for (auto [ru, rv] : ray_dirs) {
                        if (u0 == ru && v0 == rv) {
                            ray_pts.push_back({ru, rv, tz + 1, a, b, mex});
                        }
                    }
                }
            }
        }
    }

    std::cout << "Computed N=" << N << "!\n\n";

    for (auto [ru, rv] : ray_dirs) {
        std::cout << "=== Ray (" << ru << ", " << rv << ") * 2^{k-1} ===\n";
        for (const auto& pt : ray_pts) {
            if (pt.u == ru && pt.v == rv) {
                double scale = (double)(1 << (pt.k - 1));
                std::cout << "  k=" << std::setw(2) << pt.k << " (" << std::setw(5) << pt.a << "," << std::setw(5) << pt.b << ")"
                          << " F=" << std::setw(6) << pt.f
                          << " F/2^{k-1}=" << std::fixed << std::setprecision(6) << pt.f / scale
                          << " bin=" << to_bin(pt.f, pt.k + 3) << "\n";
            }
        }
        std::cout << "\n";
    }

    std::cout << "=== b*(a) on a = 2^k ===\n";
    for (int k = 2; (1 << k) < N && bstar[1 << k] != -1; ++k) {
        int a = 1 << k;
        std::cout << "  a=2^" << std::setw(2) << k << "=" << std::setw(5) << a
                  << ": b*=" << std::setw(5) << bstar[a]
                  << " (b*/a=" << std::fixed << std::setprecision(6) << (double)bstar[a] / a << ")"
                  << ", F(a,b*)=" << f_bstar[a] << " (F/a=" << (double)f_bstar[a] / a << ")\n";
    }

    std::cout << "\n=== b*(a) on a = 3 * 2^{k-1} ===\n";
    for (int k = 2; 3 * (1 << (k - 1)) < N && bstar[3 * (1 << (k - 1))] != -1; ++k) {
        int a = 3 * (1 << (k - 1));
        std::cout << "  a=3*2^" << std::setw(2) << (k - 1) << "=" << std::setw(5) << a
                  << ": b*=" << std::setw(5) << bstar[a]
                  << " (b*/a=" << std::fixed << std::setprecision(6) << (double)bstar[a] / a << ")"
                  << ", F(a,b*)=" << f_bstar[a] << " (F/a=" << (double)f_bstar[a] / a << ")\n";
    }

    std::cout << "\n=== F(a, 3a)/a where F(a, 3a) < 3a (for a >= 100) ===\n";
    int plunge_cnt = 0;
    for (int a = 100; a < (int)f_3a.size(); ++a) {
        if (f_3a[a] < 3 * a) {
            if (plunge_cnt < 40) {
                std::cout << "  a=" << std::setw(5) << a << " F(a,3a)=" << std::setw(5) << f_3a[a]
                          << " F/a=" << std::setprecision(5) << (double)f_3a[a] / a << "\n";
            }
            ++plunge_cnt;
        }
    }
    std::cout << "Total a in [100, " << f_3a.size() << ") with F(a,3a) < 3a: " << plunge_cnt << "\n";

    std::cout << "\n=== Drop point near 3a (first b > 2.8a with F(a,b) < b) for powers of 2 ===\n";
    for (int k = 6; (1 << k) < (int)b_drop3.size(); ++k) {
        int a = 1 << k;
        std::cout << "  a=" << std::setw(5) << a << ": b_drop3=" << b_drop3[a]
                  << " (b_drop3/a=" << std::setprecision(6) << (double)b_drop3[a] / a << ")\n";
    }

    return 0;
}
