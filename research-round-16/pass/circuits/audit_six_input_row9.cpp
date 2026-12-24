// Bit-sliced cross-check. Read the sorted affine candidates on standard input.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
#include <string_view>
using Word = std::uint64_t;
int first_period = 20, period = 10;
std::vector<int> row = {10,8,10,5,2,2,-2,-2,-5,-8,-10,8,-10,5,3,5,5,-3,-5,-8,-5,-5,5,5,5,5,5,-5,-5,-5};
int displacement(int b) { return row[b < first_period ? b : first_period + (b-first_period)%period]; }
Word column[14];
Word fibres[64][64];
int difference[64];
int lower[64];
Word coefficient_bits[5];
Word required_lower[5][64];
Word accepted, forced;
std::unordered_set<Word> legal;
long long prefixes, nonempty_faces, pointwise_faces, solutions;
struct Face { int fixed, base; Word words; };
std::vector<Face> faces;

bool answer(int x, int b) {
    return (difference[x] == displacement(b)) == ((accepted >> x)&1);
}

bool phase_assignment(int scope, const std::array<int,64>& allowed) {
    std::vector<int> axes;
    while (scope) {
        const int bit = scope & -scope;
        scope ^= bit;
        axes.push_back(bit);
    }
    std::ranges::sort(axes, [&](int l,int r) { return std::popcount((unsigned)allowed[l]) <
                                                     std::popcount((unsigned)allowed[r]); });
    auto assign = [&](auto&& loop, int index, int used, const std::array<int,64>& state)->bool {
        if (index == (int)axes.size()) return true;
        const int bit = axes[index];
        std::array<int,64> next = state;
        for (int value = 0; value < 5; ++value) if ((allowed[bit] >> value)&1) {
            int sub = used;
            while (true) {
                const int total = (state[sub]+value)%5;
                if (!((allowed[sub|bit] >> total)&1)) break;
                next[sub|bit] = total;
                if (!sub) {
                    if (loop(loop,index+1,used|bit,next)) return true;
                    break;
                }
                sub = (sub-1)&used;
            }
        }
        return false;
    };
    return assign(assign,0,0,{});
}

void finish(int variables) {
    ++prefixes;
    Word small_bad = 0;
    Word high_bad[5] = {};
    for (int x=0; x<64; ++x) {
        if (!answer(x,lower[x])) small_bad |= Word(1)<<x;
        for (int p=0; p<5; ++p)
            if (!answer(x,160+32*p+lower[x])) high_bad[p] |= Word(1)<<x;
    }
    if (32 % period == 0 && high_bad[0] == 0) ++solutions;
    for (auto [fixed, base, words]:faces) {
        if (forced & ~words || small_bad & words || std::popcount((unsigned)(fixed|variables))<5) continue;
        ++nonempty_faces;
        std::array<int,64> allowed{};
        allowed[0] = 1;
        int q = fixed;
        while (true) {
            if (q != base) {
                int domain = 0;
                for (int p=0; p<5; ++p)
                    if (!(fibres[fixed][q]&high_bad[p])) domain |= 1<<p;
                if (!domain) break;
                allowed[q^base] = domain;
            }
            if (!q) {
                ++pointwise_faces;
                if (phase_assignment(fixed,allowed)) ++solutions;
                break;
            }
            q = (q-1)&fixed;
        }
    }
}

void descend(int digit, Word carry, int variables) {
    if (digit == 5) { finish(variables); return; }
    for (int l=0; l<14; ++l) {
        const Word bits = column[l];
        const Word h = coefficient_bits[digit];
        if (!legal.contains(bits^h^carry)) continue;
        for (int x=0; x<64; ++x) lower[x] |= ((bits>>x)&1)<<digit;
        bool possible = true;
        for (Word test=forced; test; test &= test-1) {
            const int x = std::countr_zero(test);
            if (!((required_lower[digit][x]>>lower[x])&1)) { possible=false; break; }
        }
        if (possible) descend(digit+1,(bits&h)|(bits&carry)|(h&carry),
                              variables|(l>=2 ? 1<<((l-2)/2) : 0));
        for (int x=0; x<64; ++x) lower[x] &= ~(1<<digit);
    }
}

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 2;
    if (argc == 3) {
        if (std::string_view(argv[2]) != "--short-row") return 2;
        if (std::scanf("%d%d", &first_period, &period) != 2) return 2;
        if (first_period < 0 || first_period > 32 || period < 1 || 32 % period != 0) return 2;
        row.resize(first_period + period);
        for (int& d : row) if (std::scanf("%d", &d) != 1) return 2;
    }
    const bool reverse = std::atoi(argv[1]);
    for (int x=0; x<64; ++x) {
        if ((std::popcount((unsigned)x)%5==0) != reverse) accepted |= Word(1)<<x;
        for (int l=0; l<14; ++l) {
            const int value = l<2 ? l : ((x>>((l-2)/2))^(l-2))&1;
            column[l] |= Word(value)<<x;
        }
        for (int m=0; m<64; ++m) fibres[m][x&m] |= Word(1)<<x;
    }
    for (Word m:column) legal.insert(m);
    for (int m=0; m<64; ++m)
        for (int x=0; x<64; ++x) if (fibres[m][x]) faces.push_back({m,x,fibres[m][x]});
    int z, cases=0;
    while (std::scanf("%d",&z)==1) {
        int h[6];
        for (int& v:h) if (std::scanf("%d",&v) != 1) return 2;
        forced=0;
        std::fill(coefficient_bits,coefficient_bits+5,0);
        for (int x=0; x<64; ++x) {
            int compare=z;
            for (int i=0; i<6; ++i) if ((x>>i)&1) compare+=h[i];
            difference[x]=compare;
            if (((accepted>>x)&1) && std::find(row.begin()+first_period,row.end(),compare)==row.end()) forced |= Word(1)<<x;
            for (int j=0; j<5; ++j) {
                if ((compare>>j)&1) coefficient_bits[j] |= Word(1)<<x;
                required_lower[j][x]=0;
                for (int b=0; b<first_period; ++b) if (compare==displacement(b))
                    required_lower[j][x] |= Word(1)<<(b&((2<<j)-1));
            }
        }
        descend(0,0,0);
        ++cases;
    }
    std::printf("rev %d cases %d prefixes %lld faces %lld grouped %lld solutions %lld\n",
                reverse,cases,prefixes,nonempty_faces,pointwise_faces,solutions);
    return solutions == 0 ? 0 : 1;
}
