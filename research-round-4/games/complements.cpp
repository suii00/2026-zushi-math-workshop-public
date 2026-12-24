// Minimum winning take under a global cap; the cap after taking t is 2*t.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Row = std::vector<uint16_t>;
int index(int a, int b) {
    if (a > b) std::swap(a,b);
    return b*(b+1)/2+a;
}
int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int bound = std::stoi(argv[1]), cap = std::stoi(argv[2]);
    if (bound < 0 || bound > cap || cap > 32766) return 2;
    int infinity = 2*cap+1;
    std::vector<Row> rows(index(bound,bound)+1);
    std::cout << "a,b,complement,max_winning_take,first_max\n";
    for (int b=0; b<=bound; ++b) for (int a=0; a<=b; ++a) {
        auto &row = rows[index(a,b)];
        row.resize(cap+1);
        std::vector<int> active;
        int losing=-1, peak=0, first=0;
        for (int n=0; n<=cap; ++n) {
            // A remainder m offers a winning take when T[m] > 2*(n-m).
            while (!active.empty() && row[active.back()] <= 2*(n-active.back())) active.pop_back();
            int best = active.empty() ? infinity : n-active.back();
            for (int t=1; t<best && t<=b; ++t) {
                if ((t<=a && rows[index(a-t,b)][n] > 2*t) || rows[index(a,b-t)][n] > 2*t) best=t;
            }
            row[n]=best;
            if (best == infinity) { assert(losing<0); losing=n; }
            else if (best>peak) { peak=best; first=n; }
            if (best>2) active.push_back(n);
        }
        std::cout << a << ',' << b << ',' << losing << ',' << peak << ',' << first << '\n';
    }
}
