#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>

struct Cut { int point; unsigned mask; };

struct Pencil {
    std::vector<int> doubles;
    std::vector<int> crosses;
};

using Triple = std::array<int,3>;

int capacity(const std::array<Cut,6>& cut, int n, int omitted,
             const std::vector<int>& degrees, const std::array<int,3>& rare,
             const std::vector<int>& doubles) {
    std::array<int,4> need{3,3,3,4};
    int fixed = n-(omitted>=0), rich = 0;
    for (int i=0;i<n;++i) if (i!=omitted) {
        rich += degrees[cut[i].point];
        for (int j=0;j<4;++j) need[j] -= bool(cut[i].mask & (1U<<j));
    }
    int single = 0;
    for (int v : need) {
        if (v<0) return 0;
        single += v;
    }
    if (fixed+single>8) return 0;
    const auto unshared = [&](int p) {
        for (int i=0;i<n;++i) if (cut[i].point==p) return false;
        return p>=0;
    };
    rich += single+2*(8-fixed-single);
    for (int i=0;i<3;++i) rich += need[i]>0 && unshared(rare[i]);
    int q_bonus = 0;
    for (int p : doubles) q_bonus += unshared(p);
    rich += std::min(q_bonus,need[3]);
    return rich;
}

int main(int argc, char** argv) {
    assert(argc==3);
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    int slim,np,points,sets;
    in >> slim >> np >> points >> sets;
    assert(slim==135 && np>1000 && sets>80000);
    std::vector<int> degree(points),rare(slim);
    for (int& n : degree) in >> n;
    for (int& n : rare) in >> n;
    std::vector<std::vector<int>> pair(slim,std::vector<int>(slim));
    for (auto& row : pair) for (int& n : row) in >> n;
    std::vector<Pencil> pencils(np);
    for (auto& q : pencils) {
        int n;
        in >> n;
        q.doubles.resize(n);
        q.crosses.resize(slim);
        for (int& p : q.doubles) in >> p;
        for (int& p : q.crosses) in >> p;
    }
    std::vector<Triple> triples(sets);
    for (auto& row : triples) for (int& i : row) in >> i;
    assert(in);

    std::array<long,11> totals{};
    for (int i=0;i<np;++i) {
        const auto& q = pencils[i];
        for (auto [a,b,c] : triples) {
            const std::array<int,6> points{pair[a][b],pair[a][c],pair[b][c],
                                          q.crosses[a],q.crosses[b],q.crosses[c]};
            const std::array<unsigned,6> mask{3,5,6,9,10,12};
            std::array<Cut,6> cut;
            int n=0;
            for (int j=0;j<6;++j) if (points[j]>=0) {
                int k=0;
                while (k<n && cut[k].point!=points[j]) ++k;
                if (k==n) cut[n++]={points[j],0};
                cut[k].mask |= mask[j];
            }
            int savings=0;
            for (int j=0;j<n;++j) savings += std::popcount(cut[j].mask)-1;
            if (savings<5) continue;
            const std::array<int,3> options{rare[a],rare[b],rare[c]};
            int limit = capacity(cut,n,-1,degree,options,q.doubles);
            if (savings==6) for (int j=0;j<n;++j) {
                limit = std::max(limit,capacity(cut,n,j,degree,options,q.doubles));
            }
            if (limit<8) continue;
            assert(limit<=10);
            ++totals[limit];
            out << i << ' ' << a << ' ' << b << ' ' << c << ' ' << limit << '\n';
        }
    }
    assert(out);
    for (int cap=8;cap<=10;++cap) std::cout << "cap " << cap << ": " << totals[cap] << '\n';
}
