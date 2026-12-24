// Independently enumerate the central-rank cases from surviving old-pivot carriers.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Equation = std::array<long long,3>;
constexpr int old_count = 21;
struct OldLine { Mask positive; std::vector<int> order; };
struct Hit { int group,line,original_rank,direction; };
struct Axis { Mask positive,on; std::vector<Hit> hits; };

int diff(Mask positives,Mask on,Mask kept) {
    return 2*std::popcount(positives&kept)+std::popcount(on&kept)-std::popcount(kept);
}

Mask original_hard(const std::vector<OldLine>& lines,Mask kept) {
    Mask hard = kept;
    for (const auto& l : lines) {
        std::vector<int> row;
        for (int i : l.order) if (kept & (Mask{1}<<i)) row.push_back(i);
        if (row.size()>=4) hard &= ~((Mask{1}<<row.front()) | (Mask{1}<<row.back()));
    }
    return hard;
}

bool possible(const std::vector<OldLine>& lines,const Axis& axis,Mask kept,Mask hard,int n,int odd) {
    const int threshold = 2+odd;
    const int target = threshold+1-odd;
    const int axis_diff = std::abs(diff(axis.positive,axis.on,kept));
    if (axis_diff<threshold) return false;
    const int axial_old = std::popcount(axis.on & kept);
    Mask need = hard & ~axis.on;
    for (int k=0;k<n;++k) {
        const int rank = 2*k+1-n;
        if (std::abs(rank)+axial_old<axis_diff+1-odd) need |= Mask{1}<<(old_count+k);
    }
    if (!need) return true;
    std::vector<std::vector<Mask>> groups(axis.hits.size(),std::vector<Mask>(n,0));
    for (const auto& hit : axis.hits) {
        const auto& l=lines[hit.line];
        Mask on=0;
        std::vector<int> old_order;
        int rank=0;
        for (std::size_t j=0;j<l.order.size();++j) {
            const int i=l.order[j];
            if (!(kept & (Mask{1}<<i))) continue;
            old_order.push_back(i);
            on |= Mask{1}<<i;
            rank += static_cast<int>(j)<hit.original_rank;
        }
        const int size=old_order.size();
        if (size<3) continue;
        const int base=diff(l.positive,on,kept);
        for (int k=0;k<n;++k) {
            const int d=std::abs(base-hit.direction*(2*k+1-n));
            if (d<threshold) continue;
            const int required = d+(target-threshold);
            Mask mask=0;
            for (int j=0;j<size;++j) if (std::abs(2*(j+(j>=rank))-size)>=required) {
                mask |= Mask{1}<<old_order[j];
            }
            if (std::abs(2*rank-size)>=required) mask |= Mask{1}<<(old_count+k);
            groups[hit.group][k] |= mask & need;
        }
    }
    Mask overall=0;
    for (const auto& group : groups) for (Mask m : group) overall |= m;
    if (overall!=need) return false;
    std::unordered_map<Mask,int> states{{0,-1}};
    for (const auto& group : groups) {
        auto after=states;
        for (const auto& [covered,last] : states) for (int k=last+1;k<n;++k) {
            const Mask updated=covered|group[k];
            if (updated==need) return true;
            if (updated==covered) continue;
            auto [entry,inserted]=after.emplace(updated,k);
            if (!inserted) entry->second=std::min(entry->second,k);
        }
        states=std::move(after);
    }
    return false;
}

int main(int argc,char**argv) {
    assert(argc>=4);
    std::ifstream geometry(argv[1]);
    std::ofstream out(argv[2]);
    int old,rich;
    geometry >> old >> rich;
    assert(old==old_count && rich==18);
    std::vector<OldLine> lines(rich);
    for (auto& l : lines) {
        int count;
        geometry >> l.positive >> count;
        l.order.resize(count);
        for (int& i : l.order) geometry >> i;
    }
    std::map<Equation,Axis> axes;
    Equation key{};
    Axis axis;
    int n;
    while (geometry>>key[0]>>key[1]>>key[2]>>axis.positive>>axis.on>>n) {
        axis.hits.resize(n);
        for (auto& h : axis.hits) geometry >> h.group >> h.line >> h.original_rank >> h.direction;
        assert(geometry);
        axes[key]=axis;
    }
    assert(geometry.eof() && axes.size()==34560);
    for (int i=3;i<argc;++i) {
        std::ifstream survivors(argv[i]);
        assert(survivors);
        Mask kept;
        int odd;
        std::array<long,2> carriers{},count_cases{};
        while (survivors>>kept>>odd>>key[0]>>key[1]>>key[2]) {
            const int b=std::popcount(kept);
            const auto hard=original_hard(lines,kept);
            bool accepted=false;
            for (int m=(odd+b)%2;m<=b+odd;m+=2) if (possible(lines,axes.at(key),kept,hard,m,odd)) {
                ++count_cases[odd];
                accepted=true;
                out << kept << ' ' << odd << ' ' << key[0] << ' ' << key[1] << ' ' << key[2] << ' ' << m << '\n';
            }
            carriers[odd]+=accepted;
        }
        assert(survivors.eof() && out);
        std::cout << argv[i] << ": even " << carriers[0] << ' ' << count_cases[0]
                  << ", odd " << carriers[1] << ' ' << count_cases[1] << '\n';
    }
}
