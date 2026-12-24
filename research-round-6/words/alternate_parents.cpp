// Search every ninth-iterate parent at periods 4096..4108 when its old witness
// does not lift. Both parent and child blocks must have equal projected weights.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

std::string expand(const std::string& w) {
    const std::array<std::string,3> images{"0012","112","022"};
    std::string out;
    for (char c : w) out += images.at(c-'0');
    return out;
}

std::vector<int> prefix(const std::string& w, int d, int e) {
    std::vector<int> sums(w.size()+1);
    for (size_t i=0; i<w.size(); ++i)
        sums[i+1] = sums[i] + (w[i]=='0' ? d : w[i]=='1' ? e : 0);
    return sums;
}

struct Cut { int start, period; };
bool cube(const std::vector<int>& sum, Cut cut) {
    auto [s,p] = cut;
    return sum[s]+sum[s+2*p] == 2*sum[s+p] && sum[s+p]+sum[s+3*p] == 2*sum[s+2*p];
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    std::string parent="0";
    for (int k=0; k<9; ++k) parent=expand(parent);
    const std::string child=expand(parent);
    auto positions=prefix(parent,1,0);
    for (size_t i=0; i<positions.size(); ++i) positions[i]+=3*i;
    std::ifstream in(argv[1]); std::string line;
    if (!std::getline(in,line)) return 2;
    constexpr int radius=128;
    std::cout<<"d\te\toriginal_lifts\tparent_count\tparent_start\tparent_period\tchild_start\tchild_period\tmax_shift\n";
    int d,e,s,p;
    while (in>>d>>e>>s>>p) {
        const auto a=prefix(parent,d,e), b=prefix(child,d,e);
        std::vector<Cut> parents;
        for (int h=4096; h<=4108; ++h)
            for (int j=0; j+3*h<=int(parent.size()); ++j)
                if (cube(a,{j,h})) parents.push_back({j,h});
        assert(cube(a,{s,p}) && !parents.empty());
        // An admissible child period is within 2*radius/3 of the length of
        // the whole mapped parent divided by three.
        int lo=int(child.size()), hi=0;
        for (auto [j,h] : parents) {
            int span=positions[j+3*h]-positions[j];
            lo=std::min(lo,(span-2*radius+2)/3); hi=std::max(hi,(span+2*radius)/3);
        }
        std::vector<std::vector<int>> childStarts(hi-lo+1);
        if (d || e) {
            for (int h=lo; h<=hi; ++h)
                for (int j=0; j+3*h<=int(child.size()); ++j)
                    if (cube(b,{j,h})) childStarts[h-lo].push_back(j);
        }
        auto findLift=[&](Cut par, Cut& found, int& cost) {
            int z[4];
            for (int k=0; k<4; ++k) z[k]=positions[par.start+k*par.period];
            for (int h=(z[3]-z[0]-2*radius+2)/3; h<=(z[3]-z[0]+2*radius)/3; ++h) {
                int l=0, r=int(child.size())-3*h;
                for (int k=0; k<4; ++k) {
                    l=std::max(l,z[k]-k*h-radius); r=std::min(r,z[k]-k*h+radius);
                }
                if (l>r) continue;
                int j=l;
                if (d||e) {
                    const auto& starts=childStarts.at(h-lo);
                    auto it=std::lower_bound(starts.begin(),starts.end(),l);
                    if (it==starts.end() || *it>r) continue;
                    j=*it;
                }
                assert(cube(b,{j,h}));
                found={j,h}; cost=0;
                for (int k=0; k<4; ++k) cost=std::max(cost,std::abs(j+k*h-z[k]));
                return true;
            }
            return false;
        };
        Cut par{s,p}, lift{-1,-1}; int cost=-1;
        bool original=findLift(par,lift,cost);
        if (!original) {
            par={-1,-1};
            for (auto candidate:parents)
                if (findLift(candidate,lift,cost)) {par=candidate;break;}
        }
        std::cout<<d<<'\t'<<e<<'\t'<<original<<'\t'<<parents.size()<<'\t'
                 <<par.start<<'\t'<<par.period<<'\t'<<lift.start<<'\t'<<lift.period<<'\t'<<cost<<'\n';
    }
}
