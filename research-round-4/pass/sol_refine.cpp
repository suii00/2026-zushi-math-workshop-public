// Full-grid direct legal-move DP. No completion table, XOR formula or sorting.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

using U64 = uint64_t;
using Old = std::array<U64,3>;
using Extra = std::array<U64,8>;
struct Profile { Old old{}; Extra extra{}; };

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    constexpr int N=1024;
    std::array<std::vector<uint8_t>,6> last;
    for(auto& m:last) m.resize(N*N);
    std::unordered_map<int,Profile> pfs;
    pfs.reserve(400000);
    for(int a=0;a<N;++a) for(int b=0;b<N;++b) for(int c=0;c<N;++c) {
        int ab=a*N+b,ac=a*N+c,bc=b*N+c;
        const bool spent_loses = !(last[0][ab] || last[1][ac] || last[2][bc]);
        if(spent_loses) last[0][ab]=last[1][ac]=last[2][bc]=1;
        if(last[3][ab] || last[4][ac] || last[5][bc] || (spent_loses && (a||b||c)))
            continue;
        last[3][ab]=last[4][ac]=last[5][bc]=1;
        for(int d=0;d<4;++d) {
            int r=1<<d, A=a/r,B=b/r,C=c/r;
            if(std::max({A,B,C})>=256) continue;
            auto& pf=pfs[(A*256+B)*256+C];
            int idx=((a%r)*r+b%r)*r+c%r;
            if(d<3) pf.old[d]|=U64{1}<<idx;
            else pf.extra[idx/64]|=U64{1}<<(idx%64);
        }
    }
    // The explicit old-zero split uses 00000000/00000000/00000010
    // versus 00000001/00000010/00000010, followed by low triple (1,0,5).
    assert(!pfs.count(2) && !pfs.count(127));
    const auto& small_split=pfs.at((1*256+2)*256+2);
    assert((small_split.old==Old{}) && ((small_split.extra[1]>>(69-64))&1));
    pfs[127]={};
    std::map<Old,std::set<Extra>> grouped;
    for(auto [k,m]:pfs) {
        auto& bucket=grouped[m.old];
        if(std::max({k>>16,(k>>8)&255,k&255})<128) bucket.insert(m.extra);
    }
    int split=0,extra=0,small=0,joint=0;
    std::set<Extra> marginal;
    std::ofstream out(argv[1],std::ios::binary);
    auto write=[&](U64 x){for(int i=0;i<8;++i) out.put(char(x>>(8*i)));};
    for(auto& [old,newset]:grouped) {
        for(auto m:old) write(m);
        write(newset.size());
        if(!newset.empty()) ++small;
        joint += newset.size();
        for(auto& m:newset) {
            marginal.insert(m);
            for(auto part:m) write(part);
        }
        if(newset.size()>1) { ++split; extra += newset.size()-1; }
    }
    out.close(); assert(out);
    assert(grouped.size()==107644 && split==4361 && extra==29472);
    assert(small==30718 && joint==60190 && marginal.size()==53968 && grouped.at(Old{}).size()==5258);
    std::cout<<"old signatures="<<grouped.size()<<"; split old signatures="<<split
             <<"; extra states="<<extra<<"; numerical lower bound="<<grouped.size()+extra<<'\n';
    std::cout<<"small old="<<small<<"; small joint="<<joint<<"; 3-column marginal="
             <<marginal.size()<<"; refinements of the old zero mask="<<grouped.at(Old{}).size()<<'\n';
}
