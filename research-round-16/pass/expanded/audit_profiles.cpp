// Independent checker. Play sorted triples in lexicographic order, skipping
// already-covered pairs. A live uncovered triple has no winning reduction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = unsigned __int128;
using WordPair = std::array<uint64_t,2>;
static_assert(std::endian::native == std::endian::little);

#include "legal_table.hpp"

Mask replay(const LegalTable& table,const std::array<unsigned,3>& head) {
    std::array<unsigned,3> axis{0,1,2};
    std::sort(axis.begin(),axis.end(),[&](unsigned i,unsigned j){return head[i]<head[j];});
    const unsigned i=axis[0],j=axis[1],k=axis[2];
    Mask key=0;
    unsigned base=0;
    for(unsigned w: {1U,2U,4U}) {
        std::array<unsigned,3> digit{};
        for (digit[i]=0;digit[i]<w;++digit[i]) for(digit[j]=0;digit[j]<w;++digit[j]) {
            unsigned c=table.get(w*head[i]+digit[i],w*head[j]+digit[j]);
            if(c/w!=head[k]) continue;
            digit[k]=c%w;
            key |= Mask(1)<<(base+digit[0]*w*w+digit[1]*w+digit[2]);
        }
        base+=w*w*w;
    }
    return key;
}

int main(int argc,char** argv) {
    if(argc!=3) {std::cerr<<"usage: audit_profiles SIDE WITNESSES_BIN\n";return 2;}
    unsigned n=std::stoul(argv[1]);
    if(n<16 || n>32768 || !std::has_single_bit(n)) return 2;
    LegalTable table(n);
    std::ifstream input(argv[2],std::ios::binary);
    if(!input) throw std::runtime_error("missing witnesses");
    std::vector<WordPair> checked;
    if(std::filesystem::file_size(argv[2])%16) throw std::runtime_error("partial record");
    checked.reserve(std::filesystem::file_size(argv[2])/16);
    WordPair record;
    while(input.read(reinterpret_cast<char*>(record.data()),sizeof(record))) {
        auto [lo,packed]=record;
        uint64_t hi=packed>>48;
        std::array<unsigned,3> head{unsigned((packed>>32)&65535),unsigned((packed>>16)&65535),unsigned(packed&65535)};
        if(*std::max_element(head.begin(),head.end())>=n/2) throw std::runtime_error("invalid prefix");
        Mask actual=replay(table,head);
        if(uint64_t(actual)!=lo || (actual>>64)!=hi) throw std::runtime_error("incorrect suffix reply");
        checked.push_back({hi,lo});
    }
    if(!input.eof()) throw std::runtime_error("read failed");
    std::sort(checked.begin(),checked.end());
    if(std::adjacent_find(checked.begin(),checked.end())!=checked.end()) throw std::runtime_error("duplicate profile");
    std::cout<<"sorted legal positions side "<<n<<"; different replayed 73-bit profiles "<<checked.size()<<std::endl;
}
