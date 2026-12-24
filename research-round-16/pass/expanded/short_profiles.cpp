// Count exact two-column residual languages. The other executable replays each
// representative against a table generated directly on sorted legal positions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace fs = std::filesystem;
using Mask = unsigned __int128;
using Record = std::array<uint64_t,2>;
static_assert(std::endian::native == std::endian::little);
constexpr size_t buckets = 64;
constexpr unsigned orders[6][3] = {
    {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
};

#include "mex_table.hpp"

unsigned bucket(uint64_t lo,unsigned hi) {
    uint64_t x=lo^(uint64_t(hi)*0x9e3779b97f4a7c15ULL);
    x ^= x>>30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x>>27; x *= 0x94d049bb133111ebULL;
    return (x^(x>>31)) % buckets;
}

void enumerate(const MexTable& table,unsigned side,const fs::path& dir) {
    std::array<std::ofstream,buckets> files;
    for (size_t i=0;i<buckets;++i) {
        files[i].open(dir/("part"+std::to_string(i)),std::ios::binary);
        files[i].exceptions(std::ios::badbit|std::ios::failbit);
    }
    uint64_t records=0;
    auto append=[&](Mask mask,unsigned a,unsigned b,unsigned c) {
        uint64_t lo=mask; unsigned hi=mask>>64;
        Record rec{lo,(uint64_t(hi)<<48)|(uint64_t(a)<<32)|(uint64_t(b)<<16)|c};
        files[bucket(lo,hi)].write(reinterpret_cast<const char*>(rec.data()),sizeof(rec));
        ++records;
    };
    const unsigned head=side/4;
    // Each (width, local a, local b, local c) has a fixed bit in each permutation.
    Mask perm_bits[3][64][6]{};
    for (unsigned t=0;t<3;++t) {
        unsigned w=1U<<t, origin=t==0?0:t==1?1:9;
        for(unsigned x=0;x<w;++x) for(unsigned y=0;y<w;++y) for(unsigned z=0;z<w;++z) {
            unsigned v[]{x,y,z};
            for(unsigned p=0;p<6;++p) {
                const auto& o=orders[p];
                unsigned k=origin+(w*v[o[0]]+v[o[1]])*w+v[o[2]];
                perm_bits[t][(w*x+y)*w+z][p]=Mask(1)<<k;
            }
        }
    }
    std::vector<std::array<Mask,6>> masks(2*head);
    std::vector<unsigned> touched;
    for (unsigned a=0;a<head;++a) for (unsigned b=a;b<head;++b) {
        for (unsigned t=0;t<3;++t) {
            const unsigned w=1U<<t;
            for (unsigned x=0;x<w;++x) for (unsigned y=0;y<w;++y) {
                unsigned completion=table.at(w*a+x,w*b+y);
                unsigned c=completion/w;
                if(c<b) continue;
                auto& values=masks.at(c);
                if(!values[0]) touched.push_back(c);
                const auto& bit=perm_bits[t][(w*x+y)*w+completion%w];
                for (unsigned p=0;p<6;++p) values[p] |= bit[p];
            }
        }
        for (unsigned c:touched) {
            const unsigned v[]{a,b,c};
            for (unsigned p=0;p<6;++p) {
                const auto& o=orders[p];
                append(masks[c][p],v[o[0]],v[o[1]],v[o[2]]);
            }
            masks[c].fill(0);
        }
        touched.clear();
    }
    // For head>=4, F(0,0)=0 and the coordinates after either suffix obey
    // F(a,b)<=a+b+1 < w*(head-1) for 0<=a,b<w.
    append(0,0,0,head-1);
    std::cout<<"candidate records including permutations "<<records<<std::endl;
}

void combine(const fs::path& dir) {
    std::ofstream output(dir/"witnesses.bin",std::ios::binary);
    output.exceptions(std::ios::badbit|std::ios::failbit);
    uint64_t count=0;
    for (size_t k=0;k<buckets;++k) {
        auto path=dir/("part"+std::to_string(k));
        auto bytes=fs::file_size(path);
        if(bytes%sizeof(Record)) throw std::runtime_error("truncated record");
        std::vector<Record> sorted(bytes/sizeof(Record));
        std::ifstream reader(path,std::ios::binary);
        if(bytes && !reader.read(reinterpret_cast<char*>(sorted.data()),bytes))
            throw std::runtime_error("bucket read failed");
        std::sort(sorted.begin(),sorted.end());
        bool first=true; uint64_t last_lo=0,last_hi=0;
        for (const auto& rec:sorted) {
            uint64_t lo=rec[0],hi=rec[1]>>48;
            if(!first && lo==last_lo && hi==last_hi) continue;
            output.write(reinterpret_cast<const char*>(rec.data()),sizeof(rec));
            ++count; first=false; last_lo=lo; last_hi=hi;
        }
    }
    std::cout<<"different exact short profiles "<<count<<std::endl;
}

int main(int argc,char** argv) {
    if(argc!=3) {std::cerr<<"usage: short_profiles POWER_OF_TWO_SIDE OUTPUT_DIR\n";return 2;}
    const unsigned n=std::stoul(argv[1]); fs::path dir=argv[2];
    if(n<16 || n>32768 || !std::has_single_bit(n)) return 2;
    fs::create_directories(dir);
    MexTable table(n);
    std::cout<<"completion table "<<n<<" squared"<<std::endl;
    enumerate(table,n,dir);
    combine(dir);
}
