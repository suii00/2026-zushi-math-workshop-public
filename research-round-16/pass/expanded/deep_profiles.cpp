// Finite lower bounds from nested signatures of successively longer suffixes.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include "legal_table.hpp"
#include "mex_table.hpp"

namespace fs = std::filesystem;
static_assert(std::endian::native == std::endian::little);
constexpr size_t parts=64;
constexpr unsigned perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

// Only the implication "unequal fingerprints -> unequal suffix response" is used.
uint64_t weight(uint64_t i) {
    i+=0x9e3779b97f4a7c15ULL;
    i=(i^(i>>30))*0xbf58476d1ce4e5b9ULL;
    i=(i^(i>>27))*0x94d049bb133111ebULL;
    return i^(i>>31);
}

template<size_t H> using Key=std::array<uint64_t,H>;
template<size_t H> using Record=std::array<uint64_t,H+1>;

uint64_t pack(unsigned a,unsigned b,unsigned c) {
    return (uint64_t(a)<<32)|(uint64_t(b)<<16)|c;
}

struct Bit {
    unsigned slot;
    uint64_t data;
};

template<size_t H>
void enumerate(const MexTable& table,unsigned side,const fs::path& dir) {
    std::array<std::ofstream,parts> out;
    for (unsigned i=0;i<parts;++i) {
        out[i].open(dir/("depth-part"+std::to_string(i)),std::ios::binary);
        out[i].exceptions(std::ios::failbit|std::ios::badbit);
    }
    uint64_t emitted=0;
    auto put=[&](const Key<H>& key,uint64_t head) {
        Record<H> r;
        std::copy(key.begin(),key.end(),r.begin()); r[H]=head;
        auto part=weight(key[0]^weight(key[1]))%parts;
        out[part].write(reinterpret_cast<const char*>(r.data()),sizeof(r));
        ++emitted;
    };

    const unsigned limit=side>>H;
    std::vector<std::array<Key<H>,6>> keys(2*limit);
    std::vector<bool> live(2*limit);
    std::vector<unsigned> touched;
    std::array<std::vector<std::array<Bit,6>>,H+1> lookup;
    for (unsigned t=0;t<=H;++t) {
        unsigned w=1U<<t;
        lookup[t].resize(w*w*w);
        for(unsigned x=0;x<w;++x) for(unsigned y=0;y<w;++y) for(unsigned z=0;z<w;++z) {
            unsigned low[]{x,y,z};
            for(unsigned p=0;p<6;++p) {
                const auto& o=perms[p];
                const unsigned digit=(low[o[0]]*w+low[o[1]])*w+low[o[2]];
                auto& v=lookup[t][(x*w+y)*w+z][p];
                if(t<=2) {
                    unsigned k=digit+(t==0?0:t==1?1:9);
                    v={k/64,uint64_t(1)<<(k%64)};
                } else v={t-1,weight(digit)};
            }
        }
    }

    for(unsigned a=0;a<limit;++a) for(unsigned b=a;b<limit;++b) {
        for(unsigned t=0;t<=H;++t) {
            unsigned w=1U<<t;
            for(unsigned x=0;x<w;++x) for(unsigned y=0;y<w;++y) {
                unsigned completed=table.at(a*w+x,b*w+y), c=completed/w;
                if(c<b) continue;
                if(!live[c]) {live[c]=true; touched.push_back(c);}
                const auto& bits=lookup[t][(w*x+y)*w+completed%w];
                for(unsigned p=0;p<6;++p) keys[c][p][bits[p].slot] ^= bits[p].data;
            }
        }
        for (unsigned c:touched) {
            unsigned head[]{a,b,c};
            for(unsigned p=0;p<6;++p) {
                const auto& o=perms[p];
                put(keys[c][p],pack(head[o[0]],head[o[1]],head[o[2]]));
                keys[c][p].fill(0);
            }
            live[c]=false;
        }
        touched.clear();
    }
    put(Key<H>{},pack(0,0,limit-1));
    std::cout<<"candidate records "<<emitted<<std::endl;
}

template<size_t H>
void select(const fs::path& dir) {
    std::ofstream out(dir/"deep-witnesses.bin",std::ios::binary);
    out.exceptions(std::ios::failbit|std::ios::badbit);
    uint64_t children=0,parents=0;
    for(unsigned i=0;i<parts;++i) {
        auto path=dir/("depth-part"+std::to_string(i));
        auto bytes=fs::file_size(path);
        if(bytes%sizeof(Record<H>)) throw std::runtime_error("partial record");
        std::vector<Record<H>> records(bytes/sizeof(Record<H>));
        std::ifstream input(path,std::ios::binary);
        if(bytes && !input.read(reinterpret_cast<char*>(records.data()),bytes)) throw std::runtime_error("failed bucket read");
        std::sort(records.begin(),records.end());
        Key<H> previous{};
        bool first=true;
        for(const auto& r:records) {
            if(first || !std::equal(previous.begin(),previous.end()-1,r.begin())) ++parents;
            if(first || !std::equal(previous.begin(),previous.end(),r.begin())) {
                ++children;
                out.write(reinterpret_cast<const char*>(&r[H]),sizeof(uint64_t));
                std::copy_n(r.begin(),H,previous.begin());
                first=false;
            }
        }
    }
    std::cout<<"distinct children "<<children<<" parents "<<parents<<" additional states "<<children-parents<<std::endl;
}

template<size_t H>
Key<H> replay(const LegalTable& table,uint64_t code,unsigned side) {
    if(code>>48) throw std::runtime_error("invalid prefix packing");
    unsigned head[]{unsigned(code>>32),unsigned((code>>16)&65535),unsigned(code&65535)};
    std::array<unsigned,3> axis{0,1,2};
    std::sort(axis.begin(),axis.end(),[&](unsigned i,unsigned j){return head[i]<head[j];});
    if(head[axis[1]]>=side/(1U<<H) || head[axis[2]]>=2*(side/(1U<<H))) throw std::runtime_error("prefix outside board");
    Key<H> key{};
    unsigned offset=0;
    for(unsigned t=0;t<=H;++t) {
        unsigned w=1U<<t;
        unsigned u[3]{};
        auto i=axis[0],j=axis[1],k=axis[2];
        for(u[i]=0;u[i]<w;++u[i]) for(u[j]=0;u[j]<w;++u[j]) {
            unsigned c=table.get(w*head[i]+u[i],w*head[j]+u[j]);
            if(c/w!=head[k]) continue;
            u[k]=c%w;
            unsigned column=u[2]+w*(u[1]+w*u[0]);
            if(t<3) {
                unsigned bit=offset+column;
                key[bit/64] |= uint64_t(1)<<(bit%64);
            } else {
                key[t-1] ^= weight(column);
            }
        }
        offset+=w*w*w;
    }
    return key;
}

template<size_t H>
void audit(const LegalTable& table,unsigned side,const fs::path& dir) {
    auto path=dir/"deep-witnesses.bin";
    if(fs::file_size(path)%8) throw std::runtime_error("partial head");
    std::ifstream input(path,std::ios::binary);
    if(!input) throw std::runtime_error("missing witnesses");
    std::vector<Key<H>> keys;
    keys.reserve(fs::file_size(path)/8);
    uint64_t head;
    while(input.read(reinterpret_cast<char*>(&head),sizeof(head))) keys.push_back(replay<H>(table,head,side));
    if(!input.eof()) throw std::runtime_error("witness read error");
    std::sort(keys.begin(),keys.end());
    // Three permuted diagonal families share permanent two-column keys.
    const std::array<Key<2>,3> diagonal{
        replay<2>(table,pack(0,3,3),side), replay<2>(table,pack(3,0,3),side),
        replay<2>(table,pack(3,3,0),side)};
    std::array<uint64_t,3> diag_children{},diag_parents{};
    // Per-parent counts also allow independently certified infinite strips to
    // replace their finite contribution without removing any unrelated classes.
    std::ofstream by_base(dir/"base-increments.bin",std::ios::binary);
    by_base.exceptions(std::ios::badbit|std::ios::failbit);
    uint64_t parents=0,within=0;
    for(size_t i=0;i<keys.size();++i) {
        if(i && keys[i]==keys[i-1]) throw std::runtime_error("duplicate child signature");
        bool new_parent=!i || !std::equal(keys[i].begin(),keys[i].end()-1,keys[i-1].begin());
        if(new_parent) ++parents;
        else ++within;
        bool last_of_base=i+1==keys.size() || keys[i][0]!=keys[i+1][0] || keys[i][1]!=keys[i+1][1];
        if(last_of_base) {
            if(within) {
                const std::array<uint64_t,3> rec{keys[i][0],keys[i][1],within};
                by_base.write(reinterpret_cast<const char*>(rec.data()),sizeof(rec));
            }
            within=0;
        }
        for(size_t j=0;j<diagonal.size();++j) {
            if(keys[i][0]==diagonal[j][0] && keys[i][1]==diagonal[j][1]) {
                ++diag_children[j];
                if(new_parent) ++diag_parents[j];
            }
        }
    }
    std::cout<<"independent replay: children "<<keys.size()<<" parents "<<parents<<" additional states "<<keys.size()-parents<<std::endl;
    for(size_t j=0;j<diagonal.size();++j)
        std::cout<<"diagonal "<<j<<" children "<<diag_children[j]<<" parents "<<diag_parents[j]
                 <<" additional "<<diag_children[j]-diag_parents[j]<<std::endl;
}

template<class Fn>
void dispatch(unsigned depth,Fn fn) {
    switch(depth) {
        case 3: return fn.template operator()<3>();
        case 4: return fn.template operator()<4>();
        case 5: return fn.template operator()<5>();
        case 6: return fn.template operator()<6>();
        case 7: return fn.template operator()<7>();
        default: throw std::runtime_error("depth must be 3 to 7");
    }
}

int main(int argc,char** argv) {
    if(argc!=6) {std::cerr<<"usage: deep_profiles make|audit SIDE MIN_DEPTH MAX_DEPTH OUTPUT_DIR\n";return 2;}
    std::string mode=argv[1]; unsigned side=std::stoul(argv[2]);
    unsigned start=std::stoul(argv[3]),stop=std::stoul(argv[4]);
    if(start<3 || stop>7 || start>stop || side>32768 || !std::has_single_bit(side) || (side>>stop)<4) return 2;
    fs::path root=argv[5];
    auto dir=[&](unsigned t){return root/("d"+std::to_string(t));};
    if(mode=="make") {
        MexTable table(side);
        for(unsigned t=start;t<=stop;++t) {
            fs::create_directories(dir(t));
            std::cout<<"mex side "<<side<<" depth "<<t<<std::endl;
            dispatch(t,[&]<size_t H>() {enumerate<H>(table,side,dir(t)); select<H>(dir(t));});
        }
    } else if(mode=="audit") {
        LegalTable table(side);
        for(unsigned t=start;t<=stop;++t) {
            std::cout<<"sorted legal table side "<<side<<" depth "<<t<<std::endl;
            dispatch(t,[&]<size_t H>() {audit<H>(table,side,dir(t));});
        }
    } else return 2;
}
