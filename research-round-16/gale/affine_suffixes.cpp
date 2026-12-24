// All 27-bit responses to common positive suffixes z=1,...,27. In addition
// to choice of low coordinates, prefix width changes the circular read step.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

unsigned get(std::istream& in, unsigned size) {
    unsigned value=0;
    for (unsigned i=0; i<size; ++i) {
        int ch=in.get();
        if (ch<0) throw std::runtime_error("truncated input");
        value|=static_cast<unsigned>(ch)<<(8*i);
    }
    return value;
}

struct Words {
    std::vector<uint64_t> bits=std::vector<uint64_t>(1u<<21,0);
    unsigned count=0;
    bool has(uint32_t word) const { return (bits[word/64]>>(word%64))&1; }
    void add(uint32_t word) {
        if (!has(word)) {
            bits[word/64]|=uint64_t(1)<<(word%64);
            ++count;
        }
    }
};

uint32_t rotate(uint32_t w) { return (w>>1)|((w&1)<<26); }

uint32_t twice(uint32_t w) {
    uint32_t result=0;
    for (unsigned j=0; j<27; ++j)
        result|=((w>>((2*j)%27))&1u)<<j;
    return result;
}

void include_orbit(Words& all,uint32_t base) {
    uint32_t d=base;
    do {
        if (all.has(d)) break;
        uint32_t r=d;
        do {
            all.add(r);
            r=rotate(r);
        } while (r!=d);
        d=twice(d);
    } while (d!=base);
}

void direct(Words& all, unsigned b, unsigned start, unsigned stride,
            const std::vector<int>& tail, uint64_t anchor) {
    const unsigned p=tail.size(), odd=p/stride;
    std::vector<uint32_t> by_gap(b+3);
    for (unsigned s=0; s<18; ++s) {
        const uint64_t scale=uint64_t(stride)<<(18+s);
        if (scale>std::numeric_limits<uint64_t>::max()/28)
            throw std::runtime_error("heap exceeds replay range");
        for (unsigned j=0; j<stride; ++j) {
            std::fill(by_gap.begin(),by_gap.end(),0);
            for (unsigned z=1; z<=27; ++z) {
                uint64_t c=scale*z+anchor+j;
                int k=tail[(c-start)%p];
                if (k>=0) by_gap[k]|=1u<<(z-1);
            }
            for (unsigned k=0; k<by_gap.size(); ++k) {
                uint32_t w=by_gap[k];
                if (all.has(w)) continue;
                for (unsigned i=0; i<odd; ++i) {
                    if (!all.has(w)) {
                        const uint64_t low=anchor+j+stride*(((1u<<s)*i)%odd);
                        if (low<b || low+k>=scale) throw std::runtime_error("invalid low coordinates");
                        uint32_t actual=0;
                        for (unsigned z=1; z<=27; ++z) {
                            const uint64_t c=scale*z+low;
                            if (tail[(c-start)%p]==int(k)) actual|=1u<<(z-1);
                        }
                        if (actual!=w) throw std::runtime_error("reply mismatch");
                        all.add(actual);
                    }
                    w=rotate(w);
                }
            }
        }
    }
}

void shorter(std::vector<uint64_t>& all,unsigned b,unsigned start,unsigned stride,
             const std::vector<int>& tail) {
    constexpr uint64_t N=uint64_t(27)<<22;
    constexpr uint64_t low27=(uint64_t(1)<<27)-1;
    const unsigned p=tail.size();
    if (N%p) throw std::runtime_error("common suffix shift does not preserve phases");
    std::vector<uint64_t> masks(b+3);
    for (unsigned scale=1; scale<stride; scale*=2) {
        if (scale<=b+2) continue;
        for (unsigned r=0; r<scale; ++r) {
            std::fill(masks.begin(),masks.end(),0);
            const uint64_t first=(N+1)*scale+r;
            if (first<start) throw std::runtime_error("still in the transient");
            unsigned i=(first-start)%p;
            for (unsigned z=0; z<54; ++z) {
                const int k=tail[i];
                if (k>=0 && r+unsigned(k)<scale) masks[k]|=uint64_t(1)<<z;
                i+=scale;
                if (i>=p) i-=p;
            }
            for (unsigned k=0; k<masks.size(); ++k) {
                const uint64_t mask=masks[k];
                if ((mask&low27)==(mask>>27)) continue;
                // Verify with absolute, sorted heaps. The low third coordinate may
                // be smaller than b; every positive high suffix puts it above b.
                uint64_t actual=0;
                for (unsigned z=1; z<=54; ++z) {
                    const uint64_t c=(N+z)*scale+r, d=c+k;
                    if (c<b || r+k>=scale) throw std::runtime_error("invalid completion");
                    if (c+tail[(c-start)%p]==d) actual|=uint64_t(1)<<(z-1);
                }
                if (actual!=mask) throw std::runtime_error("short-word reply mismatch");
                all.push_back(mask);
            }
        }
    }
    std::sort(all.begin(),all.end());
    all.erase(std::unique(all.begin(),all.end()),all.end());
}

int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) return 2;
    bool concrete=argc==4 && std::string(argv[3])=="--direct";
    bool short_width=argc==4 && std::string(argv[3])=="--short";
    if (argc==4 && !concrete && !short_width) return 2;
    unsigned end=std::stoul(argv[2]);
    if (end<2 || end>1000) return 2;
    std::ifstream in(argv[1],std::ios::binary);
    char magic[8];
    if (!in.read(magic,8) || std::string(magic,8)!="GALE2BIN") return 2;
    Words all;
    all.add(0);
    std::vector<uint64_t> short_masks;
    std::cout<<(short_width ? "b distinct 54-bit words with unequal halves\n" :
                "b eventual distinct 27-bit words with variable-width prefixes\n");
    for (unsigned b=2; b<=end; ++b) {
        if (get(in,4)!=b) return 3;
        unsigned start=get(in,4), p=get(in,4), stride=p&-p;
        if (!p || p>100000000 || uint64_t(start)+p>100000000 || 27%(p/stride)) return 4;
        for (unsigned i=0; i<start; ++i) get(in,2);
        std::vector<int> tail(p);
        for (int& v: tail) {
            unsigned u=get(in,2);
            v=u<32768 ? int(u) : int(u)-65536;
            if (std::abs(v)>int(b)+2) throw std::runtime_error("out of band");
        }
        const uint64_t scale=uint64_t(stride)<<18;
        const uint64_t anchor=start + uint64_t(p)*(1+b/p);
        if (scale<=anchor+2*p+b+2 || (scale-stride)%p) return 5;
        if (short_width) {
            shorter(short_masks,b,start,stride,tail);
            std::cout<<b<<" "<<short_masks.size()<<"\n"<<std::flush;
            continue;
        }
        if (concrete) {
            direct(all,b,start,stride,tail,anchor);
            std::cout<<b<<" "<<all.count<<"\n"<<std::flush;
            continue;
        }
        std::vector<uint32_t> by_gap(b+3);
        for (unsigned j=0; j<stride; ++j) {
            std::fill(by_gap.begin(),by_gap.end(),0);
            for (unsigned z=0; z<27; ++z) {
                int k=tail[(j+z*stride)%p];
                if (k>=0) by_gap[k]|=1u<<z;
            }
            for (uint32_t w:by_gap) include_orbit(all,w);
        }
        std::cout<<b<<" "<<all.count<<"\n"<<std::flush;
    }
    return in.peek()==EOF?0:6;
}
