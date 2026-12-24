// Direct independent reply-vector replay. Use the same 27 concrete high words
// for all low prefixes and record exact 27-bit acceptance masks in a bit set.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

static unsigned get(std::istream& f,int n) {
    unsigned x=0;
    for (int i=0; i<n; ++i) {
        const int z=f.get();
        if (z<0) throw std::runtime_error("truncated");
        x|=unsigned(z)<<(8*i);
    }
    return x;
}

struct Used {
    std::vector<uint64_t> words=std::vector<uint64_t>(1u<<21);
    uint64_t count=0;
    bool add(uint32_t mask) {
        const uint64_t bit=UINT64_C(1)<<(mask%64);
        auto& w=words[mask/64];
        if (w&bit) return false;
        w|=bit; ++count; return true;
    }
    bool has(uint32_t mask) const { return (words[mask/64]>>(mask%64))&1; }
};

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    std::ifstream f(argv[1],std::ios::binary);
    char magic[8];
    if (!f.read(magic,8) || std::string(magic,8)!="GALE2BIN") return 2;
    const int expected=std::stoi(argv[2]);
    if (expected<2 || expected>1000) return 2;
    Used global;
    // A gap greater than the band witnesses the zero 27-bit signature.
    global.add(0);
    std::cout << "b distinct replies to the common high words z=1,...,27\n";
    for (int b=2; b<=expected; ++b) {
        if (get(f,4)!=unsigned(b)) return 3;
        const unsigned start=get(f,4), p=get(f,4);
        if (!p || uint64_t(start)+p>100000000) return 3;
        const unsigned stride=p&-p, odd=p/stride;
        if (27%odd) return 3;
        for (unsigned i=0; i<start; ++i) get(f,2);
        std::vector<int> cycle(p);
        for (auto& x:cycle) {
            unsigned u=get(f,2);
            x=u<32768 ? int(u) : int(u)-65536;
            if (std::abs(x)>b+2) return 3;
        }
        const uint64_t highScale=uint64_t(stride)<<36;
        if ((highScale-stride)%p || highScale <= uint64_t(start)+3*p+2*b+4) return 3;
        // All low coordinates are made positive and sorted. k is the gap.
        // r can advance by any multiple of p without changing these words.
        const uint64_t anchor=start+p*(uint64_t(b)/p+1);
        std::vector<uint32_t> patterns(b+3);
        for (unsigned j=0; j<stride; ++j) {
            std::fill(patterns.begin(),patterns.end(),0);
            const uint64_t r=anchor+j;
            for (unsigned z=1; z<=27; ++z) {
                const uint64_t c=highScale*z+r;
                const int k=cycle[(c-start)%p];
                if (k>=0) patterns[k]|=1u<<(z-1);
            }
            for (unsigned k=0; k<patterns.size(); ++k) {
                uint32_t mask=patterns[k];
                if (global.has(mask)) continue;
                // An extra stride in the low third and fourth coordinates
                // advances all high responses by one. Its p/stride rotations
                // are attained with low coordinates below highScale.
                for (unsigned phase=0; phase<odd; ++phase) {
                    if (global.add(mask)) {
                        const uint64_t low=r+uint64_t(stride)*phase;
                        if (low<unsigned(b) || low+k>=highScale) return 5;
                        uint32_t actual=0;
                        for (unsigned z=1; z<=27; ++z) {
                            const int64_t c=static_cast<int64_t>(highScale*z+low);
                            const int64_t d=static_cast<int64_t>(highScale*z+low+k);
                            if (c+cycle[(c-start)%p]==d) actual|=1u<<(z-1);
                        }
                        if (actual!=mask) return 6;
                    }
                    mask=(mask>>1)|((mask&1u)<<26);
                }
            }
        }
        std::cout << b << ' ' << global.count << '\n' << std::flush;
    }
    return f.peek()==EOF ? 0 : 4;
}
