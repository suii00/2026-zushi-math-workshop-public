// Validate candidate rows by legal moves and involution, independently of
// the greedy constructor. Count distinguishable equal-high-tail languages.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>

struct Candidate {
    unsigned start, period;
    std::vector<int16_t> delta;
    int offset(unsigned c) const {
        return delta[c < delta.size() ? c : start+(c-start)%period];
    }
    int value(unsigned c) const { return static_cast<int>(c)+offset(c); }
};

unsigned read_uint(std::istream& in,int bytes) {
    unsigned v=0;
    for (int i=0; i<bytes; ++i) {
        const int ch=in.get();
        if (ch==EOF) throw std::runtime_error("truncated archive");
        v |= static_cast<unsigned>(ch) << (8*i);
    }
    return v;
}

void validate(const std::vector<Candidate>& rows,unsigned b) {
    const auto& current=rows[b];
    const int D=static_cast<int>(b)+2;
    const auto p=current.period;
    // A circular word is primitive iff none of the lengths p/l (l prime
    // dividing p) is a period. Check the starts separately.
    auto check_divisor = [&](unsigned l) {
        bool same=true;
        for (unsigned j=0; j<p && same; ++j)
            same=current.offset(current.start+j)==current.offset(current.start+(j+p/l)%p);
        if (same) throw std::runtime_error("nonminimal period");
    };
    unsigned rest=p;
    for (unsigned l=2; l<=rest/l; ++l) {
        if (rest%l) continue;
        check_divisor(l);
        while (rest%l==0) rest/=l;
    }
    if (rest>1) check_divisor(rest);
    if (current.start && current.offset(current.start-1)==current.offset(current.start+p-1))
        throw std::runtime_error("nonminimal start");

    unsigned phase=1;
    while (phase<=b) phase*=2;
    unsigned threshold=current.start+D+1;
    for (unsigned j=2; j<=b; ++j) {
        const uint64_t multiple=std::lcm<uint64_t>(phase,rows[j].period);
        if (multiple>100000000) throw std::runtime_error("audit period limit");
        phase=static_cast<unsigned>(multiple);
        threshold=std::max(threshold,rows[j].start+1);
    }
    const int end=static_cast<int>(threshold+phase);
    std::vector<int> forbidden(end+2*D+2,-1);
    for (int c=0; c<end; ++c) {
        const int d=current.value(c);
        if (d<0 || std::abs(d-c)>D || current.value(d)!=c)
            throw std::runtime_error("partner or displacement");
        // The complete set of losing destinations when reducing a fixed head.
        forbidden[c==0 ? 0 : (static_cast<int>(b-1)^(c-1))+1]=c;
        forbidden[b^c]=c;
        forbidden[c==0 ? 0 : (1^(c-1))+1]=c;
        forbidden[2^c]=c;
        for (unsigned j=2; j<b; ++j) forbidden[rows[j].value(c)]=c;
        if (forbidden[d]==c) throw std::runtime_error("losing-to-losing head move");
        // If neither tail can be lowered to its partner, at least one head
        // must be reducible to a losing position.
        for (int e=std::max(0,c-D); e<d; ++e)
            if (current.value(e)>c && forbidden[e]!=c)
                throw std::runtime_error("winning cell with no losing move");
    }
}

using Masks=std::vector<std::unordered_set<uint64_t>>;

void add_word(Masks& words,uint64_t w,unsigned q) {
    unsigned len=1;
    for (;len<=q;++len) {
        if (q%len) continue;
        uint64_t leaf=w&((UINT64_C(1)<<len)-1), expanded=0;
        for (unsigned i=0; i<q; i+=len) expanded |= leaf<<i;
        if (expanded==w) break;
    }
    w&=(UINT64_C(1)<<len)-1;
    uint64_t smallest=w;
    for (unsigned j=1; j<len; ++j) {
        w=(w>>1) | ((w&1)<<(len-1));
        smallest=std::min(w,smallest);
    }
    words[len].insert(smallest);
}

uint64_t count_words(const Masks& words) {
    uint64_t answer=0;
    for (unsigned i=1; i<words.size(); ++i) answer+=i*words[i].size();
    return answer;
}

void collect(Masks& local,const Candidate& row,unsigned b) {
    unsigned q=row.period;
    while (q%2==0) q/=2;
    if (q>63) throw std::runtime_error("odd cycle exceeds 63 bits");
    const unsigned stride=row.period/q;
    std::unordered_set<uint64_t> distinct;
    std::vector<uint64_t> mask(b+3);
    for (unsigned j=0; j<stride; ++j) {
        std::fill(mask.begin(),mask.end(),0);
        for (unsigned z=0; z<q; ++z) {
            const int k=row.offset(row.start+j+z*stride);
            if (k>=0) mask[k]|=UINT64_C(1)<<z;
        }
        for (uint64_t w:mask) distinct.insert(w);
    }
    distinct.insert(0);
    for (uint64_t w:distinct) add_word(local,w,q);
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    std::ifstream in(argv[1],std::ios::binary);
    char magic[8];
    if (!in.read(magic,8) || std::string(magic,8)!="GALE2BIN") return 2;
    const unsigned expected=std::stoul(argv[2]);
    if (expected<2 || expected>1000) return 2;
    std::vector<Candidate> rows(expected+1);
    Masks all(64);
    std::cout << "b start period own_suffix_languages union_suffix_languages\n";
    try {
        for (unsigned b=2; b<=expected; ++b) {
            if (read_uint(in,4)!=b) throw std::runtime_error("wrong head order");
            auto& row=rows[b];
            row.start=read_uint(in,4); row.period=read_uint(in,4);
            if (!row.period || uint64_t(row.start)+row.period>100000000)
                throw std::runtime_error("invalid range");
            row.delta.resize(row.start+row.period);
            for (auto& x:row.delta) {
                const unsigned u=read_uint(in,2);
                x=static_cast<int16_t>(u<32768 ? static_cast<int>(u) : static_cast<int>(u)-65536);
                if (std::abs(int(x))>int(b)+2) throw std::runtime_error("offset outside band");
            }
            validate(rows,b);
            Masks local(64);
            collect(local,row,b);
            for (unsigned j=1; j<64; ++j) all[j].insert(local[j].begin(),local[j].end());
            std::cout << b << ' ' << row.start << ' ' << row.period << ' ' << count_words(local)
                      << ' ' << count_words(all) << '\n' << std::flush;
        }
        if (in.peek()!=EOF) throw std::runtime_error("unexpected extra rows");
    } catch (const std::exception& ex) { std::cerr << ex.what() << '\n'; return 1; }
}
