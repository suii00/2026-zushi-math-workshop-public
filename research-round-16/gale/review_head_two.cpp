// Recover each row by the unbounded mex definition, then prove continuation
// by translating the whole used set above the least unused integer.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Row {
    unsigned start, period;
    std::vector<int> offset;
    int operator()(unsigned c) const {
        unsigned i = c < offset.size() ? c : start+(c-start)%period;
        return static_cast<int>(c)+offset[i];
    }
};

unsigned read_number(std::istream& in, unsigned size) {
    unsigned answer = 0;
    for (unsigned i=0; i<size; ++i) {
        int next = in.get();
        if (next<0) throw std::runtime_error("truncated row");
        answer |= static_cast<unsigned>(next) << (8*i);
    }
    return answer;
}

Row read_row(std::istream& in, unsigned b) {
    if (read_number(in,4)!=b) throw std::runtime_error("row order mismatch");
    Row row{read_number(in,4),read_number(in,4),{}};
    if (!row.period || uint64_t(row.start)+row.period>100000000)
        throw std::runtime_error("invalid word length");
    row.offset.reserve(row.start+row.period);
    for (unsigned i=0; i<row.start+row.period; ++i) {
        int raw=read_number(in,2);
        row.offset.push_back(raw<32768 ? raw : raw-65536);
    }
    return row;
}

struct Snapshot {
    int gap;
    std::vector<unsigned> used_above_gap;
    bool operator==(const Snapshot& x) const {
        return gap==x.gap && used_above_gap==x.used_above_gap;
    }
};

uint64_t replay(unsigned b,const std::vector<Row>& rows) {
    unsigned period=1, start=1;
    while (period<=b) period*=2;
    for (unsigned j=2; j<=b; ++j) {
        start=std::max(start,rows[j].start);
        auto common=std::lcm<uint64_t>(period,rows[j].period);
        if (common>100000000) throw std::runtime_error("too long for this replay");
        period=static_cast<unsigned>(common);
    }
    // Past outputs may at first leave holes that are unrelated to the eventual
    // input period. After a full period of eventual outputs the snapshot is compared.
    start+=period;
    std::vector<uint8_t> used;
    std::vector<unsigned> blocked;
    unsigned gap=0;
    auto snapshot = [&](unsigned time) {
        Snapshot out{static_cast<int>(gap)-static_cast<int>(time),{}};
        for (unsigned j=gap; j<used.size(); ++j)
            if (used[j]) out.used_above_gap.push_back(j-gap);
        return out;
    };
    Snapshot initial{};
    for (unsigned c=0; c<start+period; ++c) {
        if (c==start) initial=snapshot(c);
        auto forbid = [&](int val) {
            if (val<0) throw std::runtime_error("negative parent");
            unsigned v=static_cast<unsigned>(val);
            if (v>=blocked.size()) blocked.resize(v+1);
            blocked[v]=c+1;
        };
        // The other head is still positive in each of the following boundary rows.
        forbid(c ? 1+((c-1)^(b-1)) : 0);  // (0,b)
        forbid(c^b);                        // (1,b)
        forbid(c ? 1+((c-1)^1) : 0);      // (2,0)
        forbid(c^2);                        // (2,1)
        for (unsigned j=2; j<b; ++j) forbid(rows[j](c));
        unsigned d=gap;
        while ((d<used.size() && used[d]) || (d<blocked.size() && blocked[d]==c+1)) ++d;
        if (rows[b](c)!=static_cast<int>(d)) throw std::runtime_error("incorrect mex");
        if (d>=used.size()) used.resize(d+1);
        used[d]=1;
        while (gap<used.size() && used[gap]) ++gap;
    }
    if (!(initial==snapshot(start+period))) throw std::runtime_error("unequal translated sets");
    return start+period;
}

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    unsigned last=std::stoul(argv[2]);
    if (last<2 || last>1000) return 2;
    std::ifstream file(argv[1],std::ios::binary);
    char magic[8];
    if (!file.read(magic,8) || std::string(magic,8)!="GALE2BIN") return 2;
    std::vector<Row> rows(last+1);
    uint64_t cells=0;
    for (unsigned b=2; b<=last; ++b) {
        rows[b]=read_row(file,b);
        cells+=replay(b,rows);
        if (b%10==0 || b==last) std::cout << "through head " << b << ": " << cells
                                          << " global mex values; translated sets agree\n" << std::flush;
    }
    if (file.peek()!=EOF) throw std::runtime_error("extra rows");
}
