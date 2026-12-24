// Independent completion-row replay at heads (2,b). Compare the used-value
// window only at common-period boundaries, then minimize the resulting word.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Row {
    int start = 0;
    int period = 1;
    std::vector<int16_t> offsets;
    int value(int c) const {
        const int pos = c < start ? c : start+(c-start)%period;
        return c+offsets.at(pos);
    }
};

int zero_head(int b, int c) {
    return c == 0 ? 0 : 1+((b-1)^(c-1));
}

Row solve(int b, int limit, const std::vector<Row>& older) {
    const int drift = b+2;
    int phase = 1;
    while (phase <= b) phase *= 2;
    int ready = drift;
    for (int j=2; j<b; ++j) {
        const auto& row = older.at(j);
        const int64_t multiple = std::lcm<int64_t>(phase,row.period);
        if (multiple > limit) throw std::runtime_error("joint period exceeds step limit");
        phase = static_cast<int>(multiple);
        ready = std::max(ready,row.start);
    }
    std::map<std::vector<uint64_t>,int> seen;
    std::vector<int16_t> offsets;
    std::vector<bool> used;
    std::vector<int> blocked;
    int begin = 0, end = 0;
    for (int c=0; c<limit; ++c) {
        if (c>=ready && (c-ready)%phase==0) {
            std::vector<uint64_t> key((2*drift+63)/64);
            int count = 0;
            for (int i=0; i<2*drift; ++i) {
                if (used.at(c-drift+i)) {
                    key[i/64] |= UINT64_C(1) << (i%64);
                    ++count;
                }
            }
            if (count!=drift) throw std::runtime_error("window has wrong cardinality");
            const auto result = seen.emplace(key,c);
            if (!result.second) {
                begin=result.first->second;
                end=c;
                break;
            }
        }
        used.resize(c+drift+1,false);
        blocked.resize(c+drift+1,-1);
        auto forbid = [&](int d) {
            if (d<0) throw std::runtime_error("negative completion");
            if (d<=c+drift) blocked[d]=c;
        };
        forbid(zero_head(b,c));
        forbid(b^c);
        forbid(zero_head(2,c));
        forbid(2^c);
        for (int j=2; j<b; ++j) forbid(older.at(j).value(c));
        int d=std::max(0,c-drift);
        while (d<=c+drift && (used[d] || blocked[d]==c)) ++d;
        if (d>c+drift) throw std::runtime_error("band exhausted");
        used[d]=true;
        offsets.push_back(static_cast<int16_t>(d-c));
    }
    if (!end) throw std::runtime_error("no repeated state within step limit");

    const int len=end-begin;
    std::vector<int> pref(len);
    for (int i=1; i<len; ++i) {
        int j=pref[i-1];
        while (j && offsets[begin+i]!=offsets[begin+j]) j=pref[j-1];
        pref[i]=j+(offsets[begin+i]==offsets[begin+j]);
    }
    int period=len-pref.back();
    if (len%period) period=len;
    int start=begin;
    while (start && offsets[start-1]==offsets[start-1+period]) --start;
    offsets.resize(start+period);
    std::cout << b << ' ' << start << ' ' << period << ' ' << begin << ' ' << end << '\n' << std::flush;
    return {start,period,std::move(offsets)};
}

int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) {
        std::cerr << "usage: head_two MAX_HEAD MAX_STEPS_PER_ROW [BINARY_ROW_FILE]\n";
        return 2;
    }
    int bmax=std::stoi(argv[1]), limit=std::stoi(argv[2]);
    if (bmax<2 || bmax>1000 || limit<1 || limit>100000000) return 2;
    std::cout << "b least_start least_period state_1 state_2\n";
    std::ofstream archive;
    if (argc==4) {
        archive.open(argv[3],std::ios::binary);
        if (!archive) return 3;
        archive.write("GALE2BIN",8);
    }
    auto put = [&](uint32_t x, int n) {
        for (int i=0; i<n; ++i) archive.put(static_cast<char>((x>>(8*i)) & 255));
    };
    std::vector<Row> rows(bmax+1);
    for (int b=2; b<=bmax; ++b) {
        try {
            rows[b]=solve(b,limit,rows);
            if (argc==4) {
                const auto& row=rows[b];
                put(b,4); put(row.start,4); put(row.period,4);
                for (int d:row.offsets) put(static_cast<uint16_t>(d),2);
                if (!archive) throw std::runtime_error("row archive write failed");
            }
        }
        catch (const std::exception& ex) {
            std::cerr << "stopped before b=" << b << ": " << ex.what() << '\n';
            return 1;
        }
    }
}
