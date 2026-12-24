// Verify diagonal-prefix separation by directly listing common suffix replies.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

struct Row {
    size_t start, period;
    std::vector<int16_t> displacements;
    int16_t at(size_t b) const {
        if (b >= start+period) b = start+(b-start)%period;
        return displacements.at(b);
    }
};

static uint32_t word(std::istream& input, unsigned bytes) {
    uint32_t value = 0;
    for (unsigned i=0; i<bytes; ++i) {
        const int byte = input.get();
        if (byte == std::char_traits<char>::eof()) throw std::runtime_error("truncated archive");
        value |= uint32_t(byte) << (8*i);
    }
    return value;
}

static Row load(std::istream& input, size_t chosen) {
    for (size_t a=0; a<=chosen; ++a) {
        if (word(input,4) != a) throw std::runtime_error("missing row");
        const size_t start = word(input,4);
        const size_t period = word(input,4);
        if (!period) throw std::runtime_error("empty cycle");
        if (a != chosen) {
            input.seekg(2*(start+period),std::ios::cur);
            if (!input) throw std::runtime_error("truncated row");
            continue;
        }
        Row row{start,period,std::vector<int16_t>(start+period)};
        for (auto& item : row.displacements) {
            const int value = word(input,2);
            item = static_cast<int16_t>(value < 32768 ? value : value-65536);
        }
        return row;
    }
    throw std::runtime_error("missing chosen row");
}

int main(int argc, char** argv) {
    if (argc != 6 && argc != 7)
        throw std::runtime_error("usage: audit_diagonal_prefixes ARCHIVE HEAD START PERIOD MAX_SUFFIX [CARRY]");
    const size_t a = std::stoul(argv[2]);
    const size_t start = std::stoul(argv[3]);
    const size_t period = std::stoul(argv[4]);
    const unsigned max_suffix = std::stoul(argv[5]);
    const int carry = argc == 7 ? std::stoi(argv[6]) : 0;
    if (!period || (carry != 0 && carry != 1) || max_suffix > (carry == 0 ? 10 : 50))
        throw std::runtime_error("invalid period, carry, or test depth");
    size_t width = 1;
    while (width <= a) width *= 2;
    std::ifstream input(argv[1],std::ios::binary);
    char magic[8];
    if (!input.read(magic,8) || std::string(magic,8) != "PASSRBIN")
        throw std::runtime_error("wrong archive header");
    const Row a_row = load(input,a);
    auto mask_cell = [&](size_t z, size_t r) {
        const int16_t drift = a_row.at(z*width+r);
        const int64_t last = int64_t(r)+drift;
        return last >= carry*int64_t(width) && last < (carry+1)*int64_t(width) ? drift : INT16_MIN;
    };

    const size_t whole_start = (a_row.start+width-1)/width;
    const size_t whole_period = a_row.period/std::gcd(a_row.period,width);
    for (size_t z=start; z<std::max(start,whole_start)+whole_period; ++z)
        for (size_t r=0; r<width; ++r)
            if (mask_cell(z,r) != mask_cell(z+period,r))
                throw std::runtime_error("candidate block tail fails at head "+std::to_string(z));

    const size_t heads = start+period;
    std::vector<int16_t> cells(heads*width);
    std::vector<size_t> order(heads);
    std::vector<uint32_t> color(heads);
    for (size_t z=0; z<heads; ++z)
        for (size_t r=0; r<width; ++r) cells[z*width+r] = mask_cell(z,r);
    auto row_before = [&](size_t x, size_t y) {
        const auto first=cells.begin()+width*x, second=cells.begin()+width*y;
        return std::lexicographical_compare(first,first+width,second,second+width);
    };
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),row_before);
    uint32_t colors = 1;
    for (size_t i=1; i<heads; ++i) {
        if (row_before(order[i-1],order[i])) ++colors;
        color[order[i]] = colors-1;
    }

    const size_t suffixes = carry == 0 ? (size_t(1) << (max_suffix+1))-1 : max_suffix+1;
    std::vector<uint32_t> signatures(heads*suffixes);
    auto canonical = [start,period](size_t z) {
        return z<start ? z : start+(z-start)%period;
    };
    for (size_t z=0; z<heads; ++z) {
        size_t out=z*suffixes;
        if (carry == 0) {
            for (size_t radix=1; radix<=(size_t(1) << max_suffix); radix*=2) {
                for (size_t bits=0; bits<radix; ++bits)
                    signatures[out++]=color[canonical(z*radix+bits)];
            }
        }
        else {
            size_t head=z;
            for (unsigned d=0; d<=max_suffix; ++d) {
                signatures[out++]=color[head];
                head=canonical(2*head+1);
            }
        }
    }
    auto signature_before = [&](size_t x, size_t y) {
        const auto first=signatures.begin()+suffixes*x, second=signatures.begin()+suffixes*y;
        return std::lexicographical_compare(first,first+suffixes,second,second+suffixes);
    };
    std::sort(order.begin(),order.end(),signature_before);
    size_t distinct = 1;
    for (size_t i=1; i<heads; ++i)
        if (signature_before(order[i-1],order[i])) ++distinct;
    std::cout << "head " << a << ", block width " << width << ", valid tail "
              << start << ' ' << period << ", carry " << carry << ", " << colors << " block colors\n";
    std::cout << distinct << '/' << heads << " pairwise distinct signatures on "
              << suffixes << " carry-preserving suffixes of lengths 0 through " << max_suffix << '\n';
    if (carry == 1) {
        size_t counts[2]={0,0}, previous[2]={heads,heads};
        for (size_t z : order) {
            if (z < 3) continue;
            const size_t parity = z%2;
            if (previous[parity] == heads || signature_before(previous[parity],z))
                ++counts[parity];
            previous[parity] = z;
        }
        std::cout << "prefixes z>=3: " << counts[0] << " even signatures and "
                  << counts[1] << " odd signatures\n";
    }
    return 0;
}
