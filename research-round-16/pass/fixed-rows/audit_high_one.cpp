// Use the combined fixed-width replies of several large certified rows.
#define main single_head_main
#include "audit_diagonal_prefixes.cpp"
#undef main

#include <limits>
#include <map>

static std::ifstream open_archive(const std::string& path) {
    std::ifstream source(path,std::ios::binary);
    char head[8];
    if (!source.read(head,8) || std::string(head,8) != "PASSRBIN")
        throw std::runtime_error("wrong input archive");
    return source;
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 6 && argc != 7)
        throw std::runtime_error("usage: audit_high_one ROW_ARCHIVE MAX_HEAD [WIDTH RESIDUES FIRST_Z [MAX_GAP]]");
    const bool custom=argc >= 6;
    const size_t width=custom ? std::stoul(argv[3]) : 64;
    const size_t residues=custom ? std::stoul(argv[4]) : 2;
    const size_t first_z=custom ? std::stoul(argv[5]) : 8;
    const int max_gap=argc == 7 ? std::stoi(argv[6]) : (custom ? 1 : 2);
    if (!width || (width & (width-1)) != 0 || !residues || residues > 64)
        throw std::runtime_error("width must be dyadic and residue count between one and 64");
    const size_t max = std::stoul(argv[2]);
    const size_t first_a = (max/width)*width;
    if (!first_a || max_gap < 0 || size_t(max_gap) > max/width+1)
        throw std::runtime_error("invalid high part or largest gap");

    size_t start=0, period=residues;
    {
        auto headers = open_archive(argv[1]);
        for (size_t a=0; a<=max; ++a) {
            if (word(headers,4) != a) throw std::runtime_error("unexpected row index");
            const size_t row_start = word(headers,4), row_period = word(headers,4);
            if (!row_period) throw std::runtime_error("empty row period");
            if (a >= first_a) {
                start = std::max(start,(row_start+width-1)/width);
                const size_t scale = row_period/std::gcd(row_period,width);
                const size_t quotient = period/std::gcd(period,scale);
                if (quotient > std::numeric_limits<size_t>::max()/scale)
                    throw std::runtime_error("joint period overflow");
                period = quotient*scale;
            }
            headers.seekg(2*(row_start+row_period),std::ios::cur);
            if (!headers) throw std::runtime_error("truncated input archive");
        }
    }
    if (start+period <= first_z) throw std::runtime_error("no prefixes in common window");
    const size_t count = start+period-first_z;
    std::cout << "rows " << first_a << " through " << max << ", common start " << start
              << ", period " << period << ", " << count << " prefixes z>=" << first_z << '\n' << std::flush;
    std::vector<int16_t> row_bits(count*width);
    std::vector<size_t> order(count), colors(count), updated(count);
    for (int e=0;e<=max_gap;++e) {
        std::fill(colors.begin(),colors.end(),0);
        std::iota(order.begin(),order.end(),0);
        size_t classes=1;
        for (size_t a=max;;--a) {
            auto input = open_archive(argv[1]);
            const Row row = load(input,a);
            for (size_t z=0; z<count; ++z) {
                for (size_t r=0; r<width; ++r) {
                    const int drift = row.at(width*(z+first_z)+r);
                    const int last = int(r)+drift;
                    row_bits[z*width+r] = e*int(width)<=last && last<(e+1)*int(width) ? drift : INT16_MIN;
                }
            }
            auto less = [&](size_t x, size_t y) {
                if (colors[x] != colors[y]) return colors[x] < colors[y];
                const auto left=row_bits.begin()+width*x, right=row_bits.begin()+width*y;
                return std::lexicographical_compare(left,left+width,right,right+width);
            };
            std::sort(order.begin(),order.end(),less);
            classes=1;
            updated[order[0]]=0;
            for (size_t i=1; i<count; ++i) {
                if (less(order[i-1],order[i])) ++classes;
                updated[order[i]]=classes-1;
            }
            colors.swap(updated);
            if (a == first_a || classes == count) break;
        }
        std::vector<uint64_t> marked(classes,0);
        for (size_t z=0; z<count; ++z) {
            const size_t r=(first_z+z)%residues;
            marked[colors[z]] |= UINT64_C(1) << r;
        }
        if (custom) {
            std::map<uint64_t,size_t> frequencies;
            for (const uint64_t mask : marked) ++frequencies[mask];
            for (const auto& value : frequencies)
                std::cout << "mask " << e << ' ' << value.first << ' ' << value.second << '\n';
            std::cout << "gap " << e << ": " << classes << " colors at all residues" << '\n' << std::flush;
        }
        else {
            size_t by_parity[2]={0,0};
            for (const uint64_t mask : marked) {
                if (mask&1) ++by_parity[0];
                if (mask&2) ++by_parity[1];
            }
            std::cout << "gap " << e << ": " << classes << " colors, " << by_parity[0]
                      << " even and " << by_parity[1] << " odd signatures\n" << std::flush;
        }
    }
}
