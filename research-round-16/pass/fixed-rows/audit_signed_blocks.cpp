// Extract the least tail periods of the three carry classes from the row archive.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

struct Row {
    int64_t start, period;
    std::vector<int16_t> displacement;

    int16_t at(int64_t position) const {
        if (position >= start+period) position = start+(position-start)%period;
        return displacement.at(position);
    }
};

struct Tail {
    int64_t start;
    uint64_t period;
};

static uint32_t little(std::istream& input, unsigned size) {
    uint32_t value = 0;
    for (unsigned i=0; i<size; ++i) {
        int byte = input.get();
        if (byte == std::char_traits<char>::eof()) throw std::runtime_error("truncated archive");
        value |= uint32_t(byte) << (8*i);
    }
    return value;
}

static Row read_row(std::istream& input, unsigned index) {
    if (little(input,4) != index) throw std::runtime_error("wrong row index");
    const auto start = little(input,4);
    const auto period = little(input,4);
    if (period == 0) throw std::runtime_error("empty period");
    Row row{start, period, std::vector<int16_t>(int64_t(start)+period)};
    for (int16_t& d : row.displacement) {
        int value = little(input,2);
        if (value >= 32768) value -= 65536;
        if (value < -int(index)-1 || value > int(index)+1)
            throw std::runtime_error("displacement outside certified band");
        d = static_cast<int16_t>(value);
    }
    return row;
}

static uint64_t safe_lcm(uint64_t a, uint64_t b) {
    const uint64_t scaled = a/std::gcd(a,b);
    if (scaled > std::numeric_limits<uint64_t>::max()/b)
        throw std::runtime_error("joint period overflow");
    return scaled*b;
}

static int16_t signed_reply(int16_t drift, int64_t residue, int64_t width, int sign) {
    const int64_t lower = residue+drift;
    const int carry = lower < 0 ? -1 : (lower >= width ? 1 : 0);
    return carry == sign ? drift : std::numeric_limits<int16_t>::max();
}

static Tail exact_slice(const Row& row, int64_t width, int64_t lower_start,
                        const std::vector<int16_t>& cycle, uint64_t coarse_period, int sign) {
    auto has_period = [&](uint64_t trial) {
        const size_t stride = width*trial;
        const size_t length = cycle.size();
        for (size_t i=0; i<length; ++i) {
            const size_t next = i+stride < length ? i+stride : i+stride-length;
            const int64_t residue = i%width;
            if (signed_reply(cycle[i],residue,width,sign) != signed_reply(cycle[next],residue,width,sign))
                return false;
        }
        return true;
    };
    uint64_t period = coarse_period, factorize = coarse_period;
    for (uint64_t prime=2; prime<=factorize/prime; ++prime) {
        if (factorize%prime != 0) continue;
        while (period%prime == 0 && has_period(period/prime)) period /= prime;
        while (factorize%prime == 0) factorize /= prime;
    }
    if (factorize > 1) {
        while (period%factorize == 0 && has_period(period/factorize)) period /= factorize;
    }

    int64_t start = lower_start;
    while (start > 0) {
        const int64_t x = (start-1)*width, y = x+width*period;
        bool equal = true;
        for (int64_t r=0; r<width; ++r) {
            if (signed_reply(row.at(x+r),r,width,sign) != signed_reply(row.at(y+r),r,width,sign)) {
                equal = false;
                break;
            }
        }
        if (!equal) break;
        --start;
    }
    return {start,period};
}

static unsigned ceiling_log(uint64_t n) {
    unsigned exponent = 0;
    if (n > 0) --n;
    while (n != 0) {
        n >>= 1;
        ++exponent;
    }
    return exponent;
}

static uint64_t state_floor(Tail tail) {
    unsigned twos = 0;
    while ((tail.period & 1) == 0) {
        ++twos;
        tail.period >>= 1;
    }
    return tail.period+std::max(twos,ceiling_log(tail.start));
}

static void minimize_zero(const Row& row, unsigned a, int64_t width, Tail tail) {
    const size_t states = tail.start+tail.period;
    std::vector<int16_t> words(states*width);
    std::vector<size_t> order(states), colors(states), classes(states);
    for (size_t z=0; z<states; ++z)
        for (int64_t r=0; r<width; ++r)
            words[z*width+r] = signed_reply(row.at(z*width+r),r,width,0);
    std::iota(order.begin(),order.end(),0);
    auto before = [&](size_t x, size_t y) {
        const auto first = words.begin()+x*width, second = words.begin()+y*width;
        return std::lexicographical_compare(first,first+width,second,second+width);
    };
    std::sort(order.begin(),order.end(),before);
    size_t count = 1;
    for (size_t i=1; i<states; ++i) {
        if (before(order[i-1],order[i])) ++count;
        colors[order[i]] = count-1;
    }
    classes = colors;
    size_t initial = count;
    unsigned rounds = 0;
    auto step = [tail](size_t z, unsigned bit) {
        const size_t target = 2*z+bit;
        const auto start = static_cast<size_t>(tail.start);
        return target < start ? target : start+(target-start)%tail.period;
    };
    for (;;) {
        std::vector<std::tuple<size_t,size_t,size_t>> key(states);
        for (size_t z=0; z<states; ++z)
            key[z] = {colors[z],classes[step(z,0)],classes[step(z,1)]};
        std::sort(order.begin(),order.end(),[&](size_t x, size_t y) { return key[x] < key[y]; });
        size_t next = 1;
        classes[order[0]] = 0;
        for (size_t i=1; i<states; ++i) {
            if (key[order[i-1]] != key[order[i]]) ++next;
            classes[order[i]] = next-1;
        }
        if (next == count) break;
        count = next;
        ++rounds;
    }
    std::cout << "head " << a << " zero-carry: " << states << " prefix/tail representatives, "
              << initial << " output colors, " << rounds << " strict refinement rounds, "
              << count << " minimal DFAO states\n";
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4)
        throw std::runtime_error("usage: audit_signed_blocks ARCHIVE MAX_HEAD [MINIMIZE_HEAD]");
    const unsigned last = std::stoul(argv[2]);
    const unsigned wanted = argc == 4 ? std::stoul(argv[3]) : last+1;
    if (argc == 4 && wanted > last) throw std::runtime_error("minimization head outside the archive");
    std::ifstream input(argv[1],std::ios::binary);
    char header[8];
    if (!input.read(header,8) || std::string(header,8) != "PASSRBIN")
        throw std::runtime_error("wrong archive header");

    std::array<Tail,3> joint{{{0,1},{0,1},{0,1}}};
    std::cout << "a B start_blocks period_blocks minus_start minus_period "
                 "zero_start zero_period plus_start plus_period\n";
    for (unsigned a=0; a<=last; ++a) {
        const Row row = read_row(input,a);
        int64_t width = 1;
        while (width <= a) width *= 2;
        const int64_t lower_start = (row.start+width-1)/width;
        const uint64_t coarse_period = row.period/std::gcd(row.period,width);
        std::vector<int16_t> cycle(width*coarse_period);
        for (size_t i=0; i<cycle.size(); ++i) cycle[i] = row.at(lower_start*width+i);

        std::array<Tail,3> single;
        int64_t merged_start = 0;
        uint64_t merged_period = 1;
        std::cout << a << ' ' << width << ' ' << lower_start << ' ' << coarse_period;
        for (int sign=-1; sign<=1; ++sign) {
            const Tail current = exact_slice(row,width,lower_start,cycle,coarse_period,sign);
            single[sign+1] = current;
            std::cout << ' ' << current.start << ' ' << current.period;
            merged_start = std::max(merged_start,current.start);
            merged_period = safe_lcm(merged_period,current.period);
            joint[sign+1].start = std::max(joint[sign+1].start,current.start);
            joint[sign+1].period = safe_lcm(joint[sign+1].period,current.period);
        }
        std::cout << '\n';
        if (merged_start != lower_start || merged_period != coarse_period)
            throw std::runtime_error("signed tails fail to reconstruct the whole block vector");
        if (single[0].period != single[2].period
            || (single[0].start != single[2].start+1 && (single[0].start != 0 || single[2].start != 0)))
            throw std::runtime_error("opposite signed tails violate involution shift");
        if (wanted == a) minimize_zero(row,a,width,single[1]);
    }
    if (input.peek() != std::char_traits<char>::eof()) throw std::runtime_error("unexpected extra rows");
    for (int e=-1;e<=1;++e) {
        const auto aggregate = joint[e+1];
        std::cout << "sign " << e << ": joint start " << aggregate.start
                  << ", joint period " << aggregate.period
                  << ", binary DFAO state floor " << state_floor(aggregate) << '\n';
    }
    const Tail nonnegative{std::max(joint[1].start,joint[2].start),safe_lcm(joint[1].period,joint[2].period)};
    std::cout << "signs (0,+1): joint start " << nonnegative.start
              << ", joint period " << nonnegative.period
              << ", binary DFAO state floor " << state_floor(nonnegative) << '\n';
}
