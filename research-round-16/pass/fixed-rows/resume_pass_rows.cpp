// Extend an existing PASSRBIN prefix using the unchanged mex row generator.
#define main initial_pass_rows_main
#include "pass_rows.cpp"
#undef main

#include <filesystem>
#include <string>

static uint32_t read_little(std::istream& source, unsigned bytes) {
    uint32_t result = 0;
    for (unsigned i=0; i<bytes; ++i) {
        const int value = source.get();
        if (value == std::char_traits<char>::eof()) throw std::runtime_error("truncated input row");
        result |= uint32_t(value) << (8*i);
    }
    return result;
}

static void write_little(std::ostream& destination, uint32_t value, unsigned bytes) {
    for (unsigned i=0; i<bytes; ++i) destination.put(static_cast<char>((value >> (8*i)) & 255));
}

static std::vector<Row> load_old(const std::filesystem::path& path) {
    std::ifstream source(path,std::ios::binary);
    char magic[8];
    if (!source.read(magic,8) || std::string(magic,8) != "PASSRBIN")
        throw std::runtime_error("wrong row archive header");
    std::vector<Row> rows;
    while (source.peek() != std::char_traits<char>::eof()) {
        const size_t head = rows.size();
        if (read_little(source,4) != head) throw std::runtime_error("nonconsecutive row index");
        const uint32_t start = read_little(source,4);
        const uint32_t period = read_little(source,4);
        if (period == 0 || uint64_t(start)+period > 100000000) throw std::runtime_error("invalid old row extent");
        auto& row = rows.emplace_back();
        row.start = static_cast<int>(start);
        row.period = static_cast<int>(period);
        row.offsets.resize(start+period);
        for (int16_t& d : row.offsets) {
            const int value = read_little(source,2);
            d = static_cast<int16_t>(value < 32768 ? value : value-65536);
            if (std::abs(int(d)) > int(head)+1) throw std::runtime_error("old displacement exceeds the band");
        }
    }
    return rows;
}

int main(int argc, char** argv) {
    if (argc != 5)
        throw std::runtime_error("usage: resume_pass_rows PREVIOUS MAX_HEAD MAX_STEPS_PER_ROW OUTPUT");
    const std::filesystem::path source(argv[1]), target(argv[4]);
    const int maximum = std::stoi(argv[2]), limit = std::stoi(argv[3]);
    if (maximum < 0 || maximum > 1000 || limit < 1 || limit > 100000000)
        throw std::runtime_error("row or step limit out of range");
    auto rows = load_old(source);
    const int start = static_cast<int>(rows.size());
    if (maximum < start) throw std::runtime_error("no new rows requested");
    std::filesystem::copy_file(source,target);
    std::ofstream out(target,std::ios::binary | std::ios::app);
    if (!out) throw std::runtime_error("could not open new archive");
    std::cout << "a least_start least_period state_1 state_2\n";
    for (int a=start; a<=maximum; ++a) {
        try {
            const auto& row = rows.emplace_back(solve(a,limit,rows));
            write_little(out,a,4);
            write_little(out,row.start,4);
            write_little(out,row.period,4);
            for (int d : row.offsets) write_little(out,static_cast<uint16_t>(d),2);
            out.flush();
            if (!out) throw std::runtime_error("new row write failed");
        }
        catch (const std::exception& ex) {
            std::cerr << "stopped before a=" << a << ": " << ex.what() << '\n';
            return 1;
        }
    }
}
