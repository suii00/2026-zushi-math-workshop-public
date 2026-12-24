#pragma once
#include <algorithm>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

class MexTable {
    unsigned side;
    std::vector<uint16_t> cells;
public:
    explicit MexTable(unsigned n) : side(n), cells(size_t(n)*n) {
        const unsigned words = (2*n+63)/64;
        std::vector<uint64_t> columns(size_t(n)*words), row(words);
        for (unsigned a=0; a<n; ++a) {
            std::fill(row.begin(),row.end(),0);
            for (unsigned b=0; b<n; ++b) {
                auto column = columns.data()+size_t(b)*words;
                const unsigned poison=a^b;
                unsigned j=0;
                for (; j<words; ++j) {
                    uint64_t available=~(row[j]|column[j]);
                    if ((a||b) && j==poison/64) available &= ~(uint64_t(1)<<(poison%64));
                    if (!available) continue;
                    unsigned k=std::countr_zero(available);
                    const unsigned c=64*j+k;
                    if (c>=2*n) throw std::runtime_error("mex exceeds proven bound");
                    row[j] |= uint64_t(1)<<k;
                    column[j] |= uint64_t(1)<<k;
                    cells[size_t(a)*n+b]=c;
                    break;
                }
                if (j==words) throw std::runtime_error("mex missing");
            }
        }
    }
    unsigned at(unsigned a,unsigned b) const { return cells[size_t(a)*side+b]; }
};
