#pragma once
// The two prior proof programs have their own main functions. Include
// standard headers first so that each old program can have a private namespace.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Keep assertions enabled
#endif

namespace rank_three {
using Packed = std::vector<std::array<int,41>>;

template <class Rows>
Packed pack(const Rows &rows) {
    Packed data(rows.size());
    for (size_t i=0; i<rows.size(); ++i) {
        static_assert(std::tuple_size_v<decltype(rows[i].v)> == 40);
        data[i][0]=rows[i].t;
        std::copy(rows[i].v.begin(),rows[i].v.end(),data[i].begin()+1);
    }
    return data;
}

template <class Rows>
Rows unpack(const Packed &data) {
    Rows rows(data.size());
    for (size_t i=0; i<data.size(); ++i) {
        rows[i].t=data[i][0];
        std::copy(data[i].begin()+1,data[i].end(),rows[i].v.begin());
    }
    return rows;
}

struct ContactRows {
    Packed cactus,trees,three,four;
};
ContactRows contacts();

template <class Rows>
void write(std::ostream &out,const Rows &rows) {
    out << rows.size() << '\n';
    for (const auto &r:rows) {
        out << r.t;
        for (int value:r.v) out << ' ' << value;
        out << '\n';
    }
}

template <class Rows>
void read(std::istream &in,Rows &rows,size_t expected) {
    size_t size;
    assert((in >> size) && size==expected);
    rows.resize(size);
    for (auto &r:rows) {
        assert((in >> r.t) && (r.t==0 || r.t==1));
        for (int &value:r.v) assert(in >> value);
    }
}
} // namespace rank_three
