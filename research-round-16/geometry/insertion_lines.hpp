#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <vector>

using Int = int64_t;
using Point = std::array<Int,3>;
using Wide = __int128;
constexpr int size = 97;

inline Point join(const Point& u,const Point& v) {
    Point a{u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]};
    Int g=std::gcd(std::gcd(a[0],a[1]),a[2]);
    if(!g) throw std::runtime_error("coincident points");
    if((a[2]?a[2]:(a[1]?a[1]:a[0]))<0) g=-g;
    for(auto& x:a) x/=g;
    return a;
}

struct Line {
    std::array<Int,size> value;
    std::array<int,size> sign;
    int old_score=0,old_on=0;
};

struct Catalogue {
    std::array<Point,size> points;
    std::array<std::array<int,size>,size> id;
    std::vector<Line> lines;
    explicit Catalogue(std::istream& in) {
        for(auto& p:points) {
            for(Int& x:p) if(!(in>>x) || x < -28000 || x>28000)
                throw std::runtime_error("bad input or unchecked coordinate bound");
            if(p[2]<=0) throw std::runtime_error("nonfinite point");
        }
        std::map<Point,int> seen;
        for(int i=0;i<size;++i) for(int j=0;j<i;++j) {
            Point l=join(points[i],points[j]);
            auto [it,added]=seen.emplace(l,lines.size());
            id[i][j]=id[j][i]=it->second;
            if(!added) continue;
            Line r{};
            for(int k=0;k<size;++k) {
                auto& p=points[k];
                Int v=l[0]*p[0]+l[1]*p[1]+l[2]*p[2];
                r.value[k]=v; r.sign[k]=(v>0)-(v<0);
                if(k<21) {r.old_score+=r.sign[k]; r.old_on+=v==0;}
            }
            lines.push_back(r);
        }
    }
};

struct Endpoint {
    Int numerator,denominator;
    bool strict;
};
inline int compare(const Endpoint& a,const Endpoint& b) {
    Wide v=Wide(a.numerator)*b.denominator-Wide(b.numerator)*a.denominator;
    return (v>0)-(v<0);
}
