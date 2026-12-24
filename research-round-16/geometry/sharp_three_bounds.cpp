// Exclude every cell product using lines through an old point and a new point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Point = std::array<int64_t,3>;
using Endpoints = std::array<Point,2>;
using Wide = __int128;
int sign(Wide x) {return (x>0)-(x<0);}
int side(const Point& a,const Point& b,const Point& c) {
    return sign((Wide(a[1])*b[2]-Wide(a[2])*b[1])*c[0]
               +(Wide(a[2])*b[0]-Wide(a[0])*b[2])*c[1]
               +(Wide(a[0])*b[1]-Wide(a[1])*b[0])*c[2]);
}
int line_side(const Point& l,const Point& p) {
    return sign(Wide(l[0])*p[0]+Wide(l[1])*p[1]+Wide(l[2])*p[2]);
}

struct Cell {
    Endpoints ends;
    Point sample;
    std::vector<std::pair<int,int>> old_scores;
    bool singleton() const {return ends[0]==ends[1];}
};
struct Group {
    std::vector<int> signs, members;
    uint32_t positive=0,negative=0;
};
struct Range {int low, high;};

Range signs_on_cells(const Endpoints& p,const Point& old,const Endpoints& q) {
    int lo=1,hi=-1;
    for(const auto& x:p) for(const auto& y:q) {
        int s=side(x,old,y);
        lo=std::min(lo,s); hi=std::max(hi,s);
    }
    // All corner coefficients have positive weight in an open cell, also
    // for rays with one ideal endpoint. A singleton just repeats a corner.
    if(lo>=0) return {hi,hi};
    if(hi<=0) return {lo,lo};
    return {-1,1};
}

bool has_balancing_line(const Cell& p,const Cell& q,const Cell& r,const std::vector<Point>& old) {
    for(const auto& [i,score]:p.old_scores) {
        auto x=signs_on_cells(p.ends,old[i],q.ends);
        auto y=signs_on_cells(p.ends,old[i],r.ends);
        if(score+x.low+y.low>=-1 && score+x.high+y.high<=1) return true;
    }
    return false;
}

int main(int argc,char** argv) {
    if(argc!=2) {std::cerr<<"usage: sharp_three_bounds CELLS\n";return 2;}
    std::ifstream in(argv[1]);
    int old_count,cell_count,line_count;
    if(!(in>>old_count>>cell_count>>line_count) || old_count!=21 || !cell_count || line_count>32)
        throw std::runtime_error("invalid inventory");
    std::vector<Point> old(old_count), lines(line_count);
    std::vector<Cell> cells(cell_count);
    std::vector<int> scores(line_count);
    auto read=[&](Point& p) {
        for(auto& x:p) if(!(in>>x) || x < -1000000000LL || x > 1000000000LL)
            throw std::runtime_error("coordinate outside checked determinant range");
    };
    for(auto& p:old) read(p);
    for(auto& cell:cells) {
        read(cell.ends[0]);read(cell.ends[1]);
        for(unsigned i=0;i<3;++i) cell.sample[i]=cell.ends[0][i]+cell.ends[1][i];
        if(cell.sample[2]<=0) throw std::runtime_error("nonaffine sample");
    }
    for(int i=0;i<line_count;++i) {
        read(lines[i]);in>>scores[i];
        int d=0;for(auto& p:old)d+=line_side(lines[i],p);
        if(d!=scores[i]||std::abs(d)<2||std::abs(d)>4) throw std::runtime_error("invalid old score");
    }
    std::map<std::vector<int>,std::vector<int>> classes;
    for(int i=0;i<cell_count;++i) {
        auto& cell=cells[i];
        std::vector<int> signs(line_count);
        for(int j=0;j<line_count;++j) signs[j]=sign(scores[j])*line_side(lines[j],cell.sample);
        classes[signs].push_back(i);
        for(int j=0;j<old_count;++j) {
            int d=0;for(auto& p:old)d+=side(cell.sample,old[j],p);
            if(std::abs(d)<=3) cell.old_scores.emplace_back(j,d);
        }
    }
    std::vector<Group> groups;
    for(auto& [signs,indices]:classes) {
        Group g{signs,indices};
        for(int j=0;j<line_count;++j) {
            if(signs[j]>0) g.positive|=1U<<j;
            if(signs[j]<0) g.negative|=1U<<j;
        }
        groups.push_back(std::move(g));
    }
    uint64_t profile_triples=0,products=0,left=0;
    for(size_t a=0;a<groups.size();++a) for(size_t b=a;b<groups.size();++b) {
        uint32_t positive=0,nonnegative=0;
        bool possible=true;
        for(int j=0;j<line_count;++j) {
            int d=std::abs(scores[j])+groups[a].signs[j]+groups[b].signs[j];
            if(d==0) {possible=false; break;}
            if(d==1) positive|=1U<<j;
            if(d==2) nonnegative|=1U<<j;
        }
        if(!possible) continue;
        for(size_t c=b;c<groups.size();++c) {
            if((positive&~groups[c].positive)||(nonnegative&groups[c].negative)) continue;
            ++profile_triples;
            for(int p:groups[a].members) for(int q:groups[b].members) {
                if((a==b&&p>q)||(p==q&&cells[p].singleton())) continue;
                for(int r:groups[c].members) {
                    if((b==c&&q>r)||(q==r&&cells[q].singleton())) continue;
                    ++products;
                    const auto& x=cells[p]; const auto& y=cells[q]; const auto& z=cells[r];
                    if(!has_balancing_line(x,y,z,old) && !has_balancing_line(y,x,z,old)
                        && !has_balancing_line(z,x,y,old)) ++left;
                }
            }
        }
    }
    std::cout<<groups.size()<<" old sign profiles, "<<profile_triples<<" compatible profile triples, "
             <<products<<" cell products, "<<left<<" without forced imbalance <=1\n";
    return left?1:0;
}
