// A second placement enumeration. Test the rotating-line inequality at all
// old pivots using the forced new points and the lines of the remaining ones.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

using Mask=unsigned;
using Point=std::array<int64_t,3>;
int sign(int64_t n) {return (n>0)-(n<0);}
int side(Point l,Point p) {return sign(l[0]*p[0]+l[1]*p[1]+l[2]*p[2]);}
int along(Point x,Point y) {
    int value=sign(x[0]*y[2]-y[0]*x[2]);
    return value ? value : sign(x[1]*y[2]-y[1]*x[2]);
}
using Four=std::array<int,4>;
template <class T> void read(std::istream& in,T& v) {for (auto& x:v) in>>x;}

struct Deletion {
    Mask hard;
    std::vector<Mask> pair,triple;
    std::vector<int> old_score;
    std::vector<std::vector<int8_t>> old_ray;
};

struct System {
    std::vector<Point> old,line,point;
    std::vector<std::vector<int>> crossing;
    std::vector<std::vector<int8_t>> fresh_side,fresh_ray,parallel;
    std::map<Four,Deletion> deletions;
    std::vector<int> slot;

    System(std::istream& data,std::istream& coords) {
        int a,n,q; coords>>a>>n>>q;
        if (a!=21 || n!=153 || q<=0) throw std::runtime_error("unexpected coordinates");
        old.resize(a); line.resize(n); point.resize(q);
        for (auto& x:old) read(coords,x);
        for (auto& x:line) read(coords,x);
        for (auto& x:point) read(coords,x);
        // Three products of these signed coordinates fit into int64_t.
        for (const auto* array:{&old,&line,&point}) for (const Point& p:*array)
            for (int64_t v:p) if (v < -1000000000 || v > 1000000000)
                throw std::runtime_error("coordinate outside safe exact range");
        int n2,q2,np,nd; data>>n2>>q2>>np>>nd;
        if (n!=n2 || q!=q2) throw std::runtime_error("inconsistent input files");
        crossing.resize(n,std::vector<int>(n));
        for (auto& x:crossing) read(data,x);
        for (int i=0;i<np;++i) {std::array<int,3> skip;read(data,skip);}
        slot.assign(q,-1);
        fresh_side.assign(n,std::vector<int8_t>(q));
        fresh_ray.assign(a,std::vector<int8_t>(q));
        parallel.assign(n,std::vector<int8_t>(n,2)); // 2 means variable sign
        for (int l=0;l<n;++l) {
            for (int x=0;x<q;++x) fresh_side[l][x]=side(line[l],point[x]);
            for (int s=0;s<n;++s) if (line[l][0]*line[s][1]==line[l][1]*line[s][0]) {
                auto it=std::find_if(old.begin(),old.end(),[&](Point u){return !side(line[s],u);});
                if (it==old.end()) throw std::runtime_error("missing support point");
                parallel[l][s]=side(line[l],*it);
            }
        }
        for (int j=0;j<a;++j) for (int x=0;x<q;++x) fresh_ray[j][x]=along(point[x],old[j]);
        for (int t=0;t<nd;++t) {
            Four dead;read(data,dead);
            Deletion d;int ns;data>>d.hard>>ns;
            d.pair.resize(n);d.triple.resize(n);d.old_score.resize(n);
            d.old_ray.assign(n,std::vector<int8_t>(a));
            for (int i=0;i<ns;++i) {int l,r;Mask p,tr;data>>l>>p>>tr>>r;d.pair[l]=p;d.triple[l]=tr;}
            for (int l=0;l<n;++l) for (int y=0;y<a;++y) {
                if (std::find(dead.begin(),dead.end(),y)!=dead.end()) continue;
                int s=side(line[l],old[y]);d.old_score[l]+=s;
                if (!s) for (int j=0;j<a;++j) d.old_ray[l][j]+=along(old[y],old[j]);
            }
            deletions.emplace(dead,std::move(d));
        }
        if (!data || !coords) throw std::runtime_error("incomplete data");
    }
};

struct Cell {int id;Mask mask;};
struct Totals {uint64_t supports=0, placements=0, pass=0;};

bool passes(const System& sys,const Deletion& d,const std::vector<int>& lines,
            int pairs,const std::vector<int>& fixed,const std::vector<int>& missing,int free) {
    Mask covered=0;
    for (int i=0;i<int(lines.size());++i) {
        const int l=lines[i];
        int delta=d.old_score[l], variable=free;
        for (int p:fixed) delta+=sys.fresh_side[l][p];
        for (int j=0;j<int(lines.size());++j) {
            if (j==i) continue;
            int s=sys.parallel[l][lines[j]];
            if (s==2) variable+=missing[j]; else delta+=s*missing[j];
        }
        int floor=24;
        for (int j=0;j<=variable;++j) {
            int v=std::abs(delta-variable+2*j);
            if (v>=3) floor=std::min(floor,v);
        }
        Mask potential=i<pairs ? d.pair[l] : d.triple[l];
        for (Mask m=potential; m; m&=m-1) {
            int old=__builtin_ctz(m),ray=d.old_ray[l][old];
            for (int p:fixed) if (!sys.fresh_side[l][p]) ray+=sys.fresh_ray[old][p];
            if (std::abs(ray)+missing[i]>floor) covered|=1u<<old;
        }
    }
    return !(d.hard&~covered);
}

bool test(System& sys,const Deletion& d,const std::vector<int>& lines,int pairs,Totals& stats) {
    std::vector<Cell> cells;
    for (int j=0;j<int(lines.size());++j) for (int i=0;i<j;++i) {
        int p=sys.crossing[lines[i]][lines[j]];
        if (p<0) continue;
        if (sys.slot[p]<0) {sys.slot[p]=cells.size();cells.push_back({p,0});}
        cells[sys.slot[p]].mask|=(1u<<i)|(1u<<j);
    }
    for (const Cell& c:cells) sys.slot[c.id]=-1;
    std::sort(cells.begin(),cells.end(),[](Cell x,Cell y){return __builtin_popcount(x.mask)>__builtin_popcount(y.mask);});
    std::vector<int> fixed,need(lines.size(),3);
    std::fill(need.begin(),need.begin()+pairs,2);
    bool some=false;
    auto walk=[&](auto&& self,int start,int free,int demand)->void {
        if (demand<=free) {
            ++stats.placements;
            if (passes(sys,d,lines,pairs,fixed,need,free-demand)) {++stats.pass;some=true;}
        }
        if (!free) return;
        int bound=free;
        for (int i=start; i<int(cells.size()) && i<start+free; ++i) bound+=__builtin_popcount(cells[i].mask)-1;
        if (demand>bound) return;
        for (int i=start; i<int(cells.size()); ++i) {
            Mask m=cells[i].mask;bool allowed=true;
            for (Mask a=m;a;a&=a-1) if (!need[__builtin_ctz(a)]) allowed=false;
            if (!allowed) continue;
            for (Mask a=m;a;a&=a-1) --need[__builtin_ctz(a)];
            fixed.push_back(cells[i].id);
            self(self,i+1,free-1,demand-__builtin_popcount(m));
            fixed.pop_back();
            for (Mask a=m;a;a&=a-1) ++need[__builtin_ctz(a)];
        }
    };
    walk(walk,0,7,std::accumulate(need.begin(),need.end(),0));
    return some;
}

int main(int argc,char** argv) {
    if (argc!=5) return 2;
    std::ifstream data(argv[1]),coords(argv[2]),choices(argv[3]); std::ofstream out(argv[4]);
    if (!data || !coords || !choices || !out) return 2;
    System sys(data,coords);
    Totals stats;
    Four dead;
    while (choices>>dead[0]) {
        choices>>dead[1]>>dead[2]>>dead[3];
        int p,r,s;choices>>p>>r>>s;
        std::vector<int> lines(p+r+s);read(choices,lines);
        if (!choices) throw std::runtime_error("truncated support list");
        ++stats.supports;
        if (test(sys,sys.deletions.at(dead),lines,p,stats)) {
            for (int v:dead) out<<v<<" ";
            out<<p<<" "<<r<<" "<<s;
            for (int i:lines) out<<" "<<i;
            out<<"\n";
        }
    }
    std::cout<<"support choices "<<stats.supports<<"; placements "<<stats.placements
             <<"; surviving pivot templates "<<stats.pass<<"\n";
}
