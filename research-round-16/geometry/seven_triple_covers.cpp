// Exhaust useful old supports, then count how many incidences seven fresh points can supply.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Mask = unsigned;
unsigned pop(Mask x) { return __builtin_popcount(x); }
struct Support { int id; Mask cover; };
struct Pattern { int pairs, shorts, rich; };
struct Count { uint64_t covers=0, incidence=0, placements=0; };
struct Cell { int point; Mask lines; };

struct Geometry {
    std::vector<std::vector<int>> crossing;
    std::vector<std::array<uint64_t,2>> special;
    std::vector<int> index;

    Geometry(std::istream& in,int lines,int points):
        crossing(lines,std::vector<int>(lines)),special(lines),index(points,-1) {
        std::vector<std::set<int>> through(points);
        for (int i=0; i<lines; ++i) for (int j=0; j<lines; ++j) {
            in>>crossing[i][j];
            if (crossing[i][j]>=0) through.at(crossing[i][j]).insert(i);
        }
        int n=0;
        for (const auto& row:through) if (row.size()>=3) {
            if (n>=128 || row.size()>4) throw std::runtime_error("unexpected intersection");
            for (int i:row) special[i][n/64]|=uint64_t(1)<<(n%64);
            ++n;
        }
    }

    bool capacity(const std::vector<int>& lines,int need) const {
        int upper=14;  // Two incidences per fresh point, plus any above degree two.
        for (unsigned half=0; half<2; ++half) {
            uint64_t one=0,two=0,three=0,four=0;
            for (int i:lines) {
                const uint64_t hit=special[i][half];
                four|=three&hit; three|=two&hit; two|=one&hit; one|=hit;
            }
            upper+=__builtin_popcountll(three)+__builtin_popcountll(four);
        }
        return upper>=need;
    }

    bool placement(const std::vector<int>& lines,Pattern p) {
        std::vector<Cell> cells;
        for (int i=0; i<int(lines.size()); ++i) for (int j=0; j<i; ++j) {
            int point=crossing[lines[i]][lines[j]];
            if (point<0) continue;
            if (index[point]<0) {
                index[point]=cells.size();
                cells.push_back({point,0});
            }
            cells[index[point]].lines|=(1u<<i)|(1u<<j);
        }
        for (const auto& c:cells) index[c.point]=-1;
        std::sort(cells.begin(),cells.end(),[](Cell a,Cell b){return pop(a.lines)>pop(b.lines);});
        std::vector<int> need(lines.size(),3);
        std::fill(need.begin(),need.begin()+p.pairs,2);
        auto visit=[&](auto&& self,int from,int free,int demand)->bool {
            if (demand<=free) return true;
            int gain=free;
            for (int i=from; i<int(cells.size()) && i<from+free; ++i) gain+=pop(cells[i].lines)-1;
            if (gain<demand) return false;
            for (int i=from; i<int(cells.size()); ++i) {
                Mask mask=cells[i].lines;
                bool allowed=true;
                for (Mask v=mask; v; v&=v-1) if (!need[__builtin_ctz(v)]) allowed=false;
                if (!allowed) continue;
                for (Mask v=mask; v; v&=v-1) --need[__builtin_ctz(v)];
                if (self(self,i+1,free-1,demand-pop(mask))) return true;
                for (Mask v=mask; v; v&=v-1) ++need[__builtin_ctz(v)];
            }
            return false;
        };
        return visit(visit,0,7,2*p.pairs+3*(p.rich+p.shorts));
    }
};

struct Deletion {
    std::array<int,4> dead;
    Mask hard;
    std::vector<Support> pairs, rich, shorts;
    std::array<std::vector<Support>,21> at;

    explicit Deletion(std::istream& in) {
        for (int& x:dead) in>>x;
        int lines; in>>hard>>lines;
        for (int j=0; j<lines; ++j) {
            int i,r;Mask pair,triple;in>>i>>pair>>triple>>r;
            if (pair) pairs.push_back({i,pair});
            if (r && triple) rich.push_back({i,triple});
            if (!r && triple) {
                shorts.push_back({i,triple});
                for (Mask m=triple; m; m&=m-1) at[__builtin_ctz(m)].push_back({i,triple});
            }
        }
    }

    void run(Geometry& geo,Pattern p,Count& count,std::ostream& out) const {
        std::vector<int> lines;
        std::unordered_set<uint64_t> seen;
        auto extend_short=[&](auto&& self,Mask left,int slots,int padding_after)->void {
            if (pop(left)>unsigned(2*slots)) return;
            if (!slots) {
                if (left) return;
                auto short_lines=std::vector<int>(lines.end()-p.shorts,lines.end());
                std::sort(short_lines.begin(),short_lines.end());
                uint64_t key=1;
                for (int i:short_lines) key=(key<<8)|i;
                if (!seen.insert(key).second) return;
                ++count.covers;
                if (!geo.capacity(lines,2*p.pairs+3*(p.rich+p.shorts))) return;
                ++count.incidence;
                if (!geo.placement(lines,p)) return;
                ++count.placements;
                for (int i:dead) out<<i<<" ";
                out<<p.pairs<<" "<<p.rich<<" "<<p.shorts;
                for (int i:lines) out<<" "<<i;
                out<<"\n";
                return;
            }
            if (!left) {
                // A potential pivot mask may cover more points than the actual
                // placement serves. Include further useful supports even when all
                // hard pivots have already been covered by the potential masks.
                Pattern partial{p.pairs,p.shorts-slots,p.rich};
                int demand=2*p.pairs+3*(p.rich+partial.shorts);
                if (!geo.capacity(lines,demand) || !geo.placement(lines,partial)) return;
                for (const auto& s:shorts) {
                    if (s.id<=padding_after || std::find(lines.begin(),lines.end(),s.id)!=lines.end()) continue;
                    lines.push_back(s.id); self(self,0,slots-1,s.id); lines.pop_back();
                }
                return;
            }
            for (const auto& s:at[__builtin_ctz(left)]) {
                lines.push_back(s.id); self(self,left&~s.cover,slots-1,-1); lines.pop_back();
            }
        };
        auto choose_rich=[&](auto&& self,Mask left,int from,int slots,bool triple)->void {
            if (!slots) {
                if (!triple) self(self,left,0,p.rich,true);
                else {seen.clear();extend_short(extend_short,left,p.shorts,-1);}
                return;
            }
            if (pop(left)>unsigned(2*(slots+p.shorts+(triple?0:p.rich)))) return;
            const auto& list=triple?rich:pairs;
            for (int j=from; j+slots<=int(list.size()); ++j) {
                auto s=list[j];
                if (std::find(lines.begin(),lines.end(),s.id)!=lines.end()) continue;
                lines.push_back(s.id); self(self,left&~s.cover,j+1,slots-1,triple); lines.pop_back();
            }
        };
        choose_rich(choose_rich,hard,0,p.pairs,false);
    }
};

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    std::ifstream in(argv[1]); std::ofstream out(argv[2]);
    int n,points,np,nd;
    if (!(in>>n>>points>>np>>nd) || !out) return 2;
    Geometry geo(in,n,points);
    std::vector<Pattern> patterns(np);
    for (auto& p:patterns) in>>p.pairs>>p.shorts>>p.rich;
    std::vector<Count> stats(np);
    for (int j=0; j<nd; ++j) {
        Deletion d(in);
        for (int i=0; i<np; ++i) d.run(geo,patterns[i],stats[i],out);
    }
    std::cout<<"deletions "<<nd<<"\npairs short-triples rich-triples covers incidence feasible\n";
    for (int i=0; i<np; ++i) {
        auto p=patterns[i];auto s=stats[i];
        std::cout<<p.pairs<<" "<<p.shorts<<" "<<p.rich<<" "<<s.covers<<" "<<s.incidence<<" "<<s.placements<<"\n";
    }
}
