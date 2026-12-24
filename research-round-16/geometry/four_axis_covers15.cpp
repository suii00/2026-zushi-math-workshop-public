// Check useful incidences on a four-new line and on two or three sides
// of the outside triangle.  The intersections of all these high lines are new.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
int count(Mask v) { return __builtin_popcount(v); }
struct Pattern { int axis_rich, triples, rich, pairs; };
struct Totals { uint64_t covers=0, feasible=0; };
struct Geometry {
    int n, vertices;
    std::vector<int> rich;
    std::vector<std::vector<int>> cross;
    std::vector<std::vector<int8_t>> sign;
    explicit Geometry(int n,int vertices,std::istream& in):n(n),vertices(vertices),rich(n),
            cross(n,std::vector<int>(n)),sign(vertices,std::vector<int8_t>(n)) {
        for (int& r:rich) in>>r;
        for (auto& row:cross) for (int& x:row) in>>x;
        for (auto& row:sign) for (int8_t& x:row) {int v;in>>v;x=v;}
    }
    bool placement(const std::vector<int>& lines,std::vector<int> need,const std::vector<int>& required) const {
        int free=7-int(required.size());
        for (int v:required)
            for (int i=0;i<int(lines.size());++i)
                if (!sign[v][lines[i]] && --need[i]<0) return false;
        int deficit=std::accumulate(need.begin(),need.end(),0);
        if (deficit<=free) return true;
        if (!free) return false;
        std::vector<int> points;
        std::vector<Mask> hits;
        Mask full=0;
        for (int i=0;i<int(lines.size());++i) if (need[i]) full|=1u<<i;
        for (int i=0;i<int(lines.size());++i) for (int j=0;j<i;++j) {
            if (!need[i] || !need[j]) continue;
            int v=cross[lines[i]][lines[j]];
            if (v<0 || std::find(required.begin(),required.end(),v)!=required.end()
                    || std::find(points.begin(),points.end(),v)!=points.end()) continue;
            Mask m=0;
            for (int k=0;k<int(lines.size());++k) if (!sign[v][lines[k]]) m|=1u<<k;
            if (m&~full) continue;
            points.push_back(v);hits.push_back(m);
        }
        std::sort(hits.begin(),hits.end(),[](Mask a,Mask b){return count(a)>count(b);});
        auto walk=[&](auto&& self,int start,int slots,int missing)->bool {
            if (missing<=slots) return true;
            int upper=slots;
            for (int i=start;i<int(hits.size()) && i<start+slots;++i) upper+=count(hits[i])-1;
            if (missing>upper) return false;
            for (int i=start;i<int(hits.size());++i) {
                Mask m=hits[i];bool ok=true;
                for (Mask v=m;v;v&=v-1) if (!need[__builtin_ctz(v)]) ok=false;
                if (!ok) continue;
                for (Mask v=m;v;v&=v-1) --need[__builtin_ctz(v)];
                if (self(self,i+1,slots-1,missing-count(m))) return true;
                for (Mask v=m;v;v&=v-1) ++need[__builtin_ctz(v)];
            }
            return false;
        };
        return walk(walk,0,free,deficit);
    }
};
struct Case {
    const Geometry& g;
    std::array<int,4> dead{};
    Mask hard;
    std::vector<std::array<Mask,3>> role;
    std::vector<int> pairs,axes[2],triples;
    std::array<std::vector<int>,21> ending;
    Case(const Geometry& g,std::istream& in):g(g),role(g.n) {
        for (int& v:dead) in>>v;
        in>>hard;
        for (int i=0;i<g.n;++i) {
            auto& m=role[i];in>>m[0]>>m[1]>>m[2];
            if (m[0]) pairs.push_back(i);
            if (m[2]) axes[g.rich[i]].push_back(i);
            if (m[1]) {
                triples.push_back(i);
                for (Mask v=m[1];v;v&=v-1) ending[__builtin_ctz(v)].push_back(i);
            }
        }
    }
    void enumerate(Pattern pat,Totals& total,std::ostream& out) const {
        std::vector<int> chosen,high,required;
        std::vector<bool> used(g.n);
        std::set<std::vector<int>> visited;
        auto complete=[&](auto&& self,Mask left,int remaining,int rich,int pad)->void {
            if (count(left)>2*remaining || rich<0 || rich>remaining) return;
            if (!remaining) {
                auto ordered=std::vector<int>(high.begin()+1,high.end());
                std::sort(ordered.begin(),ordered.end());
                if (!visited.insert(ordered).second) return;
                ++total.covers;
                auto all=chosen;
                all.insert(all.end(),high.begin(),high.end());
                std::vector<int> need(chosen.size(),2);
                need.push_back(4);need.insert(need.end(),high.size()-1,3);
                if (!g.placement(all,need,required)) return;
                ++total.feasible;
                for (int v:dead) out<<v<<" ";
                out<<chosen.size()<<" "<<high.front();
                for (int v:chosen) out<<" "<<v;
                for (int v:ordered) out<<" "<<v;
                out<<"\n";
                return;
            }
            const auto& domain=left?ending[__builtin_ctz(left)]:triples;
            for (int t:domain) {
                if (t<=pad || used[t] || (g.rich[t] && !rich) || (!g.rich[t] && rich==remaining)) continue;
                int size=required.size();
                bool good=true;
                for (int h:high) {
                    int v=g.cross[t][h];
                    if (v<0 || std::find(required.begin(),required.end(),v)!=required.end()) {good=false;break;}
                    required.push_back(v);
                }
                if (good) {
                    high.push_back(t);used[t]=true;
                    self(self,left&~role[t][1],remaining-1,rich-g.rich[t],left?-1:t);
                    used[t]=false;high.pop_back();
                }
                required.resize(size);
            }
        };
        auto select=[&](auto&& self,int start,int slots,Mask left)->void {
            if (count(left)>2*slots+2*pat.triples+2+pat.axis_rich) return;
            if (!slots) {
                for (int a:axes[pat.axis_rich]) {
                    Mask missing=left&~role[a][2];
                    if (used[a] || count(missing)>2*pat.triples) continue;
                    // Each ordinary line except possibly the third outside side joins
                    // an outsider to a finite, nonpublished point on the four-new axis.
                    int dead_cross=0;
                    for (int e:chosen) dead_cross+=g.cross[a][e]<0;
                    if (dead_cross>3-pat.triples) continue;
                    visited.clear();high.push_back(a);used[a]=true;
                    complete(complete,missing,pat.triples,pat.rich,-1);
                    used[a]=false;high.pop_back();
                }
                return;
            }
            for (int j=start;j+slots<=int(pairs.size());++j) {
                int e=pairs[j];used[e]=true;chosen.push_back(e);
                self(self,j+1,slots-1,left&~role[e][0]);
                used[e]=false;chosen.pop_back();
            }
        };
        select(select,0,pat.pairs,hard);
    }
};
int main(int argc,char** argv) {
    if (argc!=3 && argc!=5) return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[2]);
    int n,vertices,np,nd;
    if (!(in>>n>>vertices>>np>>nd) || !out) return 2;
    Geometry g(n,vertices,in);
    std::vector<Pattern> patterns(np);
    for (auto& p:patterns) in>>p.axis_rich>>p.triples>>p.rich>>p.pairs;
    std::vector<Totals> totals(np);
    int begin=argc==5?std::stoi(argv[3]):0,end=argc==5?std::stoi(argv[4]):nd;
    for (int i=0;i<nd;++i) {
        Case d(g,in);
        if (i<begin || i>=end) continue;
        for (int k=0;k<np;++k) d.enumerate(patterns[k],totals[k],out);
    }
    if (!in) throw std::runtime_error("truncated input");
    std::cout<<"deletion interval ["<<begin<<","<<std::min(end,nd)<<")\naxis-rich triples rich-triples pairs covers feasible\n";
    for (int i=0;i<np;++i) {
        auto p=patterns[i];auto t=totals[i];
        std::cout<<p.axis_rich<<" "<<p.triples<<" "<<p.rich<<" "<<p.pairs<<" "<<t.covers<<" "<<t.feasible<<"\n";
    }
}
