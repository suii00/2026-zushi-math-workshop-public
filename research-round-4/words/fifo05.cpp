// Sound overapproximation: record the queue's length and K oldest symbols.
// When a pop reveals a forgotten symbol, try all four possible values.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

struct Edge { int target, label, shift; };
struct State { int vertex, length, prefix, parent; Edge edge; bool push; };
int main(int argc, char** argv) {
    if (argc != 4) throw std::runtime_error("fifo05 GRAPH WIDTH PREFIX");
    int width = std::stoi(argv[2]), kept = std::stoi(argv[3]);
    if (width<1 || width>31 || kept<1 || kept>8) throw std::runtime_error("bad bound");
    std::ifstream in(argv[1]);
    int nv, ne;
    if (!(in>>nv>>ne) || nv>65535 || nv<1) throw std::runtime_error("bad graph");
    std::vector<std::vector<Edge>> graph(nv);
    for (int i=0; i<ne; ++i) {
        int v; Edge e;
        if (!(in>>v>>e.target>>e.label>>e.shift)) throw std::runtime_error("truncated graph");
        graph.at(v).push_back(e);
    }
    std::unordered_set<uint64_t> seen;
    std::vector<State> states;
    auto add = [&](Edge e, int len, int q, int prev, bool push) {
        int translated=0;
        for (int i=0; i<std::min(len,kept); ++i)
            translated |= ((((q>>(2*i))&3) - e.shift + 4)%4)<<(2*i);
        uint64_t key = ((uint64_t(translated)*32+len)<<16) + e.target;
        if (seen.insert(key).second)
            states.push_back({e.target,len,translated,prev,e,push});
    };
    for (const auto& edges:graph) for (Edge e:edges) add(e,1,e.label,-1,true);
    for (int i=0; i<int(states.size()); ++i) {
        State s=states[i];
        for (Edge e:graph[s.vertex]) {
            if ((s.prefix&3)==e.label) {
                if (s.length==1) {
                    std::vector<State> path;
                    path.push_back({e.target,0,0,i,e,false});
                    for (int j=i; j>=0; j=states[j].parent) path.push_back(states[j]);
                    std::reverse(path.begin(),path.end());
                    std::deque<int> exact;
                    int bad=0, peak=0;
                    for (size_t j=0;j<path.size();++j) {
                        auto step=path[j];
                        peak=std::max(peak,step.length);
                        if (step.push) exact.push_back(step.edge.label);
                        else {
                            if (!bad && exact.front()!=step.edge.label) bad=int(j)+1;
                            exact.pop_front();
                        }
                        for(int& x:exact) x=(x-step.edge.shift+4)%4;
                    }
                    std::cout<<"width="<<width<<" prefix="<<kept<<" shortest="<<path.size()
                             <<" peak="<<peak<<" first_wrong_concrete_pop="<<bad
                             <<" reached="<<states.size()<<'\n';
                    return 0;
                }
                if (s.length<=kept) add(e,s.length-1,s.prefix>>2,i,false);
                else for (int c=0;c<4;++c)
                    add(e,s.length-1,(s.prefix>>2)|(c<<(2*(kept-1))),i,false);
            }
            if (s.length<width) {
                int q = s.prefix;
                if (s.length<kept) q |= e.label<<(2*s.length);
                add(e,s.length+1,q,i,true);
            }
        }
    }
    std::cout<<"width="<<width<<" prefix="<<kept<<" reached="<<states.size()<<" closed_no_completion\n";
}
