// Check a FIFO invariant stored only at the branching context vertices.
// The remaining digraph must be acyclic. All initial and outgoing edges
// are processed, even when the source or target belongs to the cut.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
struct Edge { int target, letter, offset; };
using Graph = std::vector<std::vector<Edge>>;

// Queue head occupies the low two bits. The unique top sentinel is 4^n.
static int length(Word q) { return (63 - __builtin_clzll(q))/2; }
static Word marker(int n) { return Word(1) << (2*n); }

static Word reverse_code(Word encoded, int width) {
    if (!encoded) throw std::runtime_error("zero word code");
    int n = length(encoded);
    if (n < 1 || n > width || (encoded >> (2*n)) != 1)
        throw std::runtime_error("invalid word length or sentinel");
    Word output = marker(n);
    for (int j=0; j<n; ++j)
        output |= ((encoded >> (2*(n-1-j))) & 3) << (2*j);
    return output;
}

using Rotations = std::array<std::array<Word,256>,4>;
static Rotations byte_table() {
    Rotations table{};
    for (int shift=0; shift<4; ++shift)
        for (int byte=0; byte<256; ++byte)
            for (int j=0; j<4; ++j) {
                int letter = (byte >> (2*j)) & 3;
                table[shift][byte] |= Word((letter+4-shift)%4) << (2*j);
            }
    return table;
}

static Word translate(Word q, int size, int offset, const Rotations& table) {
    if (offset == 0) return q;
    Word translated = 0;
    for (int j=0; j<(size+3)/4; ++j)
        translated |= table[offset][(q >> (8*j)) & 255] << (8*j);
    return marker(size) | (translated & (marker(size)-1));
}

// Each path retains its concrete letters, globally shifted into its starting
// frame. next[p][c] is the first index of c at or after p, or horizon.
using Next = std::array<std::array<std::uint8_t,4>,64>;
static void collect_paths(const Graph& g, int v, int frame, int horizon,
                          std::vector<int>& path, std::vector<Next>& out) {
    if (int(path.size()) == horizon) {
        Next next{};
        next[horizon].fill(horizon);
        for (int p=horizon-1; p>=0; --p) {
            next[p] = next[p+1];
            next[p][path[p]] = p;
        }
        out.push_back(next);
        return;
    }
    for (Edge e : g[v]) {
        path.push_back((frame+e.letter)%4);
        collect_paths(g,e.target,(frame+e.offset)%4,horizon,path,out);
        path.pop_back();
    }
}

static bool potentially_completable(Word q, int n, int width,
                                    const std::vector<Next>& paths) {
    for (const Next& next : paths) {
        Word letters=q;
        int at=0;
        int j=0;
        for (; j<n; ++j, letters >>= 2) {
            int found = next[at][letters&3];
            if (found > width-n+2*j) break;
            at=found+1;
        }
        if (j==n) return true;
    }
    return false;
}

static Graph read_graph(const char* filename) {
    std::ifstream in(filename);
    int n,m;
    if (!(in>>n>>m) || n<1 || n>65535 || m<1)
        throw std::runtime_error("bad graph header");
    Graph g(n);
    for (int i=0; i<m; ++i) {
        int u; Edge e;
        if (!(in>>u>>e.target>>e.letter>>e.offset) || u<0 || u>=n
            || e.target<0 || e.target>=n || e.letter<0 || e.letter>3
            || e.offset<0 || e.offset>3) throw std::runtime_error("bad edge");
        g[u].push_back(e);
    }
    std::string extra;
    if (in>>extra) throw std::runtime_error("extra graph data");
    for (const auto& adj : g)
        if (adj.empty()) throw std::runtime_error("nonextendable context");
    return g;
}

int main(int argc, char** argv) {
    try {
        if (argc!=4 && argc!=6)
            throw std::runtime_error("check_cuts graph width certificate.txt [short_depth short_rows]");
        Graph g=read_graph(argv[1]);
        int width=std::stoi(argv[2]), n=g.size(), horizon=2*width-1;
        if (width<1 || width>31) throw std::runtime_error("unsupported width");
        std::ifstream cert(argv[3]);
        std::string header,extra;
        int file_width,vertices;
        if (!(cert>>header>>file_width>>vertices) || header!="fifo-cuts-v1" ||
            file_width!=width || vertices!=n) throw std::runtime_error("bad certificate header");

        std::vector<int> cuts,order,indegree(n);
        std::vector<std::vector<Word>> boundary(n),arrivals(n);
        for (int u=0; u<n; ++u) {
            if (g[u].size()==1) {
                int v=g[u].front().target;
                if (g[v].size()==1) ++indegree[v];
                continue;
            }
            cuts.push_back(u);
            int vertex; std::uint64_t count;
            if (!(cert>>std::dec>>vertex>>count) || vertex!=u || count>std::numeric_limits<int>::max())
                throw std::runtime_error("bad cut header");
            Word previous=0;
            for (std::uint64_t j=0; j<count; ++j) {
                Word encoded;
                if (!(cert>>std::hex>>encoded) || encoded<=previous)
                    throw std::runtime_error("duplicate, unsorted or missing cut word");
                boundary[u].push_back(reverse_code(encoded,width));
                previous=encoded;
            }
            std::sort(boundary[u].begin(),boundary[u].end());
        }
        if (cert>>extra) throw std::runtime_error("extra certificate data");
        std::deque<int> todo;
        for (int v=0; v<n; ++v)
            if (g[v].size()==1 && !indegree[v]) todo.push_back(v);
        while (!todo.empty()) {
            int u=todo.front(); todo.pop_front(); order.push_back(u);
            int v=g[u].front().target;
            if (g[v].size()==1 && --indegree[v]==0) todo.push_back(v);
        }
        if (order.size()+cuts.size()!=g.size()) throw std::runtime_error("uncovered directed cycle");
        std::vector<std::vector<Next>> paths(n);
        for (int v=0; v<n; ++v) {
            std::vector<int> path;
            collect_paths(g,v,0,horizon,path,paths[v]);
        }
        Rotations rotations=byte_table();
        std::uint64_t cut_words=0,states=0,moves=0,initial=0,pruned_cut=0;
        int short_depth=argc==6?std::stoi(argv[4]):0;
        if (short_depth<0 || short_depth>width) throw std::runtime_error("invalid short depth");
        std::vector<std::vector<Word>> short_rows(n);
        auto arrive=[&](int v, Word q) {
            if (g[v].size()==1) {
                arrivals[v].push_back(q);
            } else if (!std::binary_search(boundary[v].begin(),boundary[v].end(),q)) {
                if (potentially_completable(q,length(q),width,paths[v]))
                    throw std::runtime_error("missing feasible word at cut "+std::to_string(v));
                ++pruned_cut;
            }
        };
        for (const auto& adj : g) for (Edge e : adj) {
            arrive(e.target, Word(4+(e.letter+4-e.offset)%4));
            ++initial;
        }
        auto step=[&](int u,Word q) {
            int k=length(q);
            ++states;
            if (k<=short_depth) short_rows[u].push_back(q);
            for (Edge e : g[u]) {
                if ((q&3)==Word(e.letter)) {
                    if (k==1) throw std::runtime_error("reachable pop to empty");
                    arrive(e.target,translate(q>>2,k-1,e.offset,rotations));
                    ++moves;
                }
                if (k<width) {
                    Word push=marker(k+1) | (q&(marker(k)-1)) | (Word(e.letter)<<(2*k));
                    arrive(e.target,translate(push,k+1,e.offset,rotations));
                    ++moves;
                }
            }
        };
        for (int v : cuts) {
            cut_words+=boundary[v].size();
            for (Word q : boundary[v]) step(v,q);
        }
        for (int v : order) {
            std::vector<Word> batch;
            batch.swap(arrivals[v]);
            std::sort(batch.begin(),batch.end());
            batch.erase(std::unique(batch.begin(),batch.end()),batch.end());
            for (Word q : batch)
                if (potentially_completable(q,length(q),width,paths[v])) step(v,q);
        }
        if (argc==6) {
            std::ofstream file(argv[5]);
            file<<"fifo-short-v1 "<<width<<' '<<short_depth<<' '<<n<<'\n';
            for (auto& row : short_rows) {
                std::sort(row.begin(),row.end());
                file<<row.size();
                for (Word q : row) file<<' '<<q;
                file<<'\n';
            }
            file.close();
            if (!file) throw std::runtime_error("short rows write failed");
        }
        std::cout<<"width="<<width<<" vertices="<<n<<" cuts="<<cuts.size()
                 <<" acyclic_vertices="<<order.size()<<" cut_words="<<cut_words
                 <<" initial_edges="<<initial<<" invariant_states="<<states
                 <<" checked_moves="<<moves<<" missing_cut_infeasible="<<pruned_cut
                 <<" completion=false\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<"rejected: "<<e.what()<<'\n';
        return 1;
    }
}
