// Two-colour transfer proof for bipartite graphs with a perfect matching.
// See Paired.md for the original run and FixedPair.md for --fixed.
// c++ -O3 -std=c++20 -Wall -Wextra -pedantic check_paired.cpp -o check_paired
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

bool fixed_hole=false;
constexpr int W=14, D=2*W, N=D*D, none=-100;
const array<string,W> words={"","S","U","SR","UR","SD","UD","URU","SS","URUR","SRU","SU","US","SUR"};

void check(bool b){
    if(!b)throw runtime_error("failed finite check");
}

int code(const string& s){
    auto i=find(words.begin(),words.end(),s);
    if(i==words.end() || (!fixed_hole && i>=words.begin()+11))return -1;
    return int(i-words.begin());
}

enum Mode { Branch, Loop, Root };
struct State {
    bool hole;
    string top;
    array<string,4> child{};
    auto operator<=>(const State&) const = default;
};
struct Record {
    int top, value;
    array<int,4> child{};
    auto operator<=>(const Record&) const = default;
};

// Project the moves containing x onto all incident edges. The root has
// no upper edge. Flags are added only after all incident moves are over.
struct Generator {
    int k;
    Mode mode;
    set<State> seen;
    array<set<Record>,2> out;

    void stop(const State& s){
        // Only an actual leaf may use the empty word at the upper edge.
        if(mode==Branch && k!=0 && s.top.empty())return;
        // A leaf child can only be the unique odd subtree. Put that first.
        for(int i=1;i<k;i++)if(s.child[i].empty())return;
        if(mode==Loop && !s.hole)return;
        for(int side:{0,1}){
            // Side 0 favours vertices of x's colour. Side 1 favours the others.
            Record r{code(s.top),s.hole?0:(side?-1:1)};
            for(int i=0;i<k;i++)r.child[i]=code(s.child[i]);
            out[side].insert(r);
            if(mode==Loop || side==int(s.hole))continue;
            if(mode==Branch){
                Record a=r;a.top+=W;out[side].insert(a);
            }
            for(int i=0;i<k;i++){
                Record b=r;b.child[i]+=W;++b.value;out[side].insert(b);
            }
        }
    }
    void visit(const State& s){
        if(code(s.top)<0)return;
        for(int i=0;i<k;i++)if(code(s.child[i])<0)return;
        if(!seen.insert(s).second)return;
        stop(s);
        auto next=[&](int i,char u,int j=-2,char v=' '){
            State t=s;t.hole=!t.hole;
            (i<0?t.top:t.child[i])+=u;
            if(j!=-2)(j<0?t.top:t.child[j])+=v;
            visit(t);
        };
        if(s.hole){
            if(mode==Branch)next(-1,'R');      // land at x over parent
            for(int i=0;i<k;i++)next(i,'U');   // land at x over child i
        }else{
            if(mode==Branch)next(-1,'S');      // leave x over parent
            for(int i=0;i<k;i++){
                next(i,'D');                   // leave x over child i
                if(mode==Branch){
                    next(i,'S',-1,'U');        // child i over x to parent
                    next(i,'R',-1,'D');        // parent over x to child i
                }
                for(int j=0;j<k;j++)if(i!=j)next(i,'S',j,'R');
            }
        }
    }
};

using Scripts=array<vector<Record>,2>;
const Scripts& scripts(int k,Mode mode){
    static map<pair<int,Mode>,Scripts> cache;
    check(0<=k && k<=4);
    auto key=make_pair(k,mode);
    if(!cache.count(key)){
        Generator g{k,mode,{},{}};
        g.visit(State{mode!=Branch,""});
        for(int i:{0,1})cache[key][i].assign(g.out[i].begin(),g.out[i].end());
    }
    return cache.at(key);
}

struct Table {
    int odd;
    string shape; // preorder parentheses for optional independent replay
    array<int,N> cells;
    explicit Table(int parity):odd(parity){cells.fill(none);}
    int get(int i,int j)const{return cells[i*D+j];}
    void update(int pos,int value){
        if(value>=(fixed_hole?-6:-4))cells[pos]=max(cells[pos],min(value,4+odd));
    }
    bool above(const Table& b)const{
        for(int i=0;i<N;i++)if(cells[i]<b.cells[i])return false;
        return true;
    }
};
vector<Table> tables;
int save(const Table& t){
    tables.push_back(t);
    return int(tables.size())-1;
}

// In a branch with three children only child 0 varies across the inner
// loop. Cache the best contributions of x and the last two children.
struct Term {int pos,argument,gain;};
const vector<Term>& last_two(int y,int z){
    static map<pair<int,int>,vector<Term>> cache;
    auto key=make_pair(y,z);
    if(!cache.count(key)){
        vector<int> best(N*N,none);
        const auto& local=scripts(3,Branch);
        for(const auto& a:local[0])for(const auto& b:local[1]){
            int u=tables[y].get(b.child[1],a.child[1]);
            int v=tables[z].get(b.child[2],a.child[2]);
            if(u==none || v==none)continue;
            int pos=a.top*D+b.top,argument=b.child[0]*D+a.child[0];
            int& slot=best[pos*N+argument];
            slot=max(slot,2*(a.value+b.value)-1+u+v);
        }
        auto& terms=cache[key];
        for(int i=0;i<N*N;i++)if(best[i]!=none)
            terms.push_back({i/N,i%N,best[i]});
    }
    return cache.at(key);
}

Table combine(const vector<int>& children,Mode mode=Branch){
    int k=int(children.size());
    int parity=(mode==Loop?0:1);
    for(int i:children)parity^=tables[i].odd;
    Table t(parity);
    t.shape="(";
    for(int i:children)t.shape+=tables[i].shape;
    t.shape+=')';
    if(mode==Branch && k==3){
        for(auto p:last_two(children[1],children[2])){
            int u=tables[children[0]].cells[p.argument];
            if(u!=none)t.update(p.pos,u+p.gain);
        }
        return t;
    }
    const auto& local=scripts(k,mode);
    for(const auto& a:local[0])for(const auto& b:local[1]){
        int value=mode==Loop?0:2*(a.value+b.value)-1;
        for(int i=0;i<k;i++){
            // Each child has the opposite colour, so reverse the indices.
            int u=tables[children[i]].get(b.child[i],a.child[i]);
            if(u==none){value=none;break;}
            value+=u;
        }
        t.update(a.top*D+b.top,value);
        if(mode!=Branch && value>=0)return t;
    }
    return t;
}

bool closed(vector<int> kids){
    static map<vector<int>,bool> cache;
    sort(kids.begin(),kids.end());
    if(!cache.count(kids))cache[kids]=combine(kids,Loop).cells[0]>=0;
    return cache.at(kids);
}

array<vector<int>,2> family;
void keep(const Table& t){
    auto& list=family[t.odd];
    for(int i:list)if(t.above(tables[i]))return;
    erase_if(list,[&](int i){return tables[i].above(t);});
    list.push_back(save(t));
}

// Every discarded table stays above a retained table even if its
// representative is later replaced by a weaker one.
void close_families(){
    set<vector<int>> done;
    auto include=[&](vector<int> kids){
        if(done.insert(kids).second)keep(combine(kids));
    };
    keep(combine({}));
    for(int round=1;;round++){
        auto odd=family[1],even=family[0];
        size_t before=tables.size();
        int singles=0,pairs=0,triples=0;
        for(int u:odd)include({u});
        for(int x:even){
            include({x});
            if(closed({x}))continue;
            ++singles;
            for(int u:odd)include({u,x});
            for(int y:even)if(y>=x && !closed({y})){
                include({x,y});
                if(closed({x,y}))continue;
                ++pairs;
                for(int u:odd)include({u,x,y});
                for(int z:even)if(z>=y && !closed({z}) &&
                        !closed({x,z}) && !closed({y,z})){
                    check(closed({x,y,z}));
                    include({z,x,y});
                    ++triples;
                }
            }
        }
        cout<<"round "<<round<<" even "<<family[0].size()<<" odd "<<family[1].size()
            <<" new "<<tables.size()-before<<endl;
        if(tables.size()==before){
            cout<<"residual singles "<<singles<<" pairs "<<pairs
                <<" triples "<<triples<<endl;
            break;
        }
    }
}

void dump(){
    auto label=[](int w){
        string v=w%W==0?"-":words[w%W];
        return w<W?v:v+"!";
    };
    for(const auto& group:family)for(int pos:group){
        const auto& t=tables[pos];
        cout<<"tree "<<t.shape<<"\n";
        for(int i=0;i<D;i++)for(int j=0;j<D;j++)if(t.get(i,j)!=none)
            cout<<label(i)<<"|"<<label(j)<<":"<<t.get(i,j)<<" ";
        cout<<"\n";
    }
}

// A hole outside the matching gives the root one even child.
// Otherwise keep its odd child, plus at most two even children.
void fixed_roots(){
    array<int,4> cases{},low{};
    auto test=[&](vector<int> kids,int row){
        int score=combine(kids,Root).cells[0];
        int bound=row==0?-1:-2;
        check(score>=bound);
        ++cases[row];
        low[row]+=score==bound;
    };
    for(int x:family[0])test({x},0);
    for(int u:family[1]){
        test({u},1);
        for(int x:family[0])if(!closed({x})){
            test({u,x},2);
            for(int y:family[0])if(y>=x && !closed({y}) && !closed({x,y}))
                test({u,x,y},3);
        }
    }
    for(int i=0;i<4;++i)
        cout<<"row "<<i<<" cases "<<cases[i]<<" at bound "<<low[i]<<endl;
}

int main(int argc,char** argv){
    int next=1;
    if(next<argc && string(argv[next])=="--fixed"){
        fixed_hole=true;
        ++next;
    }
    bool show=next<argc && string(argv[next])=="--tables";
    check(argc==next+int(show));
    close_families();
    if(fixed_hole){
        fixed_roots();
        if(show)dump();
        return 0;
    }
    // The root is an endpoint of a penultimate matching pair. There
    // are one or two actual arms at it and one arbitrary continuation.
    int leaf=save(combine({}));
    int arm=save(combine({leaf}));
    int one=save(combine({arm})),two=save(combine({arm,arm}));
    int tests=0,extra=0;
    for(int t:family[0]){
        auto test=[&](vector<int> v){
            for(int i=1;i<=2;i++){
                v.push_back(arm);
                if(combine(v,Root).cells[0]<0){
                    // Direct four-move and two-move scripts in the proof.
                    check(v==vector<int>({leaf,t,arm,arm}));
                    check(tables[t].get(code("S"),code("U"))>=-2);
                    ++extra;
                }
                ++tests;
            }
        };
        for(int y:{leaf,one,two})test({y,t});
        test({save(combine({t}))});
        test({save(combine({t,arm}))});
    }
    cout<<"root cases "<<tests<<" direct scripts "<<extra<<endl;
    if(show)dump();
}
