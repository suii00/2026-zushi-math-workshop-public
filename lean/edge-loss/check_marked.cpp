// Auxiliary leaves and two simultaneous scores on a perfectly matched tree.
// See Marked.md. Pipe the full --fixed --tables output of check_paired here.
#include <algorithm>
#include <sstream>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <unordered_map>
#include <cstdint>
using namespace std;

constexpr int W=17, D=2*W, N=D*D, none=-100000;
const array<string,W> words={"","S","U","SR","UR","SD","UD","URU","SS","URUR","SRU","SU","US","SUR","URD","URR","URS"};

void check(bool b){
    if(!b)throw runtime_error("failed finite check");
}

int code(const string& s){
    auto i=find(words.begin(),words.end(),s);
    return i==words.end()?-1:int(i-words.begin());
}

enum Mode { Branch, Loop, Root };
struct State {
    bool hole, leaf; // x vacant, auxiliary leaf occupied
    string top;
    array<string,4> child{};
    auto operator<=>(const State&) const = default;
};
struct Record {
    int top,value;
    array<int,4> child{};
    auto operator<=>(const Record&) const = default;
};

// Project the moves containing x onto all incident edges. The root has
// no upper edge. Flags are added only after all incident moves are over.
struct Generator {
    int k,mark;
    Mode mode;
    set<State> seen;
    array<set<Record>,2> out;

    void stop(const State& s){
        // Only a leaf of the matched tree may use the empty word at the upper edge.
        if(mode==Branch && k!=0 && s.top.empty())return;
        // A leaf child can only be the unique odd subtree. Put that first.
        for(int i=1;i<k;i++)if(s.child[i].empty())return;
        if(mode==Loop && !s.hole)return;
        for(int side:{0,1}){
            // Side 0 favours vertices of x's colour. Side 1 favours the others.
            Record r{code(s.top),(s.hole?0:(side?-1:1))+(s.leaf?(side?1:-1):0)};
            for(int i=0;i<k;i++)r.child[i]=code(s.child[i]);
            out[side].insert(r);
            if(mode==Loop || side==int(s.hole))continue;
            if(mark && side==int(!s.leaf)){Record z=r;++z.value;out[side].insert(z);}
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
            if(mode==Branch)next(-1,'S');
            if(mark){
                // Jump from, or to, the auxiliary leaf over x.
                State t=s;t.hole=true;t.leaf=!t.leaf;
                if(mode==Branch){State u=t;u.top+=s.leaf?'U':'D';visit(u);}
                for(int j=0;j<k;j++){State u=t;u.child[j]+=s.leaf?'R':'S';visit(u);}
            }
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
const Scripts& scripts(int k,Mode mode,int mark=0){
    static map<pair<int,Mode>,Scripts> cache;
    check(0<=k && k<=4);
    auto key=make_pair(k+10*mark,mode);
    if(!cache.count(key)){
        Generator g{k,mark,mode,{},{}};
        g.visit(State{mode!=Branch,bool(mark),""});
        for(int i:{0,1})cache[key][i].assign(g.out[i].begin(),g.out[i].end());
    }
    return cache.at(key);
}


// All branch values are 12 * (paired score) - 6 * n - 4 * marks.
// A rank-one array is a sum of a row and a column in the max-plus sense.
constexpr int cutoff=30,cap=90;
struct Rank{
    array<array<int,D>,2>a;
    Rank(){for(auto& x:a)x.fill(none);}
};
vector<Rank> R;
struct Table{
    int odd,tag;
    bool leaf=false;
    array<int,N> cells;
    vector<int> decomp;
    Table(int p,int q):odd(p),tag(q){cells.fill(none);}
    int gain()const{return cells[0];}
    bool above(const Table&t)const{
        for(int i:{1*D+2,2*D+1,2*D+2,1*D+1,3*D+3,4*D+4,4*D+1,4*D+2,2*D+4,1*D+4,5*D+5,6*D+6,7*D+7}) if(cells[i]<t.cells[i])return false;
        for(int i=0;i<N;i++) if(cells[i]<t.cells[i]) return false;
        return true;
    }
    void add(const Rank&t){
        for(int i=0;i<D;i++)if(t.a[0][i]!=none){
            for(int j=0;j<D;j++)if(t.a[1][j]!=none){
                int z=t.a[0][i]+t.a[1][j];
                cells[i*D+j]=max(cells[i*D+j],z>=-cutoff ? min(z,cap) : none);
            }
        }
    }
    // Decompose the entire joint table. Start with its rows up to shifts.
    // Extend each row to a rectangle dominated by the joint table, then
    // keep enough rectangles for their pointwise maximum to recover it.
    void factor(){
        for(int i=0;i<D;i++){
            if(*max_element(cells.begin()+i*D,cells.begin()+(i+1)*D)==none)continue;
            bool found=false;
            for(int t:decomp){
                int d=none;bool ok=true;
                for(int j=0;j<D;j++){
                    int x=cells[i*D+j],y=R[t].a[1][j];
                    if((x==none)!=(y==none)){ok=false;break;}
                    if(x!=none){
                        if(d==none)d=x-y;
                        else if(d!=x-y){ok=false;break;}
                    }
                }
                if(ok){R[t].a[0][i]=d;found=true;break;}
            }
            if(!found){
                decomp.push_back(R.size());
                Rank r;r.a[0][i]=0;
                copy_n(cells.begin()+i*D,D,r.a[1].begin());R.push_back(r);
            }
        }
        vector<pair<int,int>> scores;
        for(int t:decomp){
            auto &r=R[t];int score=0;
            for(int i=0;i<D;i++){
                int c=100000;
                for(int j=0;j<D;j++)if(r.a[1][j]!=none){
                    int z=cells[i*D+j];
                    if(z==none){c=none;break;}
                    c=min(c,z-r.a[1][j]);
                }
                r.a[0][i]=c;
                if(c!=none)for(int j=0;j<D;j++)if(r.a[1][j]!=none&&c+r.a[1][j]==cells[i*D+j])++score;
            }
            scores.push_back({-score,t});
        }
        sort(scores.begin(),scores.end());decomp.clear();
        array<int,N>covered;covered.fill(none);
        for(auto [s,t]:scores){
            auto &r=R[t];bool improves=false;
            for(int i=0;i<D;i++)if(r.a[0][i]!=none)for(int j=0;j<D;j++)if(r.a[1][j]!=none){
                int v=r.a[0][i]+r.a[1][j];
                check(v<=cells[i*D+j]);
                if(v==cells[i*D+j] && covered[i*D+j]==none){improves=true;covered[i*D+j]=v;}
            }
            if(improves)decomp.push_back(t);
        }
        check(covered==cells);
    }
};
vector<Table>T;
int save(Table t){t.factor();T.push_back(t);return T.size()-1;}
// For a nonempty branch input, cache the local maxima for each pair
// (upper word, first child word). The remaining child rectangles are fixed.
struct Term{int top,first,raw;};
const vector<Term>& tail(int q,int s, const vector<int>& u){
    static unordered_map<uint64_t,vector<Term>> cache;
    uint64_t key=2+2*q+s;
    check(!u.empty()&&u.size()<=3);
    for(size_t i=1;i<u.size();i++){
        check(0<=u[i] && u[i]<(1<<22));
        key=(key<<22)+u[i];
    }
    auto [it,fresh]=cache.try_emplace(key);
    if(fresh){
        auto& list=it->second;
        array<int,D*D> best;best.fill(none);
        for(auto &r:scripts(int(u.size()),Branch,q)[s]){
            int v=12*r.value;
            for(size_t i=1;i<u.size();i++){
                int x=R[u[i]].a[1-s][r.child[i]];
                if(x==none){v=none;break;}
                v+=x;
            }
            int &t=best[r.top*D+r.child[0]];t=max(t,v);
        }
        for(int i=0;i<D*D;i++)if(best[i]!=none)list.push_back({i/D,i%D,best[i]});
    }
    return it->second;
}
Rank build(int q,const vector<int>& u,Mode m=Branch){
    int k=int(u.size());
    Rank r;

    for(int s:{0,1}){
        if(m==Branch&&!u.empty()){
            for(auto& w:tail(q,s,u)){
                int d=R[u[0]].a[1-s][w.first];
                if(d!=none)r.a[s][w.top]=max(r.a[s][w.top],w.raw+d);
            }
        }else for(const auto &w:scripts(k,m,q)[s]){
            int z=m==Loop?0:12*w.value;
            for(int i=0;i<k;i++){
                int d=R[u[i]].a[1-s][w.child[i]];
                if(d==none){z=none;break;}
                z+=d;
            }
            r.a[s][w.top]=max(r.a[s][w.top],z);
        }
    }
    if(m!=Loop)for(auto& a:r.a)for(int& y:a)if(y!=none)y-=3;
    if(m!=Loop)for(int&y:r.a[0])if(y!=none)y-=4*q;

    return r;
}

// tag = 2 * flag + [odd branch whose root has an auxiliary leaf].
// Within each tag and parity, retain the minimal joint lower bounds.
vector<int> A[4][2];
Table combine(int q,vector<int> u,Mode m=Branch,int g=0){
    int p=m==Loop?0:1;
    for(int i:u)p^=T[i].odd;
    Table out(p,q);
    out.leaf=m==Branch && u.empty();
    vector<int>x(u.size());
    int calls=0;
    auto &list=A[g][p];
    // The same rectangle for a child is used in both columns. Maximise
    // the columns independently only after that choice. We can stop early
    // as soon as the partial maximum already proves the desired property.
    auto go=[&](auto&&self,int n)->bool{
        if(n<0){
           Rank z=build(q,x,m);out.add(z);
           if(m==Branch && (++calls==1||calls==5||calls==17))
               for(int j:list)if(out.above(T[j]))return true;
           return m==Loop&&out.gain()>=0;
        }
        for(int t:T[u[n]].decomp){
            x[n]=t;
            if(self(self,n-1))return true;
        }
        return false;
    };
    go(go,int(u.size())-1);
    return out;
}
int cacheLoop(vector<int> v){
    static map<vector<int>,int> loop;
    sort(v.begin(),v.end());
    if(!loop.count(v))loop[v]=combine(0,v,Loop).gain();
    return loop.at(v);
}

void put(Table r){

    auto &list=A[r.tag][r.odd];
    if(r.leaf)check(r.cells[0]!=none);
    else check(r.cells[0]==none);
    for(int i:list)if(r.above(T[i]))return;
    erase_if(list,[&](int i){return T[i].above(r);});
    list.push_back(save(r));
}
// Every retained table is checked in every irreducible combination.
// Entries removed by dominance are never reused as a stronger bound.
void close_families(){
    for(int q:{0,1})put(combine(q,{}));
    set<vector<int>> done;
    for(int round=1;;round++){
        auto before=T.size();
        auto even=A[0][0];
        even.insert(even.end(),A[2][0].begin(),A[2][0].end());
        int singles=0,pairs=0,triples=0;
        for(int mark:{0,1}){
            auto odd=A[0][1];
            for(int f=1;f<4;f++)if(!mark||f%2==0)
                odd.insert(odd.end(),A[f][1].begin(),A[f][1].end());
            auto test=[&](const vector<int>& x){
                // An E child is never a leaf. An O leaf, if present, is first.
                bool path=x.size()==1 || (x.size()==2&&T[x[0]].leaf);
                bool previous=T[x.back()].tag>=2;
                if(path&&mark&&previous)return;
                auto key=x;key.push_back(mark);
                if(!done.insert(key).second)return;
                int g=path&&(previous||mark)?2:0;
                int p=1;
                for(int i:x)p^=T[i].odd;
                if(p)g+=mark;
                auto v=combine(mark,x,Branch,g);
                v.tag=g;put(v);
            };
            for(int u:odd)test({u});
            for(int x:even){
                test({x});
                if(cacheLoop({x})>=0)continue;
                if(!mark)++singles;
                for(int u:odd)test({u,x});
                for(int y:even)if(y>=x&&cacheLoop({y})<0){
                    test({x,y});
                    if(cacheLoop({x,y})>=0)continue;
                    if(!mark)++pairs;
                    for(int u:odd)test({u,x,y});
                    for(int z:even)if(z>=y&&cacheLoop({z})<0&&
                            cacheLoop({x,z})<0&&cacheLoop({y,z})<0){
                        check(cacheLoop({x,y,z})>=0);
                        if(!mark)++triples;
                        test({x,y,z});
                    }
                }
            }
        }
        if(T.size()==before){
            cout<<"rounds "<<round<<" branch inputs "<<done.size()+2<<endl;
            cout<<"residual singles "<<singles<<" pairs "<<pairs<<" triples "<<triples<<endl;
            for(int g=0;g<4;g++)
                cout<<"tag "<<g<<" even "<<A[g][0].size()<<" odd "<<A[g][1].size()<<endl;
            return;
        }
    }
}
void check_roots(){
    int minimum=10000,ct=0;
    for(int q=0;q<4;q++)for(int i:A[q][1]){
        for(int mark=0;mark+(q%2)<=1;mark++){
            int g=combine(mark,{i},Root).gain();
            check(g>=-28);++ct;minimum=min(minimum,g);
        }
    }
    cout<<"roots "<<ct<<" minimum "<<minimum<<endl;
}

// Ordinary joint lower bounds from the --fixed run. Here and in the
// branching tests a joint bound means 2*(sum of scores) - vertex count.
namespace ordinary {
struct Table {
    array<int,D*D> cells;
    Table(){cells.fill(none);}
    int get(int i,int j)const{return cells[i*D+j];}
};
vector<Table> tables;
vector<int> even,odd;

int parse(string s){
    bool marked=s.ends_with('!');
    if(marked)s.pop_back();
    int i=code(s=="-"?"":s);
    check(0<=i && i<14);
    return i+(marked?W:0);
}

void read_tables(){
    string s;
    while(getline(cin,s)){
        if(!s.starts_with("tree "))continue;
        int size=int(count(s.begin(),s.end(),'('));
        int parity=size%2;
        (parity?odd:even).push_back(int(tables.size()));
        check(bool(getline(cin,s)));
        istringstream input(s);
        Table t;
        string pair;
        while(input>>pair){
            auto i=pair.find('|'),j=pair.find(':');
            check(i<j && j!=string::npos);
            int a=parse(pair.substr(0,i)),b=parse(pair.substr(i+1,j-i-1));
            int g=stoi(pair.substr(j+1));
            check(g>=-6 && g<=4+parity && (g+parity)%2==0);
            t.cells[a*D+b]=g;
        }
        if(size==1)check(t.get(0,0)!=none);
        else check(t.get(code("S"),code("U"))>=-3);
        tables.push_back(t);
    }
    check(even.size()==37 && odd.size()==52);
}

// With a distinguished incoming branch, its word pair is (S,U). It is
// listed last, so the local words on it are U in run 0 and S in run 1.
int joint(const vector<int>& rest,bool incoming,int need){
    int k=int(rest.size())+int(incoming);
    static map<pair<int,bool>,Scripts> cache;
    auto key=make_pair(k,incoming);
    if(!cache.count(key)){
        auto& choices=cache[key];
        const auto& local=scripts(k,incoming?Root:Loop);
        for(int s:{0,1})for(auto& r:local[s]){
            if(incoming && r.child[k-1]!=code(s?"S":"U"))continue;
            bool valid=true;
            for(int i=0;i<k;i++)if(r.child[i]%W>=14)valid=false;
            if(valid)choices[s].push_back(r);
        }
    }
    int best=none;
    auto& choices=cache.at(key);
    for(auto& a:choices[0])for(auto& b:choices[1]){
        int p=incoming?2*(a.value+b.value)-1:0;
        for(size_t i=0;i<rest.size();i++){
            int u=tables[rest[i]].get(b.child[i],a.child[i]);
            if(u==none){p=none;break;}
            p+=u;
        }
        best=max(best,p);
        if(best>=need)break;
    }
    return best;
}
void check_at_fork(){
    read_tables();
    vector<int> left;
    for(int x:even)if(joint({x},false,0)<0)left.push_back(x);
    check(left.size()==27);
    int pairs=0,shortfall=0;
    for(int x:even)for(int y:even)if(x<=y){
        int p=joint({x,y},false,0);
        check(p>=-2);++pairs;shortfall+=p<0;
    }
    cout<<"ordinary pairs "<<pairs<<" shortfall "<<shortfall<<endl;
    array<int,4> counts{};
    auto test=[&](int i,vector<int> kids){
        int need=i%2?-1:-2;
        check(joint(kids,true,need)>=need);
        ++counts[i];
    };
    for(int x:even){
        for(int u:odd)test(0,{u,x});
        for(int y:even)if(x<=y)test(1,{x,y});
    }
    for(int x:left)for(int y:left)if(x<=y){
        for(int u:odd)test(2,{u,x,y});
        for(int z:left)if(y<=z)test(3,{x,y,z});
    }
    cout<<"branching tests";
    for(int count:counts)cout<<" "<<count;
    cout<<endl;
}
} // namespace ordinary

#ifndef MARKED_LIBRARY
int main(){
    ordinary::check_at_fork();
    close_families();
    check_roots();
}
#endif
