// Finite part of the four-step saving. Based on replay_trees.cpp.
// A terminal mask can omit any one peg of the selected target.
// Compare elements a*phi+b exactly via 2*phi=1+sqrt(5).
#include <algorithm>
#include <array>
#include <cstdlib>
#include <bit>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Graph = vector<vector<int>>;

int bit(int i) { return 1 << i; }

Graph decode(const string& code) {
    Graph g;
    vector<int> stack;
    for (char c : code) {
        if (c == ')') { stack.pop_back(); continue; }
        int v = int(g.size());
        g.emplace_back();
        if (!stack.empty()) {
            g[v].push_back(stack.back());
            g[stack.back()].push_back(v);
        }
        stack.push_back(v);
    }
    return g;
}

string encode(const Graph& g, int v, int parent, int extra) {
    vector<string> parts;
    if (v == extra) parts.emplace_back("()");
    for (int w : g[v]) if (w != parent) parts.push_back(encode(g,w,v,extra));
    sort(parts.begin(), parts.end());
    string code = "(";
    for (auto& s : parts) code += s;
    return code + ")";
}

struct Price {
    int a,b;
    bool le(Price p) const {
        const long long y = a-p.a, x = 2LL*(b-p.b)+y;
        if (x <= 0 && y <= 0) return true;
        if (x >= 0 && y >= 0) return false;
        return y > 0 ? 5*y*y <= x*x : x*x <= 5*y*y;
    }
};

struct Cost {
    int l, b, out;
    bool covers(Cost other) const {
        return l <= other.l && b <= other.b && out <= other.out;
    }
};
struct State { int mask, stage; Cost cost; };
struct Jump { int take, land; char kind; };

template<class Predicate>
int explore(const Graph& tree, bool alternative, bool omit, int target,
            Predicate fits, vector<int>& missing) {
    const int n = int(tree.size()), full = bit(n)-1, p = n, g = n+1;
    Graph adj = tree;
    adj[0].push_back(p);
    adj.push_back({0,g});
    adj.push_back({p});
    vector<Jump> jumps;
    int leaves = 0;
    for (int y = 0; y <= p; ++y) {
        if (y < n && adj[y].size() == 1) leaves |= bit(y);
        for (int x : adj[y]) for (int z : adj[y]) if (x != z) {
            char kind = x == g ? 'F' : x == p ? 'S' :
                        z == g ? 'E' : z == p ? 'R' : '-';
            jumps.push_back({(bit(x)|bit(y)) & full, bit(z) & full, kind});
        }
    }
    vector<bool> wanted(full+1);
    int todo = 0;
    for (int s = 0; s <= full; ++s) {
        if (target >= 0 && s != target) continue;
        if (target == -1 && (s & leaves) != leaves) continue;
        bool independent = true;
        for (int x = 0; x < n; ++x) if (s & bit(x))
            for (int y : tree[x]) if (s & bit(y)) independent = false;
        if (independent && fits({0,0,0},s,leaves)) { wanted[s] = true; ++todo; }
    }
    const int original = todo;
    // 0 = full start or accepted prefix. 1 = awaiting the first letter,
    // 2 = just F, 3 = just S. Between requests the two exterior sites
    // can be reset to the occupations needed for the next jump.
    vector<array<vector<Cost>,4>> labels(full+1);
    vector<State> queue;
    auto add = [&](int mask, int stage, Cost c) {
        if (c.out > n || !fits(c,-1,leaves)) return;
        auto& prev = labels[mask][stage];
        for (Cost old : prev) if (old.covers(c)) return;
        prev.push_back(c);
        queue.push_back({mask,stage,c});
        if (stage == 0) {
            auto test = [&](int m) {
                if (wanted[m] && fits(c,m,leaves)) {
                    wanted[m] = false;
                    --todo;
                }
            };
            test(mask);
            if (omit) for (int v=full^mask; v; v&=v-1) test(mask|(v&-v));
        }
    };
    add(full,0,{0,0,0});
    if (alternative) for (int i = 0; i < n; ++i) add(full^bit(i),1,{0,0,0});
    for (size_t i = 0; todo && i < queue.size(); ++i) {
        auto [s,stage,c] = queue[i];
        for (auto [take,land,k] : jumps) {
            if ((s & take) != take || (s & land)) continue;
            int next = stage;
            if (k != '-') {
                if (stage == 1) {
                    if (k != 'F' && k != 'S') continue;
                    next = k == 'F' ? 2 : 3;
                } else if (stage == 2 || stage == 3) {
                    if (k == 'R' || (stage == 3 && k != 'F')) continue;
                    next = 0;
                }
            }
            add(s ^ take ^ land, next, {c.l+(k=='F'||k=='E'),
                c.b+(k=='S'||k=='R'), c.out+(k=='E'||k=='R')});
        }
    }
    if (!original && target!=-2) throw runtime_error("no admissible target");
    for (int v = 0; v <= full; ++v) if (wanted[v]) missing.push_back(v);
    return original;
}


void check(bool b) { if (!b) throw runtime_error("bound violated"); }
Graph path(int n) { return decode(string(n,'(')+string(n,')')); }
int bits(int s) { return popcount((unsigned)s); }
Price powp(int k){Price p{0,1};while(k--){p={p.a+p.b,p.a};}return p;}
bool cap(Cost c,int target,int power) {
    Price w=powp(power);
    int z=target&1;
    return Price{c.l,c.b}.le({w.a+z,w.b+1-z});
}
struct Row{string tree,mask;int y;};
vector<Row> rows{
{"(((((((((((())))))))))))","100101010001",9},
{"(((((((((((())))))))))))","010101010001",9},
{"(((((((((((())))))))))))","010100100101",7},
{"(((((((((((())))))))))))","010010100101",7},
{"(((((((((((())))))))))))","001010100101",8},
{"(((((((((((())))))))))))","101010100101",8},
{"(((((((((((())))))))))))","001010010101",5},
{"(((((((((((())))))))))))","101010010101",5},
{"((((((((((()()))))))))))","101010100011",8},
{"((((((((((()()))))))))))","010101001011",6},
{"((((((((((())))())))))))","010101001011",7},
{"((((((((((()))))()))))))","101010100011",8},
{"((((((((((())))))())))))","010101001011",7},
{"((((((((((()))))))()))))","101010100011",8},
{"((((((((((())))))))())))","010101001011",6},
{"((((((((((())))))))))())","010101001011",9},
{"(((((((((())(())))))))))","100101010101",8},
{"(((((((((())(())))))))))","010101010101",8},
{"((((((((()())(()))))))))","101010101101",10},
{"((((((((())(()))()))))))","101010101011",7},
{"((((((((())(()))))()))))","101010101011",7},
{"((((((((()))((()))))))))","101010101101",3},
};
int num(const string& mask) {
    int m=0;for(int i=0;i<int(mask.size());i++)if(mask[i]=='1')m|=bit(i);
    return m;
}
struct Parts {
    string X,Y,U,V;
    Parts(const Row &r){
        int d=0,n=0;
        for(char c:r.tree){
            if(c=='(') {
                if(n==r.y||d>0){d++;Y+=c;V+=r.mask[n];}
                else {X+=c;U+=r.mask[n];}
                n++;
            } else if(d){d--;Y+=c;}else X+=c;
        }
    }
};
bool play(const Graph& g,int m,int p) {
    auto fits=[&](Cost c,int, int){return cap(c,m,p);};
    vector<int> bad;
    explore(g,true,true,m,fits,bad);
    return bad.empty();
}

// A branching vertex above the twelve-point end. A selected leaf can be
// set aside entirely. Only retry the trees whose pruning did not suffice.
bool isHair(const Graph&g) {
    if(g[0].size()!=2)return false;
    if(g[g[0][0]].size()!=1&&g[g[0][1]].size()!=1)return false;
    for(const auto &a:g)if(a.size()>2)return false;
    return true;
}
int pcalls[4]={}, calls[4]={}, hairs[4]={};
void fixup(const Graph& g,int m,int k) {
    const int n=g.size();
    if(n<12+k) {
        for(int v=0;v<12;v++)if(!(m&bit(v))){
            Graph h=g; h[v].push_back(n);h.push_back({v});
            fixup(h,m|bit(n),k);
        }
        return;
    }
    if(g[0].size()==1)return;
    for(int i=1;i<n;i++)if(g[i].size()==1&&!(m&bit(i)))return;
    if(isHair(g)){hairs[k]++;return;}
    vector<int> missing;
    auto fits=[&](Cost c,int v,int){return cap(c,v,n-10);};
    calls[k]++;
    explore(g,true,true,m,fits,missing);
    check(missing.empty());
}
void twelve(const Graph& g) {
    for(int k=1;k<=3;k++) {
        vector<int> bad;
        auto fits = [&](Cost c,int m,int leaves) {
          if(m>=0){
            int need=bits(leaves&~m);
            if(need>k || (g[0].size()==1 && (need==k||(m&1))))return false;
          }
          return cap(c,m,2+k);
        };
        pcalls[k]+=explore(g,true,true,-2,fits,bad);
        for(int m:bad)fixup(g,m,k);
    }
}

// Thirteen- to fifteen-point branches with fewer than k=m-12 leaves
// are possible only for m=15 with a pair of paths.
void twoPaths() {
    for(int i=2;i<=7;i++) {
        Graph g=decode("("+string(i,'(')+string(i,')')+
                       string(14-i,'(')+string(14-i,')')+")");
        auto fits=[](Cost c,int v,int){return cap(c,v,5);};
        vector<int> bad;
        explore(g,true,true,-1,fits,bad);
        check(bad.empty());
    }
}
const int bounds[4][12] = {
    // Thousandths. A missing entry after column 1 has a separate bound.
    {0,0,1619,2619,3237,5237,5237,8473,0,0,0,0},
    {0,0,0,0,0,0,0,0,5237,5855,8473,0},
    {0,0,0,0,0,0,0,0,6855,9473,0,0},
    {0,0,1000,1000,2619,2619,2619,2619,2619,3237,4237,5237}
};

void small(const Graph &g) {
    int n=int(g.size());
    for(int i=0;i<4;i++) {
        int w=bounds[i][n];
        if (!w && !(i==0 && n==1) && !(i==3 && n==1)) continue;
        vector<int> bad;
        auto fits = [&](Cost c,int,int) {
            return Price{1000*c.l,1000*c.b}.le({0,w});
        };
        explore(g,i&1,i&2,-1,fits,bad);
        check(bad.empty());
    }
}


int partitions=0;
void partition(int n,int left,int previous,vector<int>& sizes) {
    if (left) {
        for (int i=1;i<=min(left,previous);i++) {
            sizes.push_back(i);
            partition(n,left-i,i,sizes);
            sizes.pop_back();
        }
        return;
    }
    partitions++;
    for(int hole=-1;hole<int(sizes.size());hole++)
        for(int omit=-1;omit<int(sizes.size());omit++) {
            Price sum{0,0};
            for(int j=0;j<int(sizes.size());j++) {
                int d=sizes[j], row=(hole==j)+2*(omit==j);
                if (d==5 && row!=3) {
                    // Exact entries for the partition 5+5+5.
                    const Price entries[]={{2,2},{2,0},{1,2}};
                    sum.a+=1000*entries[row].a;
                    sum.b+=1000*entries[row].b;
                } else if (d>1 && !bounds[row][d]) {
                    // A full play without omission always costs at most
                    // (7/2+2/phi)*d < 4.737*d, by TreeWords.md.
                    sum.b+=4737*d;
                } else {
                    sum.b+=bounds[row][d];
                }
            }
            auto p=powp(n-11);
            if(sum.le({p.a*1000,(1+p.b)*1000})) return;
        }
    throw runtime_error("child partition");
}

void exactFive(const Graph &g) {
    const Price entries[]={{2,2},{2,0},{1,2}};
    for(int row=0;row<3;row++) {
        auto fits=[&](Cost c,int,int){return Price{c.l,c.b}.le(entries[row]);};
        vector<int> bad;
        explore(g,row&1,row&2,-1,fits,bad);
        check(bad.empty());
    }
}

int basenum=0, exceptions=0, innercount=0, crossings=0;
bool allowed(Cost c) {
    // Do not accept a word consisting of three or more R's
    // at the twelve-point base of a unary lift.
    return !(c.l==0 && c.b==c.out && c.out>=3);
}
const int special=bit(2)|bit(4)|bit(6)|bit(9)|bit(11);
void endTest(const Graph&g,const string&t) {
    auto fits=[](Cost c,int v,int){return allowed(c)&&cap(c,v,2);};
    vector<int> bad;
    basenum+=explore(g,true,true,-1,fits,bad);
    bool line=g==path(12);
    for(int m:bad) {
        int count=0;
        for(const auto &r:rows)
            if(t==r.tree && m==num(r.mask)) count++;
        check(count==1);
        exceptions++;
        bool hard=line && (m==special || m==special+1);
        if (!hard) check(play(g,m,3));
        else {
            vector<int> remaining;
            auto positive=[](Cost c,int v,int){return c.out==0 && cap(c,v,4);};
            explore(g,true,true,m,positive,remaining);
            check(remaining.empty());
        }
    }
}

// Each listed row allows exactly one new occupied point y. An internal
// obstruction to this change supplies an edge for an alternative play.
void replace(const Row&r) {
    Graph g=decode(r.tree);
    int m=num(r.mask),y=r.y;
    check(bits(m)>=5);
    check(y>0 && !(m&bit(y)) && r.mask.size()==12 && g.size()==12);
    auto fits=[&](Cost c,int,int){return allowed(c)&&cap(c,m,2);};
    vector<int> bad;
    // The replacement can omit a leaf. Test all independent masks,
    // including those without every leaf, before looking for a witness.
    explore(g,true,false,-2,fits,bad);
    bool ok=false;
    for(int k=0;k<4096;k++)if((k&~m)==bit(y)&&bits(k)>=bits(m)-1) {
        bool ind=true;
        for(int j:g[y])if(k&bit(j))ind=false;
        if(ind && find(bad.begin(),bad.end(),k)==bad.end())ok=true;
    }
    check(ok);
    for(int u=0;u<12;u++) {
        if(!(m&bit(u)) || find(g[y].begin(),g[y].end(),u)!=g[y].end())continue;
        auto a=g;
        a[y].push_back(u); a[u].push_back(y);
        bad.clear();
        explore(a,true,true,m,fits,bad);
        check(bad.empty());
        innercount++;
    }
}

// An obstruction higher up. For long paths, cutting the old edge
// just above y leaves two small subproblems X and Y and a unary lift.
void external(const Row&r,bool hair) {
    int m=num(r.mask), y=r.y;
    Parts b(r);
    check(b.X.size()<=20 && b.X.size()+b.Y.size()==24);
    auto h=decode(hair ? "("+b.Y+")":b.Y);
    int target=hair?2*num(b.V)+1:num(b.V);
    vector<int> bad;
    explore(h,false,false,target,[](Cost c,int,int){return Price{c.l,c.b}.le({3,3});},bad);
    check(bad.empty());
    for(int u=0;u<4;u++)if(u!=3 && !((u&2)&&(m&1))) {
        auto l=decode("(("+b.X+"))");
        int t=4*num(b.U)+u;
        bad.clear();
        auto fits=[&](Cost c,int,int){return Price{c.l,c.b}.le({1+(t&1),3-(t&1)});};
        explore(l,true,true,t,fits,bad);
        check(bad.empty());
        check(l.size()<11 || bits(t)>=3);
    }
    // The removed leaf may have been attached at the first point
    // of the twelve-point path.
    if(hair && !(m&1)) {
        auto d=decode(r.tree);
        d[0].push_back(12); d[y].push_back(12);
        d.push_back({0,y});
        check(play(d,m|bit(12),3));
        crossings++;
    }
    // p is selected. It is either the root itself or a leaf next to it.
    for(int a=0;a<=(hair?2:3);a++)for(int v=0;v<bit(a);v++) {
        int t=(m<<(1+a))|(v<<1)|(!hair);
        if (t & (2*t) & (bit(a+2)-1)) continue;
        auto d=decode(string(a+1,'(')+r.tree+string(a+1,')'));
        int n=int(d.size());
        int p=0;
        if(hair) {
            d[0].push_back(n); d.push_back({0}); p=n;
            t|=bit(n);
        }
        int j=y+a+1;
        d[p].push_back(j); d[j].push_back(p);
        check(play(d,t,int(d.size())-10));
        crossings++;
    }
}

int main() {
    twoPaths();
    vector<int> sizes;
    for(int m=16;m<=20;m++)partition(m,m-1,11,sizes);
    set<string> codes{"()"};
    int count=0;
    for(int n=1;n<=12;n++) {
        set<string> next;
        for(const auto&s:codes) {
            auto g=decode(s);
            if(n==12) {
                twelve(g);
                endTest(g,s);
                count++;
            } else {
                small(g);
                if(n==5)exactFive(g);
                for(int i=0;i<n;i++) next.insert(encode(g,0,-1,i));
            }
        }
        codes.swap(next);
    }
    check(count==4766 && basenum==34821 && exceptions==int(rows.size()));
    for(auto &r:rows) {
        replace(r);
        external(r,false);
        if(decode(r.tree)==path(12) &&
                (num(r.mask)==special || num(r.mask)==special+1)) external(r,true);
    }
    cout<<"trees "<<count<<", targets "<<basenum<<", exceptions "<<exceptions<<endl;
    for(int k=1;k<=3;k++)cout<<"set aside "<<k<<": "<<pcalls[k]
        <<" prunings, "<<calls[k]<<" retries, "<<hairs[k]<<" deferred"<<endl;
    cout<<"partitions "<<partitions<<", internal "<<innercount
        <<", external "<<crossings<<endl;
}
