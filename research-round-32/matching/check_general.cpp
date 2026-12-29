// General.md. Extends research-round-31/matching/check_quarter.cpp
// to endpoints with weights 0,1,3,4, and credits for ordinary pairs.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Assertions are required to check the closed families."
#endif

namespace {
using namespace std;
const array<string,20> words = {
    "", "D", "U", "DC", "DD", "DL", "DU", "UC",
    "UD", "UL", "DLC", "UCC", "UCD", "UCL", "UCU", "UCUC", "DUC","DDD","DLL","DLD"
};
constexpr int W=20, N=34, missing=-1000000;
constexpr int cap=4, goal=6;

// Insert a two-letter identity just before or after a visible letter,
// or at the packed start. Interior jumps between letters are unchanged.
set<string> expand(string w, size_t limit) {
    set<string> all;
    vector<string> todo{w};
    while (!todo.empty()) {
        string a = todo.back();
        todo.pop_back();
        if (!all.insert(a).second || a.size()+2 > limit) continue;
        for (size_t i = 0; i <= a.size(); ++i) {
            auto insert_loop = [&](bool full) {
                todo.push_back(a.substr(0,i)+(full ? "DC" : "CD")+a.substr(i));
            };
            insert_loop(i == 0 || a[i-1] == 'C');
            if (i < a.size()) insert_loop(a[i] != 'C');
        }
    }
    return all;
}

using Triple = array<int,3>; // output, A, B
using Double = array<int,5>; // output, A1,A2, B1,B2
vector<Triple> single_rules;
vector<Double> double_rules;

// Attach B's root as a child to A's root.  Each operation of B must
// be synchronized, while A may also address the new exterior.
void join(const string &a, const string &b, string c, int i, int j,
          set<Triple> &rules) {
    if (a.size() < b.size() || c.size()+a.size()-b.size() > 4) return;
    if (b.empty()) {
        c += a;
        auto it = find(words.begin(), words.end(), c);
        if (it != words.end())
            rules.insert({static_cast<int>(it-words.begin()), i, j});
        return;
    }
    join(a.substr(1),b,c+a[0],i,j,rules);
    const string pair = a.substr(0,1)+b[0];
    if (pair == "DD") c += 'U';
    else if (pair == "DC") c += 'L';
    else if (pair != "CU" && pair != "DL" && pair != "LD" && pair != "UC") return;
    join(a.substr(1),b.substr(1),c,i,j,rules);
}

void build_rules() {
    vector<set<string>> left(W), right(W);
    for (int i = 0; i < W; ++i) {
        left[i] = expand(words[i],10);
        right[i] = expand(words[i],6);
    }
    set<Triple> rules;
    for (int i = 0; i < W; ++i) for (int j = 0; j < W; ++j)
        for (auto &a : left[i]) for (auto &b : right[j])
            join(a,b,"",i,j,rules);

    single_rules.assign(rules.begin(),rules.end());
}

const array<pair<int,int>,N-W> slots = {{
    {1,2}, {1,6}, {1,7}, {1,8}, {1,14}, {1,16}, {2,4},
    {2,5}, {2,6}, {2,8}, {2,9}, {3,4}, {4,7}, {13,14},
}};

void build_pairs() {
    map<pair<int,int>,int> id;
    for (int k=W; k<N; ++k) id[slots[k-W]]=k;
    auto rep = [&](int i, int j) -> pair<int,int> {
        auto it = id.find(minmax(i,j));
        if (it==id.end()) return minmax(i,j);
        return {it->second,-1};
    };
    for (int k=0; k<N; ++k) {
        auto [i,j] = k<W ? pair{k,k} : slots[k-W];
        for (auto [a,b,c]:single_rules) if (a==i)
            for (auto [d,e,f]:single_rules) if (d==j) {
                auto [g,h] = rep(b,e);
                auto [u,v] = rep(c,f);
                if (h<0 || v<0) double_rules.push_back({k,g,h,u,v});
            }
    }
}

struct Table:array<int,N>{int bank=0;};
array<vector<Double>,N> lefter,righter;
array<vector<array<int,6>>,2*N-W> lmix,rmix,bothmix;
bool boosted(const Table& z,int k) {
    auto [i,j]=slots[k-W];
    return z[k]!=missing && (z[i]==missing || z[j]==missing || z[k]>z[i]+z[j]);
}
int ceil_half(int p) { return (p+(p>0))/2; }

Table add(const Table& x, const Table& y, int bonus) {
    Table z;
    z.fill(missing);z.bank=x.bank+y.bank;
    for (auto [k,i,j]:single_rules) {
        if (x[i]==missing || y[j]==missing) continue;
        z[k]=max(z[k],x[i]+y[j]+bonus);
    }
    auto offer=[&](const Double& d0){ auto [k,a,b,c,d]=d0;
        if (x[a]==missing || (b>=0 && x[b]==missing) ||
            y[c]==missing || (d>=0 && y[d]==missing)) return;
        int p=2*bonus+x[a]+(b<0?0:x[b])+y[c]+(d<0?0:y[d]);
        z[k]=max(z[k],k<W?ceil_half(p):p);
    };
    for (int k=W;k<N;++k) {
        if (boosted(x,k)) for (auto h:lefter[k]) offer(h);
        if (boosted(y,k)) for (auto h:righter[k]) offer(h);
    }
    return z;
}

void clip(Table& z) {
    for (int k=W; k<N; ++k) {
        auto [i,j]=slots[k-W];
        if (z[i]!=missing && z[j]!=missing) z[k]=max(z[k],z[i]+z[j]);
    }
    for (int k=0; k<N; ++k) {
        int lim=k<W?cap:2*cap;
        z[k]=z[k]<-2*lim?missing:min(z[k],lim);
    }
}
bool weak(const Table& x, const Table& y) {
    if(x.bank>y.bank)return false;
    for (int k=0; k<N; ++k) if (x[k]>y[k]) return false;
    return true;
}

Table leaf(bool allow, bool counts) {
    Table t;
    t.fill(missing);
    if (allow) t[0]=t[3]=1;
    t[1]=counts?-3:1;
    clip(t);
    return t;
}

// C4 rooted at 0, target {0,2}. The only ordinary jumps fill a hole
// with two consecutive occupied predecessors in one of the orientations.
Table square() {
    Table t;
    t.fill(missing);
    for (int k=0; k<W; ++k) {
        set<pair<int,size_t>> states;
        vector<pair<int,size_t>> todo{{15,0}};
        while (!todo.empty()) {
            auto [p,i]=todo.back();
            todo.pop_back();
            if (!states.emplace(p,i).second) continue;
            if (i==words[k].size()) {
                if (!(p&10)) t[k]=max(t[k],-4+4*((p&1)+((p>>2)&1)));
            } else {
                char c=words[k][i];
                if (c==((p&1)?'D':'C')) todo.emplace_back(p^1,i+1);
                for (int bit:{2,8}) if ((p&1) && c==((p&bit)?'U':'L'))
                    todo.emplace_back(p^1^bit,i+1);
            }
            for (int u=0; u<4; ++u) for (int step:{1,3}) {
                int pairbits=(1<<u)|(1<<((u+step)%4));
                int hole=1<<((u+2)%4);
                if ((p&pairbits)==pairbits && !(p&hole))
                    todo.emplace_back(p^pairbits^hole,i);
            }
        }
    }
    clip(t);
    return t;
}

Table combine(const Table& x, const Table& y) {
    Table z=add(x,y,0);
    clip(z);
    return z;
}

// Ordered scores for different choices of the upper endpoint.
constexpr int R=2*N-W;
array<pair<int,int>,R> indices;
int ord[W][W];
int unordered_slot(int k) { return k<N?k:k-N+W; }
vector<array<int,6>> carry, cross;
void build_mixed() {
    for (int i=0; i<W; ++i) for (int j=0; j<W; ++j) ord[i][j]=i==j?i:-1;
    for (int k=W; k<N; ++k) {
        auto [a,b]=slots[k-W];
        ord[a][b]=k;
        ord[b][a]=k+N-W;
    }
    for (int i=0; i<W; ++i) for (int j=0; j<W; ++j)
        if (ord[i][j]>=0) indices[ord[i][j]]={i,j};
    for (int k=0; k<R; ++k) {
        auto [i,j]=indices[k];
        assert(ord[i][j]==k);
        for (auto [u,a,b]:single_rules) if (u==i)
            for (auto [v,c,d]:single_rules) if (v==j) {
                int o=ord[b][d]>=W?unordered_slot(ord[b][d]):-1;
                if (ord[a][c]>=0 || o>=0) carry.push_back({k,a,b,c,d,o});
                if (ord[b][d]>=0) cross.push_back({k,a,c,b,d,ord[b][d]});
            }
    }
}

int both(int a, int b) { return a==missing || b==missing?missing:a+b; }
struct Choice {
    Table x,y;
    array<int,R> mix;
    Choice(const Table& a, const Table& b): x(a),y(b) {
        for (int k=0; k<R; ++k) {
            auto [i,j]=indices[k];
            mix[k]=both(x[i],y[j]);
        }
    }

    Choice append(const Table& t) const {
        Choice q(combine(x,t),combine(y,t));
        auto offer=[&](const array<int,6>& h){auto [k,a,b,c,d,o]=h;
            int left=ord[a][c]>=0?mix[ord[a][c]]:both(x[a],y[c]);
            int right=o>=0?t[o]:both(t[b],t[d]);
            q.mix[k]=max(q.mix[k],both(left,right));
        };
        for(int k=0;k<R;++k){
            auto [i,j]=indices[k];
            if(mix[k]>both(x[i],y[j])) for(auto h:lmix[k])offer(h);
        }
        for(int k=W;k<N;++k)if(boosted(t,k)) for(auto h:rmix[k])offer(h);
        for (int& z:q.mix) z=z< -4*cap?missing:min(z,2*cap);
        return q;
    }

    // Either left0 with x, or left1 with y. Missing one target costs 4.
    Table close(const Table& left0, const Table& left1, int cost0, int cost1) const {
        Table z=add(left0,x,-cost0), w=add(left1,y,-cost1);
        for (int j=0; j<N; ++j) z[j]=max(z[j],w[j]);
        for (int ki=0;ki<R;++ki) {
            auto [i,j]=indices[ki];
            if(mix[ki]<=both(x[i],y[j]))continue;
            for(auto [k,a,c,b,d,o]:bothmix[ki]) {
                assert(ord[b][d]==o);
                int h=both(both(left0[a],left1[c]),mix[o]);
                if (h==missing) continue;
                h-=cost0+cost1;
                int p=unordered_slot(k);
                z[p]=max(z[p],k<W?ceil_half(h):h);
            }
        }
        ++z.bank;
        clip(z);
        return z;
    }
};
bool weak(const Choice& x, const Choice& y) {
    if (!weak(x.x,y.x) || !weak(x.y,y.y)) return false;
    for (int k=0; k<R; ++k) if (x.mix[k]>y.mix[k]) return false;
    return true;
}

template<class T> struct Entry {
    T t;
    int generation;
};
template<class T> struct Family {
    vector<Entry<T>> members;
    bool store(const T& z, int g) {
        for (const auto& e:members) if (weak(e.t,z)) return false;
        assert(g>=0); // During final full verification, additions are forbidden.
        erase_if(members,[&](const auto& e){return weak(z,e.t);});
        members.push_back({z,g});
        return true;
    }
};
enum {A,B,Z,F,K,H,M,OUT,Q,T,E,G,NA};
enum {I,J,X,Y,V,II,NP};
array<Family<Table>,NA> single;
array<Family<Choice>,NP> paired;
long long roots=0, unpaired=0;
bool good(const Table& t) {
    assert(words[1]=="D" && words[2]=="U" && slots[0]==make_pair(1,2));
    assert(words[7]=="UC" && words[9]=="UL" && words[14]=="UCU");
    return t[1]>=0 || t[2]>=-4 || t[W]>=-4 ||
           t[7]>=0 || t[9]>=0 || t[14]>=-4;
}
long long verified=0;
// Round by weight parity. A sum is congruent to twice the weight modulo 4.
void adjust(Table& a,int parity){
    for(int k=0;k<N;k++)if(a[k]!=missing){
      int mul=k<W?1:2;
      a[k]+=((mul*parity-a[k]) & (2*mul-1));
    }
}
bool step(int g) {
    const Table i=leaf(true,true), b=leaf(false,false), r=leaf(true,false);
    const auto prev=single;
    const auto part=paired;
    bool changed=false;
    auto put=[&](int c,Table z) {
        adjust(z,c==Q);
        // The bonus is paid for by goal distinct ordinary pairs.
        z.bank=min(z.bank,goal);
        if(z.bank>=goal){
           for(int k=0;k<N;k++)if(z[k]!=missing)z[k]+=k<W?2:4;
           clip(z);z.bank-=goal;
        }
        if (g<0) ++verified;
        if (c==A || c==B || c==F || c==OUT || c==T || c==E) {
            assert(good(z));
            if (g<0) {
                ++roots;
                if (z[W]<-4) ++unpaired;
            }
        }
        changed|=single[c].store(z,g);
    };
    auto choose=[&](int c,Choice p) {
        assert(p.x.bank==p.y.bank);
        p.x.bank=p.y.bank=min(p.x.bank,goal);
        adjust(p.x,1);
        adjust(p.y,1);
        for (int& v:p.mix) if (v!=missing) v+=(2-v)&3;
        if (g<0) ++verified;
        changed|=paired[c].store(p,g);
    };
    if (g<=0) {
        Table j=i;
        for(int k=0;k<N;k++) if(j[k]!=missing)j[k]-=k<W?1:2;
        changed|=single[T].store(j,g); // singleton, no initial move needed
        put(A,square());
        Table out;
        out.fill(missing);
        out[0]=out[3]=3-4;
        out[1]=3;
        put(Q,out);
        out[0]=out[3]=4-4;
        out[1]=4;
        choose(II,Choice(i,b));
        put(M,out);
        choose(I,Choice(i,b));
        choose(X,Choice(i,b));
        choose(J,Choice(r,b));
        if (g==0) return changed;
    }
    for (const auto& [p,h]:part[II].members) if (g<0 || h==g-1) put(G,p.close(b,r,0,4));
    for (const auto& [p,h]:part[I].members) if (g<0 || h==g-1) {
        put(F,p.close(b,i,0,0));
        put(Z,p.close(b,r,0,4));
    }
    for (const auto& [p,h]:part[V].members) if (g<0 || h==g-1) {
        Table z=p.close(b,r,0,4);
        put(K,z);
        put(B,z);
    }
    for (const auto& [p,h]:part[J].members) if (g<0 || h==g-1) put(H,p.close(b,i,4,0));
    for (const auto& [p,h]:part[X].members) if (g<0 || h==g-1) {auto z=p.close(b,i,0,0);put(A,z);}
    for (const auto& [p,h]:part[Y].members) if (g<0 || h==g-1) {auto z=p.close(b,i,4,0);put(A,z);}

    for (auto [left,right,out]:{Triple{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
         {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
         {H,K,A},{Z,B,B},{Z,F,B},{T,G,T},{G,T,E},
         {G,T,G},{Q,Q,OUT},{M,A,OUT},{M,B,OUT},{M,F,OUT},
         {M,OUT,OUT},{M,E,OUT},{A,E,A},{A,OUT,A},{B,E,B},
         {B,OUT,B},{F,E,F},{F,OUT,F},{Z,E,Z},{Z,OUT,Z},
         {K,E,K},{K,OUT,K},{Z,E,K},{Z,OUT,K},{Q,A,Q},
         {Q,B,Q},{Q,F,Q},{Q,OUT,Q},{Q,E,Q},{OUT,A,OUT},
         {OUT,B,OUT},{OUT,F,OUT},{OUT,OUT,OUT},{OUT,E,OUT},{G,A,G},
         {G,B,G},{G,F,G},{G,OUT,G},{G,E,G}})
        for (const auto& a:prev[left].members) for (const auto& d:prev[right].members)
            if (g<0 || max(a.generation,d.generation)==g-1)
                put(out,combine(a.t,d.t));
    for (auto [left,right,out]:{Triple{I,Z,I},{I,Z,V},{V,Z,V},{X,B,X},{J,B,J},
         {J,A,Y},{Y,A,Y},{Y,B,Y},{J,F,J},{Y,F,Y},
         {II,G,II},{X,E,X},{X,OUT,X},{Y,E,Y},{Y,OUT,Y},
         {J,E,J},{J,OUT,J},{I,E,I},{I,OUT,I},{V,E,V},
         {V,OUT,V},{I,E,V},{I,OUT,V}})
        for (const auto& a:part[left].members) for (const auto& d:prev[right].members)
            if (g<0 || max(a.generation,d.generation)==g-1) choose(out,a.t.append(d.t));
    return changed;
}
}
int main() {
    build_rules();
    build_pairs();
    build_mixed();
    // Skip some offers to save time. Only lower bounds are needed.
    for(auto t:double_rules){
       if(t[2]<0)lefter[t[1]].push_back(t);
       if(t[4]<0)righter[t[3]].push_back(t);
    }
    for(auto t:carry){
       if(ord[t[1]][t[3]]>=0)lmix[ord[t[1]][t[3]]].push_back(t);
       if(t[5]>=0)rmix[t[5]].push_back(t);
    }
    for(auto t:cross)bothmix[t[5]].push_back(t);
    std::cout<<"rules "<<single_rules.size()<<" "<<double_rules.size()
             <<" "<<carry.size()<<" "<<cross.size()<<"\n";
    int g=0;
    while (step(g)) ++g;
    assert(!step(-1));
    assert(unpaired==0);
    std::cout<<"generation "<<g<<" | A B Z F K H M OUT Q T E G";
    for (const auto& family:single) std::cout<<" "<<family.members.size();
    std::cout<<" | I J X Y V II";
    for (const auto& family:paired) std::cout<<" "<<family.members.size();
    std::cout<<"\nall productions verified (excluding singleton): "<<verified
             <<"\nroot productions "<<roots<<", without pair bound "<<unpaired<<"\n";
}
