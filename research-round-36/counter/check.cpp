// Odd cycles and marked pairs coexist. See Mixed.md. The grammar extends
// the preceding round's Cycles and Surplus with separate inventories.
#include "interval.hpp"
#include <charconv>
#include <string_view>
#include <map>

namespace {
namespace direct {
using namespace interval;
struct Board {
    Adj g{},pairs{},inside{};
    Mask white=0, flex=0, oncycle=0, required=0;
#ifdef REMATCH
    Mask sMask=0, tMask=0;
#endif
    int pos=0;
    size_t idx=0;
    int parse(const string &s){
        assert(pos<n && idx<s.size());
        int i=pos++;
        char c=s[idx++];
        if(c=='Q'){
            assert(pos+3<=n);
            pos+=3;
            white|=bit(i)|bit(i+2);
            for(int j=0;j<4;j++)edge(g,i+j,i+(j+1)%4);
            edge(pairs,i,i+1);edge(pairs,i+2,i+3);
        }else {
            assert(string("bwxijug").find(c)!=string::npos);
            if(c=='w'||c=='i'||c=='u')white|=bit(i);
            if(c=='x')flex|=bit(i);
            if(c=='i'||c=='j')oncycle|=bit(i);
            if(c=='i'||c=='g')required|=bit(i);
#ifdef REMATCH
            if(c=='g')sMask|=bit(i);
            if(c=='u')tMask|=bit(i);
#endif
        }
        while(idx<s.size()&&s[idx]!=')'){
            char r=s[idx++];assert(r>='0'&&r<='4');
            int j=parse(s);
            assert(idx<s.size() && s[idx]==')');
            ++idx;
            edge(g,i,j);
            if(r=='1')edge(pairs,i,j);
            if(r=='2')edge(inside,i,j);
        }
        return i;
    }
    bool match(Mask todo){
        if(!todo)return true;
        int i=at(todo);assert(!pairs[i]);
        for(Mask v=inside[i];v;v-=low(v)){
            int j=at(v);
            assert(!(bit(j)&required));
            if(pairs[j])continue;
            edge(pairs,i,j);
            if(match(todo^bit(i)))return true;
            pairs[i]=pairs[j]=0;
        }
        return false;
    }
    void verify(const string &s,int alpha,int cycles,int exposed,Stats &stats){
        parse(s);
        assert(idx==s.size()&&pos==n&&popcount(white)==alpha);
        int found=0;
        while(oncycle){
            ++found;
            Mask all=low(oncycle);
            while(true){
                Mask old=all;
                for(Mask v=all;v;v-=low(v))all|=inside[at(v)];
                if(old==all)break;
            }
            assert(!(all&~oncycle));oncycle^=all;
            Mask ends=0;
            for(Mask v=all;v;v-=low(v)){
                int d=popcount(inside[at(v)]);assert(d==1||d==2);
                if(d==1)ends|=low(v);
            }
            assert(popcount(ends)==2&&!(ends&white));
            edge(g,at(ends),at(ends^low(ends)));
        }
        const bool matched=match(required);
        assert(found==cycles && matched);
        Graph test(g,pairs,white,flex,stats);
        assert(popcount(test.exposed)==exposed);
#ifdef REMATCH
        test.restrictEdges(sMask,tMask);
#endif
        test.verify();
    }
};
}


enum Kind { A,B,Z,F,K,H,I,J,X,Y,V,D,E,P,L,M,N,No,Yes,Bare,Ready,C,G,O,R,types };
enum Mode { pending, emptyRoot, complete, fullJ, modes };
constexpr int imp=-80, n=interval::n;
int tau, nu, targetU, targetR, targetP;
int alpha() { return n-tau; }

struct Value {
    int8_t a[modes][W];
    Value() { for(auto &v:a) for(auto &e:v) e=imp; }
    bool le(const Value &b) const {
        for(int i=0;i<modes;i++) for(int j=0;j<W;j++) if(a[i][j]>b.a[i][j]) return false;
        return true;
    }
    // Two tables, one for a subtree and one for the rest of the expression.
    bool enough(const Value &price) const {
        for(int i=0;i<modes;i++) for(int j=0;j<W;j++)
            if(a[i][j]+price.a[i][j]>=0) return true;
        return false;
    }
};

Value required(int alpha) {
    Value price;
    for(int w=0;w<W;w++) {
        int g=5-alpha;
        for(char c:words[w]) g+=(c=='U')-(c=='L'||c=='C');
        price.a[complete][w]=g;
        price.a[fullJ][w]=g+1;
    }
    return price;
}

// Bit 0 permits matching the two endpoints. Bit 1 is internal to the
// same odd cycle. Bit 2 closes a child cycle with its all-black option.
template<class Visit>
void transitions(int flags, Visit visit) {
    for(auto [q,x,y]:single_rules) {
        auto add=[&](int k,int i,int j,int bonus=0) { visit(k,q,i,x,j,y,bonus); };
        for(int i=0;i<=complete;i++) add(i,i,complete);
        if(flags&1) {
            add(complete,emptyRoot,pending);
            add(complete,pending,emptyRoot);
        }
        if(flags&2) add(fullJ,fullJ,fullJ);
        else add(fullJ,fullJ,complete);
        if(flags&4) for(int i=0;i<modes;i++) add(i,i,fullJ,1);
    }
}
Value combine(const Value &a,const Value &b,int flags) {
    Value c;
    transitions(flags,[&](int k,int q,int i,int x,int j,int y,int bonus) {
        int s=a.a[i][x],t=b.a[j][y];
        if(s==imp || t==imp) return;
        assert(-n<=s+t+bonus && s+t+bonus<=n);
        c.a[k][q]=max<int>(c.a[k][q],s+t+bonus);
    });
    return c;
}
Value project(const Value &price,const Value &sibling,int flags,bool left) {
    Value out;
    transitions(flags,[&](int k,int q,int i,int x,int j,int y,int bonus) {
        int s=price.a[k][q], t=left?sibling.a[j][y]:sibling.a[i][x];
        if(s==imp || t==imp) return;
        auto &target=left?out.a[i][x]:out.a[j][y];
        assert(imp<s+t+bonus && s+t+bonus<=n);
        target=max<int>(target,s+t+bonus);
    });
    return out;
}

struct Inventory {
    int u=0,r=0,p=0;
    Inventory operator+(Inventory b) const { return {u+b.u,r+b.r,p+b.p}; }
    int index() const {
        assert(0<=u && u<=15 && 0<=r && r<=3 && 0<=p && p<=3);
        return (u*4+r)*4+p;
    }
};
Inventory close(int k) {
    return {k>=C,k>=D && k<=N,k>=No && k<=Ready};
}
bool viable(int k,int size,Inventory parts) {
    auto [u,r,p]=parts+close(k);
    if(u>targetU || r>targetR || p>targetP) return false;
    int missing=3*(targetR-r)+2*(targetP-p);
    if(k==P || k==D) missing+=2;
    if(k==L || k==No || k==Yes || (k>=I && k<=V)) ++missing;
#ifdef TRIMMED
    missing+=2*(targetU-u)+(k==G || k==C);
#else
    missing+=targetU-u+2*(k==G)+(k==O);
#endif
    return size+missing<=n;
}
bool terminal(int k) {
#ifdef TRIMMED
    if(k==O) return true;
#else
    if(k==C) return true;
#endif
    return k==A || k==B || k==F || k==R || k==Ready || k==M || k==E || k==N;
}
bool allowedS(const string &expr) {
    int s=count(expr.begin(),expr.end(),'g'), c=2*nu-tau;
#ifdef TRIMMED
    assert(s==targetU);
#endif
    return 13-c-targetR<=s && s<=2*c-12 && (tau!=12 || s==12);
}

using ID=uint32_t;
struct Row: Value {
    Count weight=1;
    ID signature=0;
    char name=0;
    vector<uint64_t> origins;
    void absorb(const Row &b) {
        assert(!origins.empty() && !b.origins.empty());
        add_count(weight,b.weight);
        origins.insert(origins.end(),b.origins.begin(),b.origins.end());
    }
};
Row leaf(char c) {
    Row z;
    z.name=c;
    z.a[pending][0]=z.a[pending][3]=(c=='w'||c=='i'||c=='x'||c=='u');
    z.a[pending][1]=z.a[emptyRoot][1]=0;
    if(c=='b' || c=='j' || c=='x' || c=='u') {
        z.a[complete][1]=0;
        z.a[complete][0]=z.a[complete][3]=c=='u'?1:-1;
    }
    if(c=='j') z.a[fullJ][0]=z.a[fullJ][3]=0;
    if(c=='i') z.a[fullJ][1]=0;
    return z;
}
// Each matching of the four-cycle can be used if both pairs have holes.
Row square() {
    Row t;
    t.name='Q';
    for(int k=0;k<W;k++) {
        set<pair<int,size_t>> seen;
        vector<pair<int,size_t>> todo{{15,0}};
        while(!todo.empty()) {
            auto [p,i]=todo.back();
            todo.pop_back();
            if(!seen.emplace(p,i).second) continue;
            if(i==words[k].size()) {
                if(((p&3)!=3 && (p&12)!=12) || ((p&6)!=6 && (p&9)!=9))
                    t.a[complete][k]=max<int>(t.a[complete][k],(p&1)+((p>>2)&1));
            } else {
                char c=words[k][i];
                if(c==((p&1)?'D':'C')) todo.emplace_back(p^1,i+1);
                for(int bit:{2,8}) if((p&1) && c==((p&bit)?'U':'L'))
                    todo.emplace_back(p^1^bit,i+1);
            }
            for(int start=0;start<4;start++) for(int step:{1,3}) {
                int pairbits=(1<<start)|(1<<((start+step)%4));
                int hole=1<<((start+2)%4);
                if((p&pairbits)==pairbits && !(p&hole)) todo.emplace_back(p^pairbits^hole,i);
            }
        }
    }
    return t;
}

// Preserve the colors and internal edges of the two kinds of paths and
// trees. The representative supplies all ordinary matched edges.
string canon(const string &s,size_t &i) {
    assert(i<s.size());
    string z(1,s[i++]);
    vector<string> parts;
    while(i<s.size() && s[i]!=')') {
        char tag=s[i++];
        parts.push_back(string(1,tag=='2'?'2':'0')+canon(s,i)+")");
        assert(i<s.size() && s[i]==')');
        ++i;
    }
    sort(parts.begin(),parts.end());
    for(auto &a:parts) z+=a;
    return z;
}
struct Stats {
    Count roots=0, expressions=0, low=0, raw=0;
    map<string,string> reps;
};
Stats stats;
Count opened=0,total=0;
vector<Row> saved;
struct Group {
    Inventory inv;
    vector<ID> ids;
};
vector<Group> bySize[n+1][types];
// Current size only. No pointers into the vector of previous tables.
vector<Row> building[types][256];
using Signature=array<int8_t,W*modes>;
map<Signature,ID> signatures;
void freeze(int size) {
    for(int k=0;k<types;k++) for(int i=0;i<256;i++) {
        auto &v=building[k][i];
        if(v.empty()) continue;
        Group group{{i/16,i/4%4,i%4},{}};
        for(auto &z:v) {
            Signature s{};
            for(int j=0;j<modes;j++) copy_n(z.a[j],W,s.begin()+j*W);
            assert(saved.size()<(1U<<29));
            z.signature=signatures.emplace(s,ID(signatures.size()+1)).first->second;
            group.ids.push_back(ID(saved.size()));
            saved.push_back(std::move(z));
        }
        bySize[size][k].push_back(std::move(group));
        v.clear();
    }
}
// The full key includes both signatures and the transition relation.
// Hash collisions invalidate entries, they never identify two values.
struct Cache { uint64_t key=0; Value val; };
constexpr int bits=18;
array<Cache,1<<bits> cache;
const Value &joined(ID x,ID y,int flags) {
    auto &a=saved[x], &b=saved[y];
    uint64_t key=(uint64_t(a.signature)<<32)|(uint64_t(b.signature)<<3)|flags;
#ifdef NO_CACHE
    static Value val;
    (void)key; (void)cache;
    val=combine(a,b,flags);
    return val;
#else
    auto &slot=cache[(key*UINT64_C(11400714819323198485))>>(64-bits)];
    if(slot.key!=key) {
        slot.key=key;
        slot.val=combine(a,b,flags);
    }
    return slot.val;
#endif
}

using Visit=function<void(const Value &,const string &)>;
void refine(const Row &row,const Value &price,const Visit &take) {
    if(row.origins.empty()) {
        assert(row.name);
        take(row,string(1,row.name));
        return;
    }
    for(uint64_t origin:row.origins) {
        add_count(opened);
        int flags=(origin>>3)&7;
        char tag='0'+(origin&7);
        ID i=ID(origin>>35), j=ID((origin>>6)&((1U<<29)-1));
        assert(i<saved.size() && j<saved.size());
        auto &a=saved[i], &b=saved[j];
        if(joined(i,j,flags).enough(price)) continue;
        auto left=project(price,b,flags,true);
        refine(a,left,[&](const Value &x,const string &s) {
            auto right=project(price,x,flags,false);
            if(b.enough(right)) return;
            refine(b,right,[&](const Value &y,const string &t) {
                Value val=combine(x,y,flags);
                assert(!val.enough(price));
                take(val,s+tag+t+")");
            });
        });
    }
}
void put(int k,int size,Inventory parts,Row z) {
    assert(viable(k,size,parts));
    add_count(total);
    if(size==n) {
        if(!terminal(k) || (parts+close(k)).index()!=Inventory{targetU,targetR,targetP}.index()) return;
        add_count(stats.roots);
        add_count(stats.expressions,z.weight);
        auto price=required(alpha());
        if(!z.enough(price)) {
            add_count(stats.low);
            refine(z,price,[&](const Value &,const string &expr) {
                if(!allowedS(expr)) return;
                add_count(stats.raw);
                size_t i=0;
                string key=canon(expr,i);
                assert(i==expr.size());
                stats.reps.emplace(key,expr);
            });
        }
        return;
    }
    auto &v=building[k][parts.index()];
    if(!z.origins.empty()) {
        for(auto &a:v) if(!a.origins.empty() && a.le(z)) { a.absorb(z); return; }
        erase_if(v,[&](const Row &a) {
            if(a.origins.empty() || !z.le(a)) return false;
            z.absorb(a);
            return true;
        });
    }
    v.push_back(std::move(z));
}

int flagsFor(char a,char b,int tag) {
    auto white=[](char c) { return c=='w'||c=='i'||c=='Q'; };
    auto black=[](char c) { return c=='b'||c=='x'||c=='j'; };
    bool match=(white(a) && black(b)) || (black(a) && white(b)) ||
               (a=='u' && b=='g') || (b=='u' && a=='g');
    bool cycle=tag==2 && (a=='i'||a=='j');
    return int(match)+2*cycle+4*(tag==3);
}
void build(int size) {
    // Tag 1 pairs the single first vertex with its child.
    // Tag 2 stays within the same critical tree or odd path.
    // Tag 3 closes an odd path. Tag 4 joins two halves of a marked pair.
    auto add=[&](int i,int j,int k,int tag=0) {
        if(size==n && !terminal(k)) return;
        Inventory plus=(tag==2 || tag==4)?Inventory{}:close(j);
        if(tag==0 && plus.r) tag=3;
        for(int m=1;m<(tag==1?2:size);m++) {
            for(auto &left:bySize[m][i]) for(auto &right:bySize[size-m][j]) {
                auto parts=left.inv+right.inv+plus;
                if(!viable(k,size,parts)) continue;
                for(ID x:left.ids) for(ID y:right.ids) {
                    auto &a=saved[x], &b=saved[y];
                    int flags=flagsFor(a.name,b.name,tag);
                    Row z;
                    static_cast<Value&>(z)=joined(x,y,flags);
                    z.name=a.name;
                    assert(b.weight && a.weight<=numeric_limits<Count>::max()/b.weight);
                    z.weight=a.weight*b.weight;
                    z.origins.push_back((uint64_t(x)<<35)|(uint64_t(y)<<6)|(flags<<3)|tag);
                    put(k,size,parts,std::move(z));
                }
            }
        }
    };
    if(size==4) put(A,4,{},square());
    add(X,I,F,1); add(J,I,Z,1); add(J,V,K,1); add(J,V,B,1);
    add(I,J,H,1); add(I,X,A,1); add(I,Y,A,1);
    // Ordinary matched pairs and cut alternating even cycles.
    for(auto [l,q,k]:{Triple{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
         {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
         {H,K,A},{I,Z,I},{I,Z,V},{V,Z,V},{X,B,X},{J,B,J},
         {J,A,Y},{Y,A,Y},{Y,B,Y},{J,F,J},{Y,F,Y}}) add(l,q,k);
    // Odd cycles start as alternating paths with two black ends.
    for(int h:{D,E}) {
        add(h,L,h==D?E:N,2);
        add(P,h,L,2);
        add(L,h,M,2);
    }
    for(int a:{A,B,F}) add(D,a,D);
    add(P,Z,P);
    for(int h:{D,B,Z,Y,Yes}) add(h,M,h);
    add(Z,M,B); add(J,M,Y); add(No,M,Yes);
    // Marked pairs require a white child or a white parent in H.
    add(No,No,Bare,4); add(No,Yes,Ready,4); add(Yes,No,Ready,4); add(Yes,Yes,Ready,4);
    for(int h:{B,F}) { add(No,h,No); add(Yes,h,Yes); }
    add(No,A,Yes); add(Yes,A,Yes);
    for(int h:{A,I,V,P}) add(h,Bare,h);
    add(I,Bare,V);
#ifdef TRIMMED
    // One S,T pair at a time. Both ends receive their children before
    // the pair closes. C and G are incomplete, O and R complete.
    add(C,G,O,2); add(G,C,R,2);
    add(G,O,G); add(C,R,C);
#else
    // Critical trees with exactly two internal neighbours at each g.
    add(C,O,C,2); add(G,C,O,2); add(O,C,R,2);
    add(G,C,G); add(C,R,C);
#endif
    for(int h:{A,B,F,M}) add(G,h,G);
    // Extra black children with a completed attachment.
    for(int q:{E,N,Ready,R}) {
        for(int h:{D,P,A,B,F,K,I,J,X,Y,V,Z,G,No,Yes}) add(h,q,h);
        add(Z,q,K); add(I,q,V);
    }
}

int number(const char *s) {
    int v=0;
    string_view view(s);
    auto [end,ec]=from_chars(s,s+view.size(),v);
    if(ec!=errc() || end!=s+view.size() || v<0 || v>1000000) return -1;
    return v;
}
void run(int part,int parts) {
    build_rules();
    for(auto [k,c]:{pair{I,'w'},pair{X,'x'},pair{J,'b'},pair{C,'u'},
                    pair{G,'g'},pair{No,'b'},pair{D,'j'},pair{P,'i'}})
        if(viable(k,1,{})) put(k,1,{},leaf(c));
    freeze(1);
    for(int i=2;i<=n;i++) {
        build(i);
        freeze(i);
#ifdef REPORT
        cerr<<i<<" generated "<<total<<" rows "<<saved.size()<<" signatures "<<signatures.size()
            <<" opened "<<opened<<" shapes "<<stats.reps.size()<<endl;
#endif
    }
    assert(stats.roots);
    cout<<n<<" "<<tau<<" "<<nu<<" "<<targetR<<" "<<targetU<<" "<<targetP<<" "
        <<total<<" "<<opened<<" "<<stats.roots<<" "<<stats.expressions<<" "<<stats.low<<" "
        <<stats.raw<<" "<<stats.reps.size()<<endl;
    vector<Row>().swap(saved);
    interval::Stats v;
    Count index=0,done=0;
    for(auto &[key,expr]:stats.reps) {
        if(index++ % parts != Count(part)) continue;
        direct::Board{}.verify(expr,alpha(),targetR,2*targetP+targetR,v);
        add_count(done);
#ifdef REPORT
        if(done%100==0) cerr<<"checked "<<done<<" states "<<v.states<<endl;
#endif
    }
    cout<<part<<" "<<parts<<" "<<done<<" "<<v.calls<<" "<<v.protected_splits<<" "
        <<v.endpoint_splits<<" "<<v.states<<" "<<v.maxdepth<<" verified\n";
}
}

int main(int argc,char **argv) {
#ifdef TRIMMED
    if(argc!=5 && argc!=7) {
        cerr<<"Expected tau nu r s [part parts].\n";
        return 1;
    }
    tau=number(argv[1]); nu=number(argv[2]); targetR=number(argv[3]);
    targetU=number(argv[4]); // Count the surviving S,T pairs, not deleted leaves.
    targetP=tau-nu-targetR;
    int part=argc==7?number(argv[5]):0, parts=argc==7?number(argv[6]):1;
    int c=2*nu-tau;
    if(n!=2*nu+targetR || nu<11 || tau<12 || tau>15 ||
       targetR<0 || targetR>3 || targetP<0 || targetP>3 ||
       targetU<0 || targetU>nu || targetU<13-c-targetR || targetU>2*c-12 ||
       (tau>nu && targetU>=c+targetR) || (tau==12 && targetU!=12) ||
       part<0 || part>=parts) return 1;
#else
    if(argc!=4 && argc!=6) {
        cerr<<"Expected tau nu r [part parts].\n";
        return 1;
    }
    tau=number(argv[1]); nu=number(argv[2]); targetR=number(argv[3]);
    targetU=n-2*nu-targetR;
    targetP=tau-nu-targetR;
    int part=argc==6?number(argv[4]):0, parts=argc==6?number(argv[5]):1;
    if(tau<12 || tau>n-14 || nu<11 || nu>tau || targetU<0 || targetU>7 ||
       targetP<0 || targetP>3 || targetR<0 || targetR>3 || part<0 || part>=parts) return 1;
#endif
    run(part,parts);
}
