// Surplus.md. Matching choices in H can now include the marked black vertices.
#include "interval.hpp"
#include <map>

namespace {
enum Kind { A,B,Z,F,K,H,I,J,X,Y,V,D,E,P,L,C,G,O,R,types };
enum Mode { pending, emptyRoot, complete, modes };
constexpr int imp=-80, n=interval::n, bound=n==27?5:4;
int singles; // Limit (0 or 1). The pairs contribute two marked vertices each.
int max_trees() { return n==26?4:bound-singles; }
int max_marked() { return n==26?2:4-singles; }

struct Value {
    int8_t a[modes][W];
    Value() { for(auto &v:a) for(auto &e:v) e=imp; }
    bool le(const Value &b) const {
        for(int i=0;i<modes;i++) for(int j=0;j<W;j++) if(a[i][j]>b.a[i][j]) return false;
        return true;
    }
    bool enough(const Value &p) const {
        for(int i=0;i<modes;i++) for(int j=0;j<W;j++)
            if(a[i][j]+p.a[i][j]>=0) return true;
        return false;
    }
};
Value required(int alpha) {
    Value p;
    for(int i=0;i<W;i++) {
        int g=n/5-alpha;
        for(char c:words[i]) g+=(c=='U')-(c=='L'||c=='C');
        p.a[complete][i]=g;
    }
    return p;
}

// Joining tables and passing a requirement down an edge both use the
// same allowed triples of word indices and root conditions.
template<class Visit>
void transitions(bool canMatch,Visit visit) {
    for(auto [q,x,y]:single_rules) {
        for(int i=0;i<modes;i++) visit(i,q,i,x,complete,y);
        if(canMatch) {
            visit(complete,q,emptyRoot,x,pending,y);
            visit(complete,q,pending,x,emptyRoot,y);
        }
    }
}
Value combine(const Value &a,const Value &b,bool canMatch) {
    Value z;
    transitions(canMatch,[&](int k,int q,int i,int x,int j,int y) {
        int g=a.a[i][x],h=b.a[j][y];
        if(g==imp || h==imp) return;
        assert(-n<=g+h && g+h<=n);
        z.a[k][q]=max<int>(z.a[k][q],g+h);
    });
    return z;
}
Value project(const Value &p,const Value &v,bool canMatch,bool left) {
    Value z;
    transitions(canMatch,[&](int k,int q,int i,int x,int j,int y) {
        int g=p.a[k][q],h=left?v.a[j][y]:v.a[i][x];
        if(g==imp || h==imp) return;
        auto &e=left?z.a[i][x]:z.a[j][y];
        assert(imp<g+h && g+h<=n);
        e=max<int>(e,g+h);
    });
    return z;
}

struct Row;
struct Origin { const Row *a,*b; bool canMatch; char mark; };
struct Row : Value {
    Count weight=1;
    char label=0;
    vector<Origin> origins;
    void absorb(const Row &other) {
        assert(!origins.empty() && !other.origins.empty());
        add_count(weight,other.weight);
        origins.insert(origins.end(),other.origins.begin(),other.origins.end());
    }
};
// w,b,x are the ordinary white, ordinary black (including marked), and
// exchangeable black in H. u,g are the corresponding white and black in T,S.
Row leaf(char c) {
    Row z;
    z.label=c;
    z.a[pending][0]=z.a[pending][3]=(c=='w'||c=='x'||c=='u');
    z.a[pending][1]=z.a[emptyRoot][1]=0;
    if(c=='u' || c=='b' || c=='x') {
        z.a[complete][1]=0;
        z.a[complete][0]=z.a[complete][3]=c=='u'?1:-1;
    }
    return z;
}
bool usable(char a,char b) {
    auto white=[](char c) { return c=='w' || c=='Q'; };
    auto black=[](char c) { return c=='b' || c=='x'; };
    return (white(a) && black(b)) || (black(a) && white(b)) ||
           (a=='u' && b=='g') || (a=='g' && b=='u');
}
// Each matching of the four-cycle can be used if both pairs have holes.
Row square() {
    Row t;
    t.label='Q';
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

// Only carry names for subexpressions that survive the required-score test.
using Visit=function<void(const Value &,const string &)>;
Count generated=0,opened=0;
void refine(const Row &z,const Value &p,const Visit &take) {
    if(z.origins.empty()) {
        assert(z.label);
        take(z,string(1,z.label));
        return;
    }
    for(auto [a,b,can,mark]:z.origins) {
        add_count(opened);
        if(combine(*a,*b,can).enough(p)) continue;
        auto left=project(p,*b,can,true);
        refine(*a,left,[&](const Value &x,const string &s) {
            auto right=project(p,x,can,false);
            if(b->enough(right)) return;
            refine(*b,right,[&](const Value &y,const string &t) {
                Value val=combine(x,y,can);
                assert(!val.enough(p));
                take(val,s+mark+t+")");
            });
        });
    }
}

// The interval proof only uses white, exchangeable, ordinary, and Q.
// Retain one actual matching for each rooted colored shape.
string canon(const string &s,size_t &i) {
    assert(i<s.size());
    char c=s[i++];
    string out(1,c=='u'?'w':c=='g'?'b':c);
    vector<string> children;
    while(i<s.size() && s[i]!=')') {
        ++i;
        children.push_back(canon(s,i));
        assert(i<s.size() && s[i]==')');
        ++i;
    }
    sort(children.begin(),children.end());
    for(auto &a:children) out+="("+a+")";
    return out;
}
namespace direct {
using namespace interval;
struct Board {
    Adj base{},pairs{},inside{};
    Mask white=0,flex=0,required=0;
    int pos=0;
    size_t idx=0;
    int parse(const string &s) {
        assert(pos<interval::n && idx<s.size());
        int i=pos++;
        char c=s[idx++];
        if(c=='Q') {
            assert(pos+3<=interval::n);
            pos+=3;
            white|=bit(i)|bit(i+2);
            for(int k=0;k<4;k++) edge(base,i+k,i+(k+1)%4);
            edge(pairs,i,i+1);
            edge(pairs,i+2,i+3);
        } else {
            assert(string("bwxug").find(c)!=string::npos);
            if(c=='w' || c=='u') white|=bit(i);
            if(c=='x') flex|=bit(i);
            if(c=='g') required|=bit(i);
        }
        while(idx<s.size() && s[idx]!=')') {
            char mark=s[idx++];
            assert(mark>='0' && mark<='2');
            int j=parse(s);
            assert(idx<s.size() && s[idx]==')');
            ++idx;
            edge(base,i,j);
            if(mark=='1') edge(pairs,i,j);
            if(mark=='2') edge(inside,i,j);
        }
        return i;
    }
    bool match(Mask todo) {
        if(!todo) return true;
        int i=at(todo);
        assert(!pairs[i]);
        for(Mask v=inside[i];v;v-=low(v)) {
            int j=at(v);
            assert(white&bit(j));
            if(pairs[j]) continue;
            edge(pairs,i,j);
            if(match(todo^bit(i))) return true;
            pairs[i]=pairs[j]=0;
        }
        return false;
    }
    void verify(const string &s,int alpha,int count,interval::Stats &stats) {
        parse(s);
        assert(idx==s.size() && pos==interval::n && popcount(white)==alpha);
        const bool found=match(required);
        assert(found);
        Graph test(base,pairs,white,flex,stats);
        assert(popcount(test.exposed)==count);
        test.verify();
    }
};
}

struct Stats {
    Count roots=0, expressions=0, low=0, raw=0;
    map<string,string> reps;
};
Stats stats[bound+1][bound+1];
vector<Row> rows[types][n+1][bound+1][bound+1];

// u counts closed critical trees. k counts closed marked vertices,
// with k mod 2 indicating the presence of a singleton.
int extra(int kind) {
    if(kind==D || kind==E) return 1;
    if(kind==P || kind==L) return 2;
    return 0;
}
bool fits(int kind,int u,int k) {
    return u+(kind>=C)<=max_trees() && k+extra(kind)<=max_marked();
}
bool wanted(int u,int k) {
    if(n==27) return k!=1 && k%2==singles && (u==k+1 || u==k+3);
    if(n==26) return u==k+2 && k<=2;
    if(singles) return u==3 && k==3;
    return (u==2 && k==2) || (u==4 && (k==2 || k==4));
}
// Reserve vertices for the missing trees, marked points, and the
// unfinished pair or subdivided edge in this partial expression.
bool viable(int kind,int size,int u,int k) {
    if(n!=27) return true;
    int trees=u+(kind>=C), marked=k+extra(kind);
    int left=n-size-2*(kind==G)-(kind==O)-(kind>=I && kind<=V);
    for(int j=marked;j<=max_marked();j++) for(int v:{j+1,j+3})
        if(wanted(v,j) && v<=max_trees() && v>=trees && v-trees+j-marked<=left) return true;
    return false;
}
bool admitted(int u,int k,const string &expr) {
    if(n!=27) return true;
    int s=count(expr.begin(),expr.end(),'g');
    int alpha=(n+u-k)/2, tau=n-alpha, t=(k+singles)/2, c=tau-2*t;
    return s>=13-c-singles && s<=2*c-12;
}
void put(int kind,int size,int u,int k,Row z) {
    assert(0<=kind && kind<types && 1<=size && size<=n && u>=0 && k>=0 && fits(kind,u,k));
    add_count(generated);
    if(size==n) {
        if(kind!=A && kind!=B && kind!=F && kind!=E && kind!=L && kind!=C && kind!=R) return;
        if(kind==E && (!singles || k%2)) return;
        u+=(kind>=C);
        k+=extra(kind);
        if(!wanted(u,k)) return;
        auto &s=stats[u][k];
        add_count(s.roots);
        add_count(s.expressions,z.weight);
        Value p=required((n+u-k)/2);
        if(!z.enough(p)) {
            add_count(s.low);
            refine(z,p,[&](const Value &,const string &expr) {
                if(!admitted(u,k,expr)) return;
                add_count(s.raw);
                size_t i=0;
                string key=canon(expr,i);
                assert(i==expr.size());
                s.reps.emplace(key,expr);
            });
        }
        return;
    }
    auto &v=rows[kind][size][u][k];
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
void generate(int kind,int size,int u,int k,const Row &a,const Row &b,char mark) {
    Row z;
    bool can=usable(a.label,b.label);
    static_cast<Value&>(z)=combine(a,b,can);
    z.label=a.label;
    assert(b.weight && a.weight<=numeric_limits<Count>::max()/b.weight);
    z.weight=a.weight*b.weight;
    z.origins.push_back({&a,&b,can,mark});
    put(kind,size,u,k,std::move(z));
}

void run() {
    build_rules();
    Row w=leaf('w'), b=leaf('b'), x=leaf('x');
    put(I,1,0,0,w); put(X,1,0,0,x); put(J,1,0,0,b);
    put(C,1,0,0,leaf('u')); put(G,1,0,0,leaf('g'));
    put(A,4,0,0,square());
    put(D,1,0,0,b);
    // Save only pointers to fixed atoms and rows of smaller sizes.
    for(int size=2;size<=n;size++) for(int k=0;k<=max_marked();k++) {
        for(int u=0;u<=max_trees();u++) {
            auto close=[&](int out,const Row &a,int j) {
                if(!viable(out,size,u,k)) return;
                for(auto &b:rows[j][size-1][u][k]) generate(out,size,u,k,a,b,'1');
            };
            close(F,x,I); close(Z,b,I); close(K,b,V); close(B,b,V);
            close(H,w,J); close(A,w,X); close(A,w,Y);
            auto add=[&](int i,int j,int out,int tree=0,int marked=0,char mark='0') {
                int rem=k-marked;
                if(rem<0 || !fits(out,u,k) || !viable(out,size,u,k)) return;
                for(int h=0;h<=rem;h++) {
                    if(h%2+(rem-h)%2+marked%2>singles) continue;
                    for(int m=1;m<size;m++) for(int v=0;v<=u-tree;v++)
                        for(auto &a:rows[i][m][v][h]) for(auto &b:rows[j][size-m][u-v-tree][rem-h])
                            generate(out,size,u,k,a,b,mark);
                }
            };
            // Ordinary matched pairs and cut alternating cycles.
            for(auto [l,q,out]:{Triple{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
                 {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
                 {H,K,A},{I,Z,I},{I,Z,V},{V,Z,V},{X,B,X},{J,B,J},
                 {J,A,Y},{Y,A,Y},{Y,B,Y},{J,F,J},{Y,F,Y}}) add(l,q,out);
            // Marked pairs and singletons. A marked group without a white
            // child must have a white parent in H.
            add(D,D,P); add(D,E,L); add(E,D,L); add(E,E,L);
            for(int h:{B,F}) { add(D,h,D); add(E,h,E); }
            add(D,A,E); add(E,A,E);
            for(int q:{E,L}) {
                int cost=extra(q);
                if(cost==1 && !singles) continue;
                for(int h:{B,F,K,X,J,Y,Z,G,D,E}) add(h,q,h,0,cost);
                add(Z,q,K,0,cost);
                for(int a:{q-1,q}) {
                    for(int h:{A,I,V}) add(h,a,h,0,cost);
                    add(I,a,V,0,cost);
                }
            }
            // Critical trees and edges between components.
            add(C,O,C,0,0,'2');
            add(G,C,O,0,0,'2');
            add(O,C,R,0,0,'2');
            add(G,C,G,1);
            for(int h:{A,B,F,K,I,J,X,Y,V,Z,D,E,G,C}) add(h,R,h,1);
            add(I,R,V,1); add(Z,R,K,1);
            for(int h:{A,B,F}) add(G,h,G);
        }
    }
    cout<<(n==26?"singleton-limit ":"singletons ")<<singles<<" generated "<<generated<<" opened "<<opened<<"\n";
    for(auto [u,k]:{pair{2,0},pair{3,1},pair{2,2},pair{4,2},pair{4,4},pair{3,3},
                    pair{1,0},pair{3,0},pair{3,2},pair{5,2},pair{5,4},
                    pair{4,3}}) if(wanted(u,k)) {
        auto &s=stats[u][k];
        assert(s.roots);
        interval::Stats v;
        for(auto &[key,expr]:s.reps) direct::Board{}.verify(expr,(n+u-k)/2,k,v);
        cout<<u<<" "<<k<<" "<<s.roots<<" "<<s.expressions<<" "<<s.low<<" "<<s.raw
            <<" "<<s.reps.size()<<" "<<v.calls<<" "<<v.protected_splits<<" "<<v.endpoint_splits
            <<" "<<v.states<<" "<<v.maxdepth<<"\n";
    }
    cout<<"verified\n";
}
}

int main(int argc,char **argv) {
    if(n==26) {
        if(argc!=1) return 1;
        singles=1;
        run();
        return 0;
    }
    if(argc!=2 || (string(argv[1])!="0" && string(argv[1])!="1")) {
        cerr<<"Expected the singleton count 0 or 1.\n";
        return 1;
    }
    singles=argv[1][0]-'0';
    run();
}
