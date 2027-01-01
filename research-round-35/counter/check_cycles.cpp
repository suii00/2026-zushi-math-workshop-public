// Cycles.md. Open the odd cycles among the ordinary pairs and critical trees.
#include "interval.hpp"
#include <cstdlib>
#include <map>

namespace {
namespace direct {
using namespace interval;
struct Board {
    Adj g{},pairs{},inside{};
    Mask white=0, flex=0, oncycle=0, required=0;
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
        }
        while(idx<s.size()&&s[idx]!=')'){
            char r=s[idx++];assert(r>='0'&&r<='3');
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
    void verify(const string &s,int alpha,int count,Stats &stats){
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
        assert(found==count && matched);
        Graph test(g,pairs,white,flex,stats);
        assert(popcount(test.exposed)==count);
        test.verify();
    }
};
}

enum Kind { A,B,Z,F,K,H,I,J,X,Y,V,D,E,P,L,M,N,C,G,O,R,types };
enum Mode { pending, emptyRoot, complete, fullJ, modes };
enum Rule { attach, pairEdge, subdivided, closeCycle, blackEdge };
constexpr int imp=-50, n=interval::n, maxU=n==27?4:3, maxR=2;
static_assert(n==24 || n==27);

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
        int g=n/5-alpha;
        for(char c:words[w]) g+=(c=='U')-(c=='L'||c=='C');
        price.a[complete][w]=g;
        price.a[fullJ][w]=g+1;
    }
    return price;
}

// The same maximum of sums is used to join subtrees and to propagate a
// requirement from a parent to one child, holding its sibling fixed.
template<class Visit>
void transitions(Rule rule,Visit visit) {
    for(auto [q,x,y]:single_rules) {
        auto add=[&](int k,int i,int j,int bonus=0) { visit(k,q,i,x,j,y,bonus); };
        if(rule==pairEdge || rule==subdivided || rule==blackEdge) {
            if(rule!=blackEdge) {
                add(complete,emptyRoot,pending);
                add(complete,pending,emptyRoot);
            }
            if(rule!=pairEdge) {
                for(int i=0;i<=complete;i++) add(i,i,complete);
                add(fullJ,fullJ,fullJ);
            }
        } else for(int i=0;i<modes;i++) {
            add(i,i,complete);
            if(rule==closeCycle) add(i,i,fullJ,1);
        }
    }
}
Value combine(const Value &a,const Value &b,Rule rule) {
    Value c;
    transitions(rule,[&](int k,int q,int i,int x,int j,int y,int bonus) {
        int s=a.a[i][x],t=b.a[j][y];
        if(s==imp || t==imp) return;
        assert(0<=s+t+bonus && s+t+bonus<=n);
        c.a[k][q]=max<int>(c.a[k][q],s+t+bonus);
    });
    return c;
}
Value project(const Value &price,const Value &sibling,Rule rule,bool left) {
    Value out;
    transitions(rule,[&](int k,int q,int i,int x,int j,int y,int bonus) {
        int s=price.a[k][q], t=left?sibling.a[j][y]:sibling.a[i][x];
        if(s==imp || t==imp) return;
        auto &target=left?out.a[i][x]:out.a[j][y];
        assert(imp<s+t+bonus && s+t+bonus<=n);
        target=max<int>(target,s+t+bonus);
    });
    return out;
}

struct Row;
struct Origin { const Row *a,*b; Rule rule; };
struct Row : Value {
    int kind=-1;
    char name=0;
    bool active=false;
    Count weight=1;
    vector<Origin> origins;
    void absorb(const Row &b) {
        assert(!origins.empty() && !b.origins.empty() && kind==b.kind && active==b.active);
        add_count(weight,b.weight);
        origins.insert(origins.end(),b.origins.begin(),b.origins.end());
    }
};
Row leaf(char c) {
    Row z;
    z.name=c;
    z.a[pending][0]=z.a[pending][3]=(c=='w'||c=='i'||c=='x'||c=='u');
    z.a[pending][1]=z.a[emptyRoot][1]=0;
    if(c=='j') z.a[complete][1]=z.a[fullJ][0]=z.a[fullJ][3]=0;
    if(c=='i') z.a[fullJ][1]=0;
    if(c=='u') {
        z.a[complete][0]=z.a[complete][3]=1;
        z.a[complete][1]=0;
    }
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

struct Node {
    const Row *row;
    Node *a=nullptr,*b=nullptr;
    Rule rule=attach;
    Node *next(bool active) {
        if(!a) return (active?row->active:!row->origins.empty())?this:nullptr;
        Node *v=a->next(active);
        return v?v:b->next(active);
    }
    string expression() const {
        if(!a) { assert(row->name); return string(1,row->name); }
        assert(rule!=blackEdge);
        return a->expression()+"0123"[rule]+b->expression()+")";
    }
    Value basic() const {
        if(!a) return *row;
        return combine(a->basic(),b->basic(),rule);
    }
    Value context(Node *v,const Value &price) const {
        if(this==v) return price;
        assert(a && b);
        if(a->next(true)) return a->context(v,project(price,b->basic(),rule,true));
        return b->context(v,project(price,a->basic(),rule,false));
    }
    const Node *atom() const {
        const Node *v=this;
        while(v->a && v->rule==subdivided) v=v->a;
        assert(v->row->kind==D || v->row->kind==P);
        return v;
    }
    Value rotated() const;
    Value evaluate() const {
        if(!a) return *row;
        if(row->kind==E || row->kind==M || row->kind==N) return rotated();
        return combine(a->evaluate(),b->evaluate(),rule);
    }
};

// Recover the ordered list of vertices, together with the position at
// which the cycle is attached to its parent (or the overall root).
Value Node::rotated() const {
    const Node *atRoot=atom();
    vector<const Node*> path{atRoot};
    int start=0;
    for(auto r=this;r!=atRoot;r=r->a) {
        auto child=r->b;
        while(true) {
            auto d=child->atom();
            path.push_back(d);
            if(d==child) break;
            assert(child->a==d);
            child=child->b;
        }
        if(r->a!=atRoot) {
            reverse(path.begin(),path.end());
            start=int(path.size())-1;
        }
    }
    int len=int(path.size());
    assert(len>=3 && len%2==1 && len<=n);
    vector<Value> data;
    for(int i=0;i<len;i++) {
        assert(path[i]->row->kind==(i%2?P:D));
        data.push_back(path[i]->evaluate());
    }
    Value out;
    // Omit j -- (j+1 mod len). Neither end of the black edge can use
    // the other as its white partner.
    for(int j=0;j<len;j++) {
        auto val=data[start];
        auto link=[](int i,int k,const Value &a,const Value &b) {
            return combine(a,b,abs(i-k)==1?subdivided:blackEdge);
        };
        for(int sign:{-1,1}) {
            int i=(j+len+(sign<0))%len;
            if(i==start) continue;
            Value sub=data[i];
            while(true) {
                int k=(i-sign+len)%len;
                if(k==start) { val=link(k,i,val,sub); break; }
                sub=link(k,i,data[k],sub);
                i=k;
            }
        }
        for(int t:{complete,fullJ}) for(int w=0;w<W;w++)
            out.a[t][w]=max(out.a[t][w],val.a[t][w]);
    }
    return out;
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
    Count roots=0, expressions=0, low=0, tried=0, shortfall=0, raw=0;
    map<string,string> reps;
};
Stats stats[maxU+1][maxR+1];
Count opened=0, detail=0, total=0;

void refine(Node &root,const Value &goal,Stats &s,bool active=true) {
    Node *p=active?root.next(true):nullptr;
    if(!p) {
        if(active) add_count(s.tried);
        if(root.evaluate().enough(goal)) return;
        if(active) { add_count(s.shortfall); active=false; }
        p=root.next(false);
        if(!p) {
            add_count(s.raw);
            string expr=root.expression();
            size_t i=0;
            string key=canon(expr,i);
            assert(i==expr.size());
            s.reps.emplace(key,expr);
            return;
        }
    }
    // A still-open cycle omits its black edge. Before expanding the next
    // row, compute the exact requirement under that restriction.
    Value price;
    if(active) price=root.context(p,goal);
    assert(!p->row->origins.empty());
    for(auto [a,b,rule]:p->row->origins) {
        add_count(active?opened:detail);
        if(active && combine(*a,*b,rule).enough(price)) continue;
        Node l{a},r{b};
        p->a=&l;
        p->b=&r;
        p->rule=rule;
        refine(root,goal,s,active);
        p->a=p->b=nullptr;
    }
}

vector<Row> rows[types][n+1][maxU+1][maxR+1];
bool fits(int k,int u,int r) {
    int trees=u+(k>=C), cycles=r+(k>=D && k<=N);
    return cycles<=maxR && trees<=maxU && cycles+trees<=(n==27?5:4);
}
bool wanted(int u,int r) {
    if(n==27) return (r==1 && (u==2 || u==4)) || (r==2 && u==3);
    return (r==1 && (u==1 || u==3)) || (r==2 && u==2);
}
// With 27 vertices, reserve at least one vertex for each missing
// critical tree, three for each odd cycle, and the unfinished neighbours.
bool viable(int kind,int size,int u,int r) {
    if(n!=27) return true;
    int trees=u+(kind>=C), cycles=r+(kind>=D && kind<=N);
    int rest=0;
    if(kind==P || kind==D || kind==G) rest+=2;
    if(kind==L || kind==O || (kind>=I && kind<=V)) ++rest;
    for(auto [a,b]:{pair{2,1},pair{4,1},pair{3,2}})
        if(trees<=a && cycles<=b && rest+size+a-trees+3*(b-cycles)<=n) return true;
    return false;
}
void put(int k,int size,int u,int r,Row z) {
    assert(k>=0 && k<types && size>0 && size<=n && u>=0 && r>=0 && fits(k,u,r));
    add_count(total);
    z.kind=k;
    z.active=r || k==E || k==N || k==L || k==M;
    if(size==n) {
        if(k!=A && k!=B && k!=F && k!=E && k!=N && k!=M && k!=C && k!=R) return;
        int trees=u+(k>=C), cycles=r+(k>=D && k<=N);
        if(!wanted(trees,cycles)) return;
        auto &s=stats[trees][cycles];
        add_count(s.roots);
        add_count(s.expressions,z.weight);
        auto goal=required((n+trees-cycles)/2);
        if(!z.enough(goal)) {
            add_count(s.low);
            Node root{&z};
            refine(root,goal,s);
        }
        return;
    }
    auto &v=rows[k][size][u][r];
    // Keep atoms separate, including Q when a four-vertex expression
    // belongs to the same bucket.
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
void generate(int k,int size,int u,int r,const Row &a,const Row &b,Rule rule) {
    Row z;
    static_cast<Value&>(z)=combine(a,b,rule);
    assert(b.weight && a.weight<=numeric_limits<Count>::max()/b.weight);
    z.weight=a.weight*b.weight;
    z.origins.push_back({&a,&b,rule});
    put(k,size,u,r,std::move(z));
}

void run() {
    build_rules();
    Row w=leaf('w'), b=leaf('b'), x=leaf('x');
    put(I,1,0,0,w); put(X,1,0,0,x); put(J,1,0,0,b);
    put(C,1,0,0,leaf('u')); put(G,1,0,0,leaf('g'));
    put(A,4,0,0,square());
    put(D,1,0,0,leaf('j')); put(P,1,0,0,leaf('i'));
    // Every pointer saved as an origin refers to an atom above or to a
    // smaller size, whose buckets will never be modified again.
    for(int size=2;size<=n;size++) for(int r=0;r<=maxR;r++) {
        for(int u=0;u<=maxU;u++) {
            if(u+r>(n==27?5:4)) continue;
            auto close=[&](int k,const Row &a,int j) {
                if(!viable(k,size,u,r)) return;
                for(auto &b:rows[j][size-1][u][r]) generate(k,size,u,r,a,b,pairEdge);
            };
            close(F,x,I); close(Z,b,I); close(K,b,V); close(B,b,V);
            close(H,w,J); close(A,w,X); close(A,w,Y);
            auto add=[&](int i,int j,int k,Rule mode=attach,int closeU=0) {
                int rem=r-(mode==closeCycle);
                if(rem<0 || !fits(k,u,r) || !viable(k,size,u,r)) return;
                for(int m=1;m<size;m++) for(int v=0;v<=u-closeU;v++) for(int h=0;h<=rem;h++)
                    for(auto &a:rows[i][m][v][h]) for(auto &b:rows[j][size-m][u-v-closeU][rem-h])
                        generate(k,size,u,r,a,b,mode);
            };
            // Ordinary matched pairs, including the cut even cycles.
            for(auto [l,q,k]:{Triple{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
                 {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
                 {H,K,A},{I,Z,I},{I,Z,V},{V,Z,V},{X,B,X},{J,B,J},
                 {J,A,Y},{Y,A,Y},{Y,B,Y},{J,F,J},{Y,F,Y}}) add(l,q,k);
            // An odd cycle, with its unique black edge still omitted.
            for(int h:{D,E}) {
                add(h,L,h==D?E:N,subdivided);
                add(P,h,L,subdivided);
                add(L,h,M,subdivided);
            }
            for(int a:{A,B,F}) add(D,a,D);
            add(P,Z,P);
            for(int e:{E,N}) {
                for(int h:{D,P,A,B,F,K,I,J,X,Y,V,Z}) add(h,e,h,closeCycle);
                add(Z,e,K,closeCycle);
                add(I,e,V,closeCycle);
            }
            for(int h:{D,B,Z,Y}) add(h,M,h,closeCycle);
            add(Z,M,B,closeCycle);
            add(J,M,Y,closeCycle);
            // Trees having one more white than black.
            add(C,O,C,subdivided);
            add(G,C,O,subdivided);
            add(O,C,R,subdivided);
            add(G,C,G,attach,1);
            for(int h:{A,B,F,K,I,J,X,Y,V,Z,D,P,G,C}) add(h,R,h,attach,1);
            add(I,R,V,attach,1);
            add(Z,R,K,attach,1);
            for(int h:{A,B,F}) add(G,h,G);
            for(int h:{E,N,M}) add(G,h,G,closeCycle);
        }
    }
    cout<<"generated "<<total<<" opened "<<opened<<" detail "<<detail<<"\n";
    for(auto [u,r]:{pair{1,1},pair{3,1},pair{2,2},pair{2,1},pair{4,1},pair{3,2}}) if(wanted(u,r)) {
        auto &s=stats[u][r];
        assert(s.roots);
        interval::Stats v;
        for(auto &[key,expr]:s.reps) direct::Board{}.verify(expr,(n+u-r)/2,r,v);
        cout<<u<<" "<<r<<" "<<s.roots<<" "<<s.expressions<<" "<<s.low<<" "<<s.tried
            <<" "<<s.shortfall<<" "<<s.raw<<" "<<s.reps.size()<<" "<<v.calls
            <<" "<<v.protected_splits<<" "<<v.endpoint_splits<<" "<<v.states<<" "<<v.maxdepth<<"\n";
    }
    cout<<"verified\n";
}
}
int main() { run(); }
