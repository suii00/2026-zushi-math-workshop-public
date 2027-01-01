// Equal.md. The outside pairs and the four-cycle are from Quarter.md.
#include "interval.hpp"
#include <map>

namespace {
enum Type { A,B,Z,F,K,H,I,J,X,Y,V,types };
enum Rule { attach, closePair, extend };
constexpr int imp=-99;
struct Value {
    int8_t a[2][W];
    string name;
    Value() { for(auto& v:a) for(auto& x:v) x=imp; }
    bool le(const Value& b) const {
        for(int i=0;i<2;++i) for(int j=0;j<W;++j) if(a[i][j]>b.a[i][j]) return false;
        return true;
    }
    int gain() const {
        int best=imp;
        for(int i=0;i<W;i++) if(a[0][i]!=imp) {
            int g=a[0][i];
            for(char c:words[i]) g+=(c=='U')-(c=='C'||c=='L');
            best=max(best,g);
        }
        return best;
    }
};
struct Row;
struct Origin { const Row *left,*right; Rule kind; };
struct Row : Value {
    vector<Origin> origins;
    Count weight=1;
    void absorb(const Row &b) {
        assert(!origins.empty() && !b.origins.empty());
        add_count(weight,b.weight);
        origins.insert(origins.end(),b.origins.begin(),b.origins.end());
    }
};
Row leaf(char label,int score) {
    Row z;
    z.name=label;
    z.a[0][0]=z.a[0][3]=score;
    z.a[0][1]=z.a[1][1]=0;
    return z;
}

// Replay each external word on the square with both black vertices
// required empty. State is (occupation mask, position in the word).
Row square() {
    Row z;
    z.name="Q";
    for(int k=0;k<W;k++) {
        set<pair<int,size_t>> seen;
        vector<pair<int,size_t>> todo{{15,0}};
        while(!todo.empty()) {
            auto [p,i]=todo.back();
            todo.pop_back();
            if(!seen.emplace(p,i).second) continue;
            if(i==words[k].size()) {
                if(!(p&10)) z.a[0][k]=max<int>(z.a[0][k],(p&1)+((p>>2)&1));
            } else {
                char c=words[k][i];
                if(c==((p&1)?'D':'C')) todo.emplace_back(p^1,i+1);
                for(int v:{2,8}) if((p&1) && c==((p&v)?'U':'L'))
                    todo.emplace_back(p^1^v,i+1);
            }
            for(int u=0;u<4;u++) for(int step:{1,3}) {
                int pairbits=(1<<u)|(1<<((u+step)%4)), hole=1<<((u+2)%4);
                if((p&pairbits)==pairbits && !(p&hole)) todo.emplace_back(p^pairbits^hole,i);
            }
        }
    }
    return z;
}
Value combine(const Value &a,const Value &b,Rule kind) {
    Value z;
    for(auto [d,x,y]:single_rules) {
        auto add=[&](int k,int h,int v) {
            if(a.a[h][x]==imp || b.a[v][y]==imp) return;
            z.a[k][d]=max<int>(z.a[k][d],a.a[h][x]+b.a[v][y]);
        };
        if(kind==closePair) { add(0,1,0); add(0,0,1); }
        else { add(0,0,0); if(kind==extend) add(1,1,0); }
    }
    z.name=a.name+(kind==closePair?"[":"(")+b.name+(kind==closePair?"]":")");
    return z;
}

// Forget the choice of pairs and reorder children, retaining colors
// and the distinguished root of each square.
string canon(const string &s,size_t &i) {
    assert(i<s.size());
    string out(1,s[i++]);
    vector<string> children;
    while(i<s.size() && (s[i]=='(' || s[i]=='[')) {
        char delim=(s[i++]=='('?')':']');
        children.push_back(canon(s,i));
        assert(i<s.size() && s[i]==delim);
        ++i;
    }
    sort(children.begin(),children.end());
    for(auto &z:children) out+="("+z+")";
    return out;
}

using Test=function<bool(const Value &)>;
using Visit=function<void(const Value &)>;
Count history=0, total=0;
void refine(const Row &base,const Test &ok,const Visit &visit) {
    if(base.origins.empty()) { assert(base.name.size()==1); visit(base); return; }
    for(auto [a,b,k]:base.origins) {
        add_count(history);
        if(ok(combine(*a,*b,k))) continue;
        refine(*a,[&](auto &x){return ok(combine(x,*b,k));},[&](auto &x) {
            if(ok(combine(x,*b,k))) return;
            refine(*b,[&](auto &y){return ok(combine(x,y,k));},[&](auto &y) {
                Value z=combine(x,y,k);
                if(!ok(z)) visit(z);
            });
        });
    }
}

constexpr int n=24, maxU=4;
vector<Row> bucket[types][n+1][maxU+1];
struct Stats {
    Count tested=0, expressions=0, low=0, replay=0;
    map<string,string> representatives;
};
Stats stats[maxU+1];

void put(int k,int size,int u,Row z) {
    assert(0<=k && k<types && 0<size && size<=n && 0<=u && u<=maxU && u<=size);
    add_count(total);
    if(size==n && u%2==0 && (k==A||k==B||k==F)) {
        auto &s=stats[u];
        add_count(s.tested);
        add_count(s.expressions,z.weight);
        int goal=(n+u)/2-4;
        if(z.gain()<goal) {
            add_count(s.low);
            refine(z,[&](auto &a){return a.gain()>=goal;},[&](auto &a) {
                add_count(s.replay);
                size_t i=0;
                string code=canon(a.name,i);
                assert(i==a.name.size());
                s.representatives[code]=a.name;
            });
        }
    }
    if(size==n) return;
    auto &v=bucket[k][size][u];
    // The square has no binary origin, even when A also has composite
    // productions of the same size and unmatched count. Retain it separately.
    if(z.origins.empty()) { v.push_back(std::move(z)); return; }
    for(auto &a:v) if(!a.origins.empty() && a.le(z)) { a.absorb(z); return; }
    erase_if(v,[&](const Row &a) {
        if(a.origins.empty() || !z.le(a)) return false;
        z.absorb(a);
        return true;
    });
    v.push_back(std::move(z));
}
void join_all(int k,int size,int u,const Row& a,const Row& b,Rule rule) {
    Row z;
    static_cast<Value&>(z)=combine(a,b,rule);
    assert(b.weight && a.weight<=numeric_limits<Count>::max()/b.weight);
    z.weight=a.weight*b.weight;
    z.origins.push_back({&a,&b,rule});
    put(k,size,u,std::move(z));
}
void run() {
    build_rules();
    // These base rows and all rows at smaller sizes stay alive throughout.
    Row w=leaf('w',1),b=leaf('b',0),x=leaf('x',1);
    put(I,1,0,w); put(X,1,0,x); put(J,1,0,b);
    put(A,1,1,w);
    put(A,4,0,square());
    for(int size=2;size<=n;size++) for(int u=0;u<=maxU;u++) {
        auto close=[&](int k,const Row& a,int j) {
            for(auto &r:bucket[j][size-1][u]) join_all(k,size,u,a,r,closePair);
        };
        close(F,x,I); close(Z,b,I); close(K,b,V); close(B,b,V);
        close(H,w,J); close(A,w,X); close(A,w,Y);
        auto add=[&](int i,int j,int k,Rule mode) {
            for(int m=1;m<size;m++) for(int v=0;v<=u;v++)
                for(auto &l:bucket[i][m][v]) for(auto &r:bucket[j][size-m][u-v])
                    join_all(k,size,u,l,r,mode);
        };
        for(auto [l,r,k]:{Triple{A,Z,A},{Z,A,B},{Z,A,Z},{B,A,B},{B,B,B},
              {Z,B,Z},{Z,F,Z},{F,B,F},{B,F,B},{Z,B,K},{Z,F,K},{K,B,K},{K,F,K},
              {H,K,A},{Z,B,B},{Z,F,B}}) add(l,r,k,attach);
        for(auto [l,r,k]:{Triple{I,Z,I},{I,Z,V},{V,Z,V},{X,B,X},{J,B,J},
              {J,A,Y},{Y,A,Y},{Y,B,Y},{J,F,J},{Y,F,Y}}) add(l,r,k,extend);
    }
    cout<<"productions "<<total<<" opened "<<history<<"\n";
    for(int u:{0,2,4}) {
        auto &s=stats[u];
        interval::Stats t;
        for(auto &[code,name]:s.representatives) {
            interval::Graph g(name,(n+u)/2,t);
            g.verify();
        }
        assert(s.tested && s.tested<=s.expressions && s.replay>=s.representatives.size());
        cout<<u<<" "<<s.tested<<" "<<s.expressions<<" "<<s.low<<" "<<s.replay
            <<" "<<s.representatives.size()<<" "<<t.calls<<" "<<t.protected_splits
            <<" "<<t.endpoint_splits<<" "<<t.states<<" "<<t.maxdepth<<"\n";
    }
    cout<<"verified\n";
}
} // namespace
int main() { run(); }
