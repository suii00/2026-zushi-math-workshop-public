// One subdivision tree with a chord, and two joined by a black pair.
// The output contains all expressions which require direct verification.
#include "../../research-round-35/counter/words.hpp"

namespace {
constexpr int limit=23, maxP=9, maxC=1;
enum Rule { attach, pairEdge, subdivided, closeTree, bridge };
enum Kind { B, WP, S, T, J, X, Y, Z, H, P, U, V, countKinds };
enum Mode { pending, emptyRoot, complete, fullJ, modes };
constexpr int imp=-50;
struct Value {
    int8_t a[modes][W];
    string name;
    Value() { for(auto &v:a) for(auto &e:v) e=imp; }
    bool le(const Value &b) const {
        for(int i=0;i<modes;i++) for(int j=0;j<W;j++) if(a[i][j]>b.a[i][j]) return false;
        return true;
    }
    int gain() const {
        int g=imp;
        for(int w:{1,2,7}) for(int i:{complete,fullJ}) if(a[i][w]!=imp)
            g=max(g,a[i][w]+(w==2)+(i==fullJ));
        return g;
    }
};
Value combine(const Value &a,const Value &b,Rule rule) {
    Value c;
    for(auto [q,x,y]:single_rules) {
        auto add=[&](int k,int i,int j,int bonus=0) {
            int s=a.a[i][x],t=b.a[j][y];
            if(s==imp || t==imp) return;
            assert(-4<=s+t+bonus && s+t+bonus<=limit);
            c.a[k][q]=max<int>(c.a[k][q],s+t+bonus);
        };
        if(rule==pairEdge || rule==subdivided) {
            add(complete,emptyRoot,pending);
            add(complete,pending,emptyRoot);
            if(rule==subdivided) {
                for(int i=0;i<=complete;i++) add(i,i,complete);
                add(fullJ,fullJ,fullJ);
            }
        } else for(int i=0;i<modes;i++) {
            if(rule!=bridge || i!=fullJ) add(i,i,complete);
            if(rule==closeTree) add(i,i,fullJ,1);
        }
    }
    if(!a.name.empty() && !b.name.empty()) c.name=a.name+"01234"[rule]+b.name+")";
    return c;
}

struct Source {
    uint32_t first,second;
    Source(uint32_t x,uint32_t y,Rule kind):first((x<<3)|uint32_t(kind)),second(y) {
        assert((first>>3)==x && (first&7)==uint32_t(kind));
    }
};
struct Row : Value {
    uint32_t id=0;
    Count weight=1;
    vector<Source> sources;
    void absorb(const Row& other) {
        add_count(weight,other.weight);
        sources.insert(sources.end(),other.sources.begin(),other.sources.end());
    }
};
using Test=function<bool(const Value&)>;
using Visit=function<void(const Value&)>;
struct Statistics { Count roots=0, expressions=0, low=0, unresolved=0, replays=0; };
struct Search {
    static constexpr int n=limit, trees=1, first=3, last=9, goal=5;
    vector<const Row*> by_id;
    vector<Row> data[countKinds][limit+1][maxP+1][maxC+1][2];
    Statistics results[maxP+1]{};
    Count total=0,history=0;
    // If the weaker bound fails, open the stored productions, one input
    // at a time. Each test is monotone with respect to the table entries.
    void refine(const Row &base,const Test &ok,const Visit &visit) {
        if(base.sources.empty()) { assert(base.name.size()==1); visit(base); return; }
        for(auto source:base.sources) {
            auto a=by_id.at(source.first>>3), b=by_id.at(source.second);
            Rule k=Rule(source.first&7);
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
    void put(Kind k,int size,int p,int r,int b,Row z) {
        assert(0<=p && p<=last && 0<size && size<=n && r>=0 && r<=trees && b>=0 && b<=1);
        // An open ordinary component must still become a chord tree
        // or meet the special edge. If both are gone, it cannot finish.
        if(k>=J && k<P && r==trees && b) return;
        add_count(total);
        bool root=k==S || k==T || k==H || k==Z || k==P || k==V;
        if(size==n && p>=first && root && b && r+(k==H||k==Z)==trees) {
            auto &s=results[p];
            add_count(s.roots);
            add_count(s.expressions,z.weight);
            if(z.gain()<goal) {
                add_count(s.low);
                add_count(s.unresolved,z.weight);
                refine(z,[&](auto &v){return v.gain()>=goal;},[&](auto &v) {
                    assert(v.name.size()==size_t(3*n-2));
                    add_count(s.replays);
                    cout<<p<<" "<<v.name<<"\n";
                });
            }
        }
        if(size==n) return;
        auto &v=data[k][size][p][r][b];
        for(auto &a:v) if(a.le(z)) { a.absorb(z); return; }
        erase_if(v,[&](const Row &a) {
            if(!z.le(a)) return false;
            z.absorb(a);
            return true;
        });
        v.push_back(std::move(z));
    }
    void run() {
        for(Kind k:{B,WP,J,X}) {
            Row a;
            a.name=string(1,"bwstjxYZh"[k]);
            a.a[pending][0]=a.a[pending][3]=(k==WP||k==X);
            a.a[pending][1]=a.a[emptyRoot][1]=0;
            if(k==J) {
                a.a[complete][1]=a.a[fullJ][0]=a.a[fullJ][3]=0;
                a.a[complete][0]=a.a[complete][3]=-1;
            }
            if(k==X) a.a[fullJ][1]=0;
            put(k,1,0,0,0,std::move(a));
        }
        for(int size=2;size<=n;size++) {
            // Row addresses become stable when this size is finished.
            for(auto& kind:data) for(auto& group:kind[size-1])
                for(auto& closed:group) for(auto& rows:closed) for(auto& row:rows) {
                    assert(by_id.size()<(1u<<29));
                    row.id=uint32_t(by_id.size());
                    by_id.push_back(&row);
                }
            if(size>=15) cerr<<"finished "<<size-1<<" "<<total<<endl;
            auto join=[&](Kind out,Kind left,Kind right,Rule rule) {
                int addP=rule==pairEdge, addR=rule==closeTree, addB=rule==bridge;
                for(int l=1;l<size;l++) {
                    if(rule==pairEdge && l!=1) continue;
                    for(int i=0;i<=last;i++) for(int a=0;a<=trees;a++) for(int x=0;x<=1-addB;x++) {
                        auto &u=data[left][l][i][a][x];
                        if(u.empty()) continue;
                        for(int j=0;j<=last-i-addP;j++) for(int b=0;b<=trees-a-addR;b++)
                            for(int y=0;y<=1-x-addB;y++) {
                                auto &v=data[right][size-l][j][b][y];
                                for(auto &m:u) for(auto &t:v) {
                                    Row z;
                                    static_cast<Value&>(z)=combine(m,t,rule);
                                    z.name.clear();
                                    z.sources.emplace_back(m.id,t.id,rule);
                                    assert(t.weight && m.weight<=numeric_limits<Count>::max()/t.weight);
                                    z.weight=m.weight*t.weight;
                                    put(out,size,i+j+addP,a+b+addR,x+y+addB,std::move(z));
                                }
                            }
                    }
                }
            };
            join(S,B,WP,pairEdge);
            join(T,WP,B,pairEdge);
            for(Kind a:{J,H}) {
                join(Y,X,a,subdivided);
                join(Z,Y,a,subdivided);
                join(H,a,Y,subdivided);
                join(V,U,a,subdivided);
                join(P,a,U,subdivided);
                for(Kind b:{J,H}) join(P,a,b,bridge);
            }
            join(U,X,P,subdivided);
            for(Kind k:{B,WP,S,T,J,H,X}) {
                join(k,k,S,attach);
                if(k==B||k==S) join(k,k,T,attach);
                if(k==B||k==S||k>=J) {
                    for(Kind f:{H,Z}) if(k!=X || f!=Z) join(k,k,f,closeTree);
                    for(Kind f:{P,V}) if(k!=X || f!=V) join(k,k,f,attach);
                }
            }
        }
        cout<<"pair "<<n<<" "<<trees<<" "<<goal<<" "<<total<<" "<<history<<endl;
        for(int h=first;h<=last;h++) {
            auto s=results[h];
            assert(s.roots>0 && s.expressions>=s.roots && s.low<=s.roots);
            cout<<h<<" "<<s.roots<<" "<<s.expressions<<" "<<s.low<<" "<<s.unresolved<<" "<<s.replays<<endl;
        }
    }
};
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    build_rules();
    string arg=argv[1];
    if(arg=="23") Search().run();
    else return 2;
}
