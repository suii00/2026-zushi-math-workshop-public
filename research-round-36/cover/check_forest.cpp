// Score tables for the subdivision forest of LowMatching.md, extended
// to three trees. Store one compact index pair per production.
#include "../../research-round-35/counter/words.hpp"

namespace {
constexpr int limit=25, maxP=9, maxC=3;
enum Rule { attach, pairEdge, subdivided, closeTree };
enum Kind { B, WP, S, T, J, X, Y, Z, H, countKinds };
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
            assert(0<=s+t+bonus && s+t+bonus<=limit);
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
            add(i,i,complete);
            if(rule==closeTree) add(i,i,fullJ,1);
        }
    }

    if(!a.name.empty() && !b.name.empty()) c.name=a.name+"0123"[rule]+b.name+")";
    return c;
}

struct Source {
    uint32_t first,second;
    Source(uint32_t x,uint32_t y,Rule kind):first((x<<2)|uint32_t(kind)),second(y) {
        assert((first>>2)==x && (first&3)==uint32_t(kind));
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
struct Check {
    int n, trees, first, last, goal;
    vector<const Row*> by_id;
    vector<Row> bucket[countKinds][limit+1][maxP+1][maxC+1];
    Statistics stats[maxP+1]{};
    Count total=0, history=0;
    Check(int size,int components,int lo,int hi,int target):
        n(size),trees(components),first(lo),last(hi),goal(target) {
        assert(0<size && size<=limit && trees>0 && trees<=maxC);
        assert(0<=lo && lo<=hi && hi<=maxP);
    }
    // If the weaker bound fails, open the stored productions, one input
    // at a time. Each test is monotone with respect to the table entries.
    void refine(const Row &base,const Test &ok,const Visit &visit) {
        if(base.sources.empty()) { assert(base.name.size()==1); visit(base); return; }
        for(auto source:base.sources) {
            auto a=by_id.at(source.first>>2), b=by_id.at(source.second);
            Rule k=Rule(source.first&3);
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
    void put(Kind k,int size,int p,int r,Row z) {
        assert(0<=p && p<=last && 0<size && size<=n && r>=0 && r<=trees);
        if(k>=J && r==trees) return;
        add_count(total);
        if(size==n && p>=first && ((r==trees && (k==S||k==T)) ||
            (r==trees-1 && (k==H||k==Z)))) {
            auto &s=stats[p];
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
        auto &v=bucket[k][size][p][r];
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
            if(k==J) a.a[complete][1]=a.a[fullJ][0]=a.a[fullJ][3]=0;
            if(k==X) a.a[fullJ][1]=0;

            put(k,1,0,0,std::move(a));
        }
        for(int size=2;size<=n;size++) {
            // All buckets at size-1 have just been finalized.
            for(auto& kind:bucket) for(auto& group:kind[size-1]) for(auto& rows:group)
                for(auto& row:rows) {
                    assert(by_id.size()<(1u<<30));
                    row.id=uint32_t(by_id.size());
                    by_id.push_back(&row);
                }
            if(size>=18) cerr<<"finished "<<size-1<<" "<<total<<endl;
            auto join_all=[&](Kind out,Kind left,Kind right,Rule rule) {
                for(int l=1;l<size;l++) {
                    if(rule==pairEdge && l!=1) continue;
                    for(int i=0;i<=last;i++) for(int a=0;a<=trees;a++) {
                        auto &u=bucket[left][l][i][a];
                        if(u.empty()) continue;
                        for(int j=0;j<=last-i-(rule==pairEdge);j++)
                            for(int b=0;b<=trees-a-(rule==closeTree);b++) {
                                auto &v=bucket[right][size-l][j][b];
                                for(auto &x:u) for(auto &y:v) {
                                    Row z;
                                    static_cast<Value&>(z)=combine(x,y,rule);
                                    z.name.clear();
                                    z.sources.emplace_back(x.id,y.id,rule);
                                    assert(y.weight && x.weight<=numeric_limits<Count>::max()/y.weight);
                                    z.weight=x.weight*y.weight;

                                    put(out,size,i+j+(rule==pairEdge),a+b+(rule==closeTree),std::move(z));
                                }
                            }
                    }
                }
            };
            join_all(S,B,WP,pairEdge);
            join_all(T,WP,B,pairEdge);
            for(Kind a:{J,H}) {
                join_all(Y,X,a,subdivided);
                join_all(Z,Y,a,subdivided);
                join_all(H,a,Y,subdivided);
            }
            for(Kind k:{B,WP,S,T,J,H,X}) {
                join_all(k,k,S,attach);
                if(k==B||k==S) join_all(k,k,T,attach);
                if(k==B||k==S||k>=J) for(Kind f:{H,Z})
                    if(k!=X || f!=Z) join_all(k,k,f,closeTree);
            }
        }
        cout<<"forest "<<n<<" "<<trees<<" "<<goal<<" "<<total<<" "<<history<<endl;
        for(int i=first;i<=last;i++) {
            auto s=stats[i];
            assert(s.roots>0 && s.expressions>=s.roots && s.low<=s.roots);
            cout<<i<<" "<<s.roots<<" "<<s.expressions<<" "<<s.low<<" "<<s.unresolved<<" "<<s.replays<<endl;
        }
    }
};
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    build_rules();
    string arg=argv[1];
    if(arg=="24") Check(24,2,2,9,6).run();
    else if(arg=="25") Check(25,3,2,8,6).run();
    else if(arg=="20") Check(20,2,2,7,5).run();
    else return 2;
}
