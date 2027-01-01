// A pair (white, residual) guarantees white + R(residual + d) against
// every possible continuation d. R(h) = [h>0] + [h>=6].
#include "../../research-round-35/counter/words.hpp"
#include <map>

namespace {
constexpr int pairs_limit = 6, vertices_limit = 15;
constexpr int threshold = 6, states = 64;
using Code = uint8_t;
using Profile = array<int,threshold+1>;
using Pegs = pair<int,int>;
using Options = vector<Pegs>;
array<Profile,states> profiles;
Code product_table[states][states]{}, union_table[states][states]{};
bool weaker[states][states]{};
map<Profile,Code> index_by_profile;

int reward(int b) { return (b>0)+(b>=threshold); }
Profile single(int a,int b) {
    Profile result;
    for(int d=0;d<=threshold;++d) result[d]=a+reward(b+d);
    return result;
}
int yield_at(Code x,int d) { return profiles[x][d]; }
Code encode(int a,int b) { return index_by_profile.at(single(a,b)); }
Profile best(Profile x,const Profile& y) {
    for(int d=0;d<=threshold;++d) x[d]=max(x[d],y[d]);
    return x;
}
void build_profiles() {
    profiles[0].fill(-100);
    vector<Options> options(1);
    index_by_profile[profiles[0]]=0;
    for(int a=0;a<=pairs_limit;++a) {
        size_t previous=options.size();
        for(size_t i=0;i<previous;i++) for(int b=0;b<=threshold;b++) {
            Profile f=best(profiles[i],single(a,b));
            if(index_by_profile.contains(f)) continue;
            size_t id=options.size();
            assert(id<states);
            index_by_profile[f]=id;
            profiles[id]=f;
            Options next=options[i];
            next.emplace_back(a,b);
            options.push_back(std::move(next));
        }
    }
    for(size_t i=0;i<options.size();++i) for(size_t j=0;j<options.size();++j) {
        Code k=index_by_profile.at(best(profiles[i],profiles[j]));
        union_table[i][j]=k;
        weaker[i][j]=(size_t(k)==j);
        if(!i || !j || profiles[i].back()+profiles[j].back()-2*reward(threshold)>pairs_limit) continue;
        Profile result=profiles[0];
        for(auto [a,b]:options[i]) for(auto [u,v]:options[j])
            result=best(result,single(a+u,b+v));
        product_table[i][j]=index_by_profile.at(result);
    }
    cout<<"profiles "<<options.size()-1<<endl;
}
enum Type { B, WP, S, T, L, H, kinds };
struct Row {
    Code data[2][W]{};
    Count expressions=1;
    bool le(const Row& y) const {
        for(int v=0;v<2;++v) for(int i=0;i<W;++i)
            if(!weaker[data[v][i]][y.data[v][i]]) return false;
        return true;
    }
};
enum Bond { pair_edge, internal_edge, attach };
struct Test { int p, r, target; };
constexpr Test tests[] = {
    {4,15,4},                                   // tau=14, r=1
    {4,14,4}, {5,12,4}, {6,10,4},               // tau=13, r=0
    {5,13,5}, {6,11,5}                          // tau=13, r=1
};
struct Result {
    int minimum=100;
    Count roots=0, expressions=0;
};
vector<Row> bucket[kinds][pairs_limit+1][vertices_limit+1];
Count outputs=0;
Result results[size(tests)][3];

void put(Type k,int p,int r,const Row& row,int count) {
    assert(k<kinds && 0<=p && p<=pairs_limit && 0<=r && r<=vertices_limit);
    add_count(outputs);
    if(k==S || k==T || k==H) for(int i=0;i<count;i++) {
        auto test=tests[i];
        if(test.p!=p || test.r!=r) continue;
        const auto& x=row.data[k==H];
        int best=max({yield_at(x[1],0),yield_at(x[2],0)+1,yield_at(x[7],0)});
        auto& a=results[i][k==S ? 0 : k==T ? 1 : 2];
        add_count(a.roots);
        add_count(a.expressions,row.expressions);
        assert(best>=test.target);
        a.minimum=min(a.minimum,best);
    }
    auto& rows=bucket[k][p][r];
    for(auto& a:rows) if(a.le(row)) {
        add_count(a.expressions,row.expressions);
        return;
    }
    Row retained=row;
    erase_if(rows,[&](const Row& a){
        if(!row.le(a)) return false;
        add_count(retained.expressions,a.expressions);
        return true;
    });
    rows.push_back(retained);
}
void run(int count) {
    assert(0<count && count<=int(size(tests)));
    for(Type k:{B,WP,L}) {
        Row a;
        a.data[0][0]=a.data[0][3]=encode(k==WP,k==L);
        a.data[0][1]=a.data[1][1]=encode(0,0);
        put(k,0,k==L,a,count);
    }
    auto pending=[](Type k){return k==B || k==WP;};
    for(int n=2;n<=23;n++) {
        for(Type k:{B,WP,S,T,L,H}) for(int p=0;p<=pairs_limit;++p) {
            int r=n-2*p-pending(k);
            if(r<0 || r>vertices_limit) continue;
            if(none_of(tests,tests+count,[&](Test t){return p+pending(k)<=t.p && r<=t.r;}))
                continue;
            auto merge=[&](Type left,Type right,Bond rule) {
                int u=p-(rule==pair_edge);
                for(int i=0;i<=u;i++) for(int j=0;j<=r;j++) {
                    if(rule==pair_edge && (i||j)) continue;
                    auto& lhs=bucket[left][i][j];
                    auto& rhs=bucket[right][u-i][r-j];
                    if(lhs.empty() || rhs.empty()) continue;
                    int l=2*i+j+pending(left);
                    assert(l>0 && l<n && l+2*(u-i)+r-j+pending(right)==n);
                    for(auto& a:lhs) for(auto& b:rhs) {
                        Row z;
                        assert(a.expressions && b.expressions<=numeric_limits<Count>::max()/a.expressions);
                        z.expressions=a.expressions*b.expressions;
                        for(auto [d,x,y]:single_rules) {
                            auto add=[&](int out,int first,int second) {
                                Code h=a.data[first][x], t=b.data[second][y];
                                Code v=product_table[h][t];
                                assert(!h || !t || v);
                                auto& dest=z.data[out][d];
                                dest=union_table[dest][v];
                            };
                            if(rule==pair_edge) {
                                add(0,0,1); add(0,1,0);
                            } else if(rule==internal_edge) {
                                add(0,0,0); add(1,0,1); add(1,1,0);
                            } else {
                                add(0,0,right==H); add(1,1,right==H);
                            }
                        }
                        put(k,p,r,z,count);
                    }
                }
            };
            if(k==S) merge(B,WP,pair_edge);
            if(k==T) merge(WP,B,pair_edge);
            if(k==H) for(Type u:{L,H}) for(Type v:{L,H}) merge(u,v,internal_edge);
            merge(k,S,attach);
            if(k==B || k==S) for(Type v:{T,H}) merge(k,v,attach);
        }
        if(n%4==0 || n==23) cout<<"size "<<n<<" outputs "<<outputs<<endl;
    }
    for(int i=0;i<count;++i) {
        auto [p,r,target]=tests[i];
        cout<<p<<" "<<r<<" "<<target;
        for(auto a:results[i]) {
            assert(a.roots>0 && a.expressions>=a.roots);
            cout<<"  "<<a.roots<<" "<<a.minimum<<" "<<a.expressions;
        }
        cout<<endl;
    }
    cout<<"verified\n";
}
}

int main() {
    build_profiles();
    build_rules();
    run(int(size(tests)));
}
