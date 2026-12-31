// 問題13　黒い駒と独立な穴を一対一に結ぶ場合。
// C++20、外部入力なし。下界の再生と、全ての O を許した到達判定。
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using Mask = uint64_t;
Mask bit(int i) {return Mask(1)<<i;}
Mask low(Mask p) {return p&-p;}
int idx(Mask p) {return countr_zero(p);}

struct Board {
    int k, m=0, a=0, bound=0;
    Mask black, white, J=0, R=0;
    array<Mask,36> row{};
    vector<pair<Mask,Mask>> pairs;
    unordered_set<Mask> seen;
    explicit Board(int n): k(n), black(bit(k)-1), white(black<<k) {
        assert(n>=1 && n<=16);
        for(int i=0;i<n;++i) edge(i,n+i);
    }
    void edge(int u,int v) {
        assert(0<=u && u<2*k && 0<=v && v<2*k && u!=v);
        row[u]|=bit(v);
        row[v]|=bit(u);
    }
    bool independent(Mask p)const{
        for(Mask q=p;q;q-=low(q)) if(row[idx(q)]&p)return false;
        return true;
    }
    Mask stable(Mask p)const{
        if(!p)return 0;
        Mask u=low(p), rest=p^u;
        Mask one=u|stable(rest&~row[idx(u)]);
        if(!(rest&row[idx(u)]))return one;
        Mask two=stable(rest);
        return popcount(one)>=popcount(two)?one:two;
    }
    // 通常の最大マッチング。優先する点についての仮定は使わない。
    int match(Mask p)const{
        if(!p)return 0;
        Mask u=low(p), rest=p^u;
        int v=match(rest);
        for(Mask y=rest&row[idx(u)];y;y-=low(y)){
            v=max(v,1+match(rest^low(y)));
            if(v==popcount(p)/2)break;
        }
        return v;
    }
    // 最大独立集合の外の全点を覆う m 辺を再構成する。
    bool find(Mask p,int left) {
        if(popcount(p)<2*left)return false;
        if(!left){R=p;return !(p&~J);}
        if(!(p&~J))return false;
        Mask u=low(p&~J);
        for(Mask v=row[idx(u)]&p;v;v-=low(v)){
            if(!find(p^u^low(v),left-1))continue;
            pairs.emplace_back(u,low(v));
            return true;
        }
        return false;
    }
    void prepare() {
        J=stable(black); a=popcount(J); m=match(black);
        assert(independent(J) && find(black,m));
        assert(popcount(R)==k-2*m && !(R&~J));
        bound=max(m,a-m);
        assert(4*bound>=k);
        if(a+m==k)assert(3*bound>=k);
    }
    void jump(Mask& p,Mask x,Mask y,Mask z)const{
        assert(popcount(x|y|z)==3 && (p&x) && (p&y) && !(p&z));
        assert((row[idx(y)]&x) && (row[idx(y)]&z));
        p^=x|y|z;
    }
    int play(bool reverse)const{
        Mask p=black;
        for(auto [u,v]:pairs)jump(p,u,v,v<<k);
        assert((p&black)==R);
        int transfers=0;
        while(!independent(p)){
            assert(++transfers<=k);
            assert(!(p&black&~J) && !(p&(p<<k)));
            Mask y=p&white;
            while(y && !(row[idx(y)]&p))y-=low(y);
            assert(y);
            Mask w=low(y), x=low(row[idx(w)]&p);
            if(reverse && ((w>>k)&J))jump(p,x,w,w>>k);
            else jump(p,w,x,x<<k);
        }
        return popcount(p);
    }
    // 手証明の操作順序を指定しない。目標数以上なら最適値の決定は不要。
    bool reach(Mask p,int need) {
        if(!seen.insert(p).second)return false;
        for(Mask v=p;v;v-=low(v)){
            Mask q=row[idx(v)];
            if(!(q&p))continue;
            if(popcount(p)<=need)return false;
            for(Mask d=q&~p;d;d-=low(d))
                for(Mask r=q&p;r;r-=low(r))
                    if(reach(p^low(v)^low(d)^low(r),need))return true;
        }
        return popcount(p)>=need;
    }
    void test(){
        prepare();
        int first=play(false), second=play(true);
        assert(first>=m && second>=a-m);
        int least=k-a-match(black^J);
        pairs.clear();
        assert(least<=m && find(black,least));
        int third=play(true);
        assert(third>=a-least);
        int need=max(bound,(k+2)/3);
        if(max(first,second)<need || k<=4){
            if(!reach(black,need)){
                cerr<<"witness "<<k<<" "<<a<<" "<<m<<endl;
                for(int j=0;j<2*k;j++)cerr<<row[j]<<' ';
                cerr<<endl;
                abort();
            }
        }
    }
};
void exact(){
    for(int k=1;k<=4;k++){
        vector<pair<int,int>> free_edges;
        for(int v=0;v<k;v++)for(int w=v+1;w<2*k;w++)
            if(w!=k+v)free_edges.emplace_back(v,w);
        uint64_t count=bit(int(free_edges.size())), visited=0;
        for(Mask edges=0;edges<count;edges++){
            Board g(k);
            for(Mask p=edges;p;p-=low(p)){
                auto [x,y]=free_edges[idx(p)];g.edge(x,y);
            }
            g.test();
            visited+=g.seen.size();
        }
        cout<<"all "<<k<<' '<<count<<' '<<visited<<endl;
    }
}
void samples(){
    mt19937 rng(38431);
    for(int k: {7,10,13,16}){
        int strict=0;
        uint64_t visited=0, calls=0;
        for(int i=0;i<2000;i++){
            Board g(k);
            int t=(k-1)/3;
            if(i%3==0){
                for(int x=0;x<3*t;x+=3){
                    g.edge(x,x+1);g.edge(x,x+2);g.edge(x+1,x+2);
                }
            }else if(i%3==1){
                for(int u=0;u<2*t+1;u++)for(int v=0;v<u;v++)g.edge(u,v);
            }else{
                for(int x=0;x<t;x++)g.edge(2*x,2*x+1);
                for(int u=0;u<2*t;u++)
                    for(int v=0;v<u;v++)if(rng()%3==0)g.edge(u,v);
            }
            unsigned rate=rng()%9;
            for(int u=0;u<k;u++)for(int v=0;v<k;v++)
                if(u!=v && rng()%8<rate)g.edge(u,k+v);
            g.test();
            strict+=3*g.bound<k;
            calls+=!g.seen.empty();
            visited+=g.seen.size();
        }
        cout<<"sample "<<k<<" 2000 "<<strict<<' '<<calls<<' '<<visited<<endl;
    }
}
int main(){
    exact();
    samples();
}
