// 問題13　偶閉路上の各根、指定辺、指定回数を原規則で調べる。
// C++20。外部入力なし。新根で必要な U の回数を途中で変えない。
#ifdef NDEBUG
#error assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using M=unsigned;
M bit(int v){return 1u<<v;}
M low(M p){return p&-p;}
// 0 は閉路を付ける白点。各ビットは駒または頂点を表す。
struct State {
    array<M,23> nbh{};
    int n=1;
    M black=0;
    vector<vector<int>> rings;
    int add(bool dark){
        assert(n<23);
        if(dark)black|=bit(n);
        return n++;
    }
    void link(int i,int j){
        nbh[i]|=bit(j);nbh[j]|=bit(i);
    }
    void circle(int size){
        vector<int> q{0};
        for(int i=1;i<size;i++){
            int v=add(i%2);
            link(q.back(),v);q.push_back(v);
        }
        link(q.back(),0);rings.push_back(q);
    }
    int mis(M p)const{
        if(!p)return 0;
        int i=countr_zero(p);
        p^=bit(i);if(!(nbh[i]&p))return 1+mis(p);
        return max(mis(p),1+mis(p&~nbh[i]));
    }
    M holes=0,empty=0;
    int paid=0,goal=1;
    uint64_t nodes=0;
    vector<unsigned char> seen;
    bool reach(M p,int u){
        // U だけは二駒を一手で減らす。C,D,L は用いない。
        int h=n-popcount(p)-u;
        if(h>paid)return false;
        if(seen[p]&bit(u))return false;
        seen[p]|=bit(u);++nodes;
        if(u<goal && (p&holes)==holes && reach(p^holes,2))return true;
        bool done=true;
        for(M a=p;a;a-=low(a)){
            M row=nbh[countr_zero(a)];
            if(row&p)done=false;
            for(M dest=row&~p;dest;dest-=low(dest))
                for(M b=row&p;b;b-=low(b))
                    if(reach(p^low(a)^low(b)^low(dest),u))return true;
        }
        return done&&u==goal&&!(p&empty);
    }
    int run(int& uu){
        M full=bit(n)-1;
        int tau=n-mis(full);
        paid=tau+(n-1)/5;
        int tests=0;
        for(auto ring:rings)for(int side:{0,1}){
            if(side)reverse(ring.begin()+1,ring.end());
            int k=int(ring.size());
            for(int d=k/2;d<k;d++){
                int a=2*(d/2),b=a+1;
                empty=bit(ring[d])&black;
                holes=bit(ring[a])|bit(ring[b]);
                seen.assign(bit(n),0);
                bool twice=k-b>=5;
                goal=1+twice;
                if(!reach(full^holes,1)){
                    cerr<<"unresolved "<<n<<" "<<black<<" "<<tau<<" "<<k<<" "<<d<<"\n";
                    abort();
                }
                uu+=twice;tests++;
            }
        }
        return tests;
    }
};
void sample(){
    for(int degree:{1,2,3,4,0}){
        int arms = degree ? degree : 1;
        int boards=0,roots=0,twice=0;
        uint64_t states=0;
        for(int leaf:{0,1})for(auto lengths:vector<vector<int>>{{6},{8},{10},{12},{14},{16},{6,6},{6,8},{8,8},{6,6,6}})for(int variant=0;variant<5;variant++){
            int sum=0;
            for(int len:lengths)sum+=len-1;
            if(1+2*arms-leaf+sum>20)continue;
            // 0 の行では、旧次数一で長さ条件を満たさない入力だけを取る。
            if(arms==1 && (sum-5*int(lengths.size())<10)!=(degree==0))continue;
            State g;
            for(int i=0;i<arms;i++){
                int v=g.add(true);g.link(0,v);
                if(!leaf||i)g.link(v,g.add(false));
            }
            for(int k:lengths)g.circle(k);
            for(int i=0;i<g.n;i++)if(g.black&bit(i))for(int j=0;j<i;j++)if(g.black&bit(j)){
                int rem=(17*i+11*j+3*i*j)%7;
                if(variant==1||(variant==2&&rem<=1)||(variant==3&&rem>=4)||(variant==4&&i==j+2))g.link(i,j);
            }
            roots+=g.run(twice);
            states+=g.nodes;boards++;
        }
        cout<<degree<<' '<<boards<<' '<<roots<<' '<<twice<<' '<<states<<endl;
    }
}

// 白い端点に一つ付け、黒同士の辺を全て変える。黒の総数は六以下。
void all_paths(){
    for(int size:{2,3,4,5,6,7,8}){
        for(int k:{6,8,10}){
            int boards=0,roots=0,twice=0;
            uint64_t states=0;
            if((size+k)/2>6)continue;
            for(int code=0;code< (1<<(((size+k)/2)*((size+k)/2-1)/2));code++){
                State g;
                for(int j=1;j<size;j++){
                    int v=g.add(j%2);g.link(j-1,v);
                }
                g.circle(k);
                int a=0;
                for(int i=0;i<g.n;i++)if(g.black&bit(i))for(int j=0;j<i;j++)if(g.black&bit(j)){
                    if((code >> a)&1)g.link(i,j);
                    a++;
                }
                roots+=g.run(twice);
                states+=g.nodes;boards++;
            }
            cout<<size<<' '<<k<<' '<<boards<<' '<<roots<<' '<<twice<<' '<<states<<endl;
        }
    }
}

int main(){
    sample();
    all_paths();
}
