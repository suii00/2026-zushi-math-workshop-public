// Generate each rooted tree once as a multiset of rooted subtrees.
// Enumerate jumps from a specified initial hole. See HoleTightTree.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
namespace {
using namespace std;
using M=unsigned;
constexpr int bound=18;
M bit(int i){assert(i>=0&&i<bound);return 1u<<i;}
int take(M& p){int i=countr_zero(p);p&=p-1;return i;}
struct Tree {
    vector<int> children;
    int size;
};
vector<Tree> library;
M stamps[1<<bound]{};
unsigned id=0;
struct Board {
    M adj[bound]{};
    int n=0;
    void install(int root){
        int i=n++;
        for(int child:library[root].children){
            int j=n;
            adj[i]|=bit(j);adj[j]|=bit(i);
            install(child);
        }
    }
    int cover(M p)const{
        // If a leaf exists, one minimum cover uses its neighbour.
        for(M q=p;q;){
            int j=take(q);M x=p&adj[j];
            if(popcount(x)==1)return 1+cover(p^x);
        }
        return 0;
    }
    bool reaches(M s,int goal,bool empty)const{
        if(stamps[s]==id||popcount(s)<goal)return false;
        bool terminal=true;
        for(M p=s;p;){
            int v=take(p);
            M dest=adj[v]&~s;
            if(!dest)continue;
            for(M q=adj[v]&s;q;){
                M t=s^bit(v)^bit(take(q));
                terminal=false;
                for(M r=dest;r;)if(reaches(t|bit(take(r)),goal,empty))return true;
            }
        }
        if(terminal&&(!empty||!(s&1u)))return true;
        stamps[s]=id;
        return false;
    }
    bool query(M s,int goal,bool empty=false)const{
        ++id;assert(id);
        return reaches(s,goal,empty);
    }
    bool adjacent(M full,int goal,bool pair)const{
        for(M r=adj[0];r;){
            M holes=bit(take(r))|(pair?1u:0u);
            if(query(full^holes,goal))return true;
        }
        return false;
    }
    string form(int u,int parent)const{
        vector<string> words;
        for(M p=adj[u];p;){
            int v=take(p);
            if(v!=parent)words.push_back(form(v,u));
        }
        sort(words.begin(),words.end());
        string s="(";
        for(auto& t:words)s+=t;
        return s+")";
    }
};
int produce(int n){
    int first=int(library.size());
    vector<int> children;
    auto rec=[&](auto&& self,int left,int lo)->void{
        if(left==0){
            library.push_back({children,n});
            return;
        }
        for(int i=lo;i<first&&library[i].size<=left;i++){
            children.push_back(i);
            self(self,left-library[i].size,i);
            children.pop_back();
        }
    };
    rec(rec,n-1,0);
    return first;
}
}
int main(){
    const int counts[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811,
                        235381,634847,1721159};
    produce(1);
    for(int n=2;n<=bound;n++){
        int first=produce(n),last=int(library.size()),hits=0;
        assert(last-first==counts[n]);
        for(int i=first;i<last;i++){
            Board b;b.install(i);assert(b.n==n);
            M full=(1u<<n)-1;
            int q=b.cover(full);
            M start=full^1u;
            int t=1+b.cover(start)-q,p=n-2*q;
            assert(t==0||t==1);
            assert(b.adjacent(full,p-t,true));
            bool better=b.query(start,p+1);
            int need=!t&&q>=2?2:1;
            if(!better)assert(b.adjacent(full,p+need,false));
            if(better&&need==2)
                assert(b.query(start,p+2)||b.adjacent(full,p+1,false));
            if(better)continue;
            assert(b.query(start,p,q>=2));
            ++hits;
            cout<<"tree "<<n<<" "<<q<<" "<<b.form(0,-1)<<"\n";
        }
        cout<<"summary "<<n<<" "<<last-first<<" "<<hits<<endl;
    }
}
