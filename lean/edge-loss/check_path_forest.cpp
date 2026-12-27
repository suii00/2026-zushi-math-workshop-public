// PathForest.md. Exhaust endpoint lists, then choose actual neighbours
// by backtracking. Do not use the forest selection lemma in this check.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

namespace {
void check(bool ok){if(!ok)throw logic_error("path forest");}
constexpr int K=4;
constexpr int star=K;
using Bits=unsigned;
int size_of(int x){return popcount(Bits(x));}

struct Choice {
    int a,b;
    int support()const{return a|b;}
    int common()const{return a&b;}
};

struct Forest {
    array<int,K+1> id{0,1,2,3,4};
    bool add(int a,int b){
        int i=id[a],j=id[b];
        if(i==j)return false;
        for(int& t:id)if(t==j)t=i;
        return true;
    }
};

struct Check {
    int n=0,k=0;
    vector<Choice> list;
    array<Choice,K> paths{};
    array<int,K> blocks{};
    int count=0;
    int64_t cases=0,pass=0,need=0,prescriptions=0;

    // Every partial choice of one end per path has at least as
    // many possible neighbours as selected ends.
    bool suitable()const{
        for(int t=1;t<(1<<n)-1;t++){
            int hits=0;
            for(int i=0;i<k;i++)hits+=!(paths[i].a&~t)||!(paths[i].b&~t);
            if(hits>size_of(t))return false;
        }
        return true; // both lists nonempty, k <= n
    }

    bool assign(int i,int skip,Forest f,int budget)const{
        if(i==k)return true;
        if((skip>>i)&1)return assign(i+1,skip,f,budget);
        for(int a=0;a<n;a++)if(paths[i].a&(1<<a))
            for(int b=0;b<n;b++)if(paths[i].b&(1<<b)){
                if(a==b&&!budget)continue;
                Forest g=f;
                if(g.add(a,a==b?star:b)&&assign(i+1,skip,g,budget-(a==b)))return true;
            }
        return false;
    }

    // Require any particular compatible closed path at each chosen
    // vertex. Every other path must have distinct endpoints in I.
    void prescribe(int t,int skip,Forest f){
        if(t==count){
            check(assign(0,skip,f,0));++prescriptions;
            return;
        }
        int s=blocks[t],covered=0,support=0;
        for(int i=0;i<k;i++)if((s>>i)&1){
            support|=paths[i].support();
            covered|=paths[i].common();
            for(int a=0;a<n;a++)if(paths[i].common()&(1<<a)){
                auto g=f;
                check(g.add(a,star));
                prescribe(t+1,skip|(1<<i),g);
            }
        }
        check(covered==support);
    }

    void run(){
        ++cases;
        if(!suitable())return;
        ++pass;count=0;
        int used=0,vertices=0;
        for(int s=1;s<(1<<k);s++){
            int u=0;
            for(int i=0;i<k;i++)if((s>>i)&1)u|=paths[i].support();
            if(size_of(u)!=size_of(s))continue;
            bool minimal=true;
            for(int j=0;j<count;j++)if((s&blocks[j])==blocks[j])minimal=false;
            if(!minimal)continue;
            check(!(s&used)&&!(u&vertices));
            used|=s;vertices|=u;
            blocks.at(count++)=s;
        }
        if(count){
            ++need;
            check(!assign(0,0,Forest{},count-1));
        }
        prescribe(0,0,Forest{});
    }
    void subsets(int j,int lo){
        if(j==k){run();return;}
        for(int p=lo;p<int(list.size());p++){
            paths[j]=list[p];subsets(j+1,p);
        }
    }
    void test(int width,int length){
        n=width;k=length;
        for(int a=1;a<(1<<n);a++)for(int b=a;b<(1<<n);b++)list.push_back({a,b});
        subsets(0,0);
        cout<<n<<" "<<k<<" "<<cases<<" "<<pass<<" "<<need<<" "<<prescriptions<<"\n";
    }
};
}

int main(){
    for(int n=1;n<=K;n++)for(int k=1;k<=n;k++)Check().test(n,k);
}
