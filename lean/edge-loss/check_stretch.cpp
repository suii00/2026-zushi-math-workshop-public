// Construct short plays and cover all even extensions of the marked paths.
// Every accepted play is checked separately in stretch_verify.hpp.
#include "stretch_verify.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <stdexcept>
#include <cstdint>
#include <iostream>
#include <string_view>
using namespace std;
namespace search {
void require(bool ok){if(!ok)throw runtime_error("invalid stretch search");}
using Mask=uint64_t;
Mask bit(int x){return Mask(1)<<x;}
int v,m,root,row;
int from_[10],to_[10],h[10],gap;
int pa[60],pb[60],pc[60],length;
uint32_t seed=17;
uint32_t rnd(){
    seed^=seed<<13;
    seed^=seed>>17;
    seed^=seed<<5;
    return seed;
}
long long calls,tried,extensions,jumps,moreU,multi;
int peak;
struct Move{
   int a,b,c,e,f;
   Mask need,dest;
};
Move mk(int a,int b,int c,int e,int f){
    return {a,b,c,e,f,bit(a)|bit(b),c<0?0:bit(c)};
}
Move moves[180],first[8],taken[70];
int degree[70],seg[74],neigh[70][8],idx[70][8],nm,nf;
bool cut;

int solve(int flex){
    int size=v,high=0,longest=0,alpha=gap;
    fill(degree,degree+70,0);
    int num=0;
    for(int i=0;i<m;i++){
        require(0<=h[i]&&h[i]<=5);
        alpha+=(h[i]+1)/2;
        if(h[i]>=2)high|=1<<i;
        if(h[i]>=4)longest|=1<<i;
        int a=from_[i];
        for(int j=0;j<=h[i];j++){
            int b=j==h[i]?to_[i]:size++;
            seg[num]=i;
            for(auto [u,w]:{pair(a,b),pair(b,a)}){
                require(degree[u]<(cut?8:5));
                idx[u][degree[u]]=num;
                neigh[u][degree[u]++]=w;
            }
            num++;
            a=b;
        }
    }
    ++calls;
    peak=max(peak,size);
    require(size<=57&&num==size+3);
    int budget=size+(size-1)/5-alpha;
    nm=nf=0;
    for(int i=0;i<size;i++){
        require(degree[i]>=2);
        for(int j=0;j<degree[i];j++){
            int a=neigh[i][j];
            if(i==root)first[nf++]=mk(a,i,-1,idx[i][j],-1);
            for(int k=0;k<degree[i];k++)if(j!=k){
                require(nm<180);
                moves[nm++]=mk(a,i,neigh[i][k],idx[i][j],idx[i][k]);
            }
        }
    }
    int best=-1,score=-1;
    high&=flex;
    // In --cut mode allow another U after the first 4096 trials.
    // Order the search deterministically. No failed attempt is evidence.
    int tries=high?12:2;
    for(int t=0;t<(cut?65536:256);t++){
        if(t>=tries&&best>=0&&((best&high)==high||t>=128)
           &&(!cut||((best&longest)==(flex&longest))))break;
        tried++;
        Mask mask=bit(size)-1;
        int cost=0;
        Mask once=0,many=0;
        auto take=[&](Move z){
            mask^=z.need|z.dest;
            taken[cost++]=z;
            Mask here=bit(z.e)|(z.f<0?0:bit(z.f));
            many|=once&here;
            once|=here;
        };
        take(first[t%nf]);
        for(int i=nm-1;i>0;i--)swap(moves[i],moves[rnd()%(i+1)]);
        while(cost<=budget){
            if(t>=4096 && (mask&bit(root)) && (rnd()&1)){
                int j=rnd()%nf;
                if((mask&first[j].need)==first[j].need){
                    take(first[j]);
                    continue;
                }
            }
            int j=0;
            for(;j<nm;j++){
                auto z=moves[j];
                if((mask&z.need)==z.need && !(mask&z.dest)){
                    take(z);
                    break;
                }
            }
            if(j==nm)break;
        }
        if(cost>budget)continue;
        int s=0;
        for(int j=0;j<cost;j++){
            auto z=taken[j];
            if(mask&bit(z.b))continue;
            if(!(many&bit(z.e)))s|=1<<seg[z.e];
            if(z.f>=0&&!(many&bit(z.f)))s|=1<<seg[z.f];
        }
        s&=flex;
        // Prefer witnesses that allow the longest paths to grow.
        int value=popcount(unsigned(s))+16*popcount(unsigned(s&high))+256*popcount(unsigned(s&longest));
        if(value>score){
            best=s;
            score=value;
            length=cost;
            for(int j=0;j<cost;j++){
                pa[j]=taken[j].a;
                pb[j]=taken[j].b;
                pc[j]=taken[j].c;
            }
        }
        if(best==flex)break;
    }
    require(best>=0);
    replay::accept(h,flex,best,length,pa,pb,pc);
    int extra=0;
    for(int i=1;i<length;i++)extra+=pc[i]<0;
    if(extra){
        cout<<"additional U in row "<<row<<" lengths ";
        for(int i=0;i<m;i++)cout<<h[i];
        for(int i=0;i<length;i++)cout<<" ("<<pa[i]<<","<<pb[i]<<","<<pc[i]<<")";
        cout<<endl;
    }
    multi+=extra>0;
    moreU+=extra;
    jumps+=length-1-extra;
    extensions+=popcount(unsigned(best));
    return best;
}

void visit(int flex){
    // At least one bare parallel segment must grow. Split by the first
    // to grow in order i,j. Neither growing is inadmissible.
    for(int i=0;i<m;i++)for(int j=0;j<i;j++){
        if(from_[i]==from_[j]&&to_[i]==to_[j]&&h[i]==0&&h[j]==0){
            for(int k:{i,j})if(flex>>k&1){
                h[k]+=2;
                visit(flex);
                h[k]-=2;
                flex^=1<<k;
            }
            return;
        }
    }
    // The play covers the entire box with all non-selected coordinates
    // frozen at their minima. Split the complement by its first increase.
    int left=flex^solve(flex);
    for(int k=0;k<m;k++)if(left>>k&1){
        require(h[k]<4);
        h[k]+=2;
        visit(flex);
        h[k]-=2;
        flex^=1<<k;
    }
}

void run(){
    int prev=0,templates=0,patterns=0;
    while(cin>>row){
        require(row==prev+1||row==prev);
        prev=row;
        require(bool(cin>>v>>root) && (cut?1:2)<=v&&v<=7 && 0<=root&&root<v);
        m=v+3;
        for(int i=0;i<m;i++){
            int code;
            require(bool(cin>>code));
            int a=code/10,b=code%10;
            require(0<=a&&(cut?a<=b:a<b)&&b<v);
            from_[i]=a;
            to_[i]=b;
        }
        ++templates;
        if(cut)seed=17+templates;
        for(int word=0;word<(1<<m);word++){
            ++patterns;
            for(int i=0;i<m;i++)h[i]=(word>>(m-1-i))&1;
            // RankFourKernels.md, section 5. Adding pairs preserves parity.
            gap=0;
            for(int s=0;s<(1<<v);s++){
                int a=popcount(unsigned(s));
                for(int i=0;i<m;i++)
                    a-=((s>>from_[i]&1)+(s>>to_[i]&1)+h[i]>=2);
                gap=max(gap,a);
            }
            replay::begin(v,root,from_,to_,h,cut);
            for(int i=0;i<m;i++)if(from_[i]==to_[i])h[i]+=2;
            visit((1<<m)-1);
            replay::finish();
        }
        cout<<"row "<<row<<" template "<<templates<<" patterns "<<patterns
            <<" records "<<calls<<endl;
    }
    require(cin.eof());
    if(cut)require(prev==94&&templates==685&&patterns==226416);
    else require(prev==17&&templates==86&&patterns==34272);
    if(cut)cout<<"multiple "<<multi<<" extra "<<moreU<<endl;
    cout<<"attempts "<<tried<<" plays "<<calls<<" jumps "<<jumps
        <<" stretchable "<<extensions<<" peak "<<peak<<endl;
}
} // namespace search

int main(int argc,char** argv){
    search::cut=argc==2&&string_view(argv[1])=="--cut";
    search::require(argc==1||search::cut);
    search::run();
}
