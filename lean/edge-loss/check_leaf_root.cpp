// Certificates for a root on the attached path. See LeafRoot.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using Bits=uint64_t;
Bits bit(int x){assert(0<=x&&x<64);return Bits(1)<<x;}
int v,a,x,p,row,m,u[14],w[14],h[14],counter;
long long plays,attempts,fail,peak,totals[3],patterns,direct;
int armed,essential;
uint32_t seed=17;
uint32_t rnd(){
    seed^=seed<<13; seed^=seed>>17; seed^=seed<<5;
    return seed;
}
struct Move{
    int b,s1,s2;
    Bits vertices,edges;
};
int deg[64],adj[64][10],idx[64][10];
int seg[64];
Move moves[96],opening[10],taken[64];
using Wide=__uint128_t;
Wide middle[64],endpt[64];
int n,q,nm;
void setup(){
    n=v; q=0;
    fill(deg,deg+64,0);
    auto add=[&](int r,int s,int j){
        assert(q<64&&r!=s&&n<64&&deg[r]<9&&deg[s]<9);
        seg[q]=j;
        adj[r][deg[r]]=s;idx[r][deg[r]++]=q;
        adj[s][deg[s]]=r;idx[s][deg[s]++]=q++;
    };
    for(int j=0;j<m;j++){
        int r=u[j];
        for(int i=0;i<=h[j];i++){
            int s=i<h[j]?n++:w[j];
            add(r,s,j);
            r=s;
        }
    }
    for(int i=0;i<armed;i++){
        int r=i?n-1:a;
        int s=n++;
        add(r,s,m);
    }
    nm=0;
    for(int r=0;r<n;r++){middle[r]=endpt[r]=0;}
    for(int r=0;r<n;r++){
        for(int i=0;i<deg[r];i++){
            int s=adj[r][i],e=idx[r][i];
            if(r==x)opening[i]={x,s,-1,bit(s)|bit(x),bit(e)};
            for(int j=0;j<i;j++){
                int b=adj[r][j],f=idx[r][j];
                assert(nm<96);
                Wide mask=Wide(1)<<nm;
                middle[r]|=mask; endpt[s]|=mask; endpt[b]|=mask;
                moves[nm++]={r,s,b,bit(r)|bit(s)|bit(b),bit(e)|bit(f)};
            }
        }
    }
}

// Replay the chosen triple list using an independent graph and Boolean
// occupation array. Reconstruct the landing from the two endpoints.
void check(const Move *seq,int len,int claimed,int alpha,int minimum=-1){
    int id[64][64]{},hits[64]{},mid[64]{},path[64]{};
    int fresh=v,number=0;
    auto join=[&](int r,int s,int j){
        assert(r!=s&&!id[r][s]&&number<63);
        id[r][s]=id[s][r]=++number;
        path[number]=j;
    };
    for(int i=0;i<m;i++){
        int last=u[i];
        for(int j=0;j<h[i];j++){join(last,fresh,i);last=fresh++;}
        join(last,w[i],i);
    }
    for(int i=0;i<armed;i++){join(i?fresh-1:a,fresh,m);fresh++;}
    assert(fresh==n&&number==n+3);
    bool occ[64];
    fill(occ,occ+n,true);
    auto use=[&](int r,int s){
        int z=id[r][s];assert(z);
        hits[z]++;mid[z]=s;
    };
    assert(seq[0].b==x&&seq[0].s2==-1);
    bool D=seq[0].s1==-1;
    occ[x]=false;
    if(!D){use(seq[0].s1,x);occ[seq[0].s1]=false;}
    for(int i=1;i<len;i++){
        int l=seq[i].s1,b=seq[i].b,r=seq[i].s2;
        assert(occ[b]&&occ[l]!=occ[r]);
        use(l,b);use(r,b);
        occ[b]=false;swap(occ[l],occ[r]);
    }
    int supported=0;
    for(int r=0;r<n;r++)for(int s=0;s<r;s++)if(id[r][s]){
        assert(!occ[r]||!occ[s]);
        int j=id[r][s];
        if(hits[j]==1&&!occ[mid[j]])supported|=1<<path[j];
    }
    assert((claimed&~supported)==0);
    int kind=D?0:occ[a]?2:1;
    if(!armed)totals[kind]++;
    if(minimum<0)minimum=armed||D?0:occ[a]?12:4;
    assert(n-5*(len+alpha-n)>=minimum);
}

int solve(int flex,int alpha){
    Move saved[64];
    int length=0;
    setup();
    if(armed)++direct;else ++plays;
    peak=max(peak,(long long)n);
    int best=-1,score=-1;
    int high=0,longest=0;
    for(int j=0;j<m;j++){
        if(h[j]>=2)high|=1<<j;
        if(h[j]>=4)longest|=1<<j;
    }
    high&=flex;longest&=flex;
    int tries=high?8:3;
    for(int i=0;i<8192;i++){
        if(i>=tries&&best>=0&&((best&high)==high||i>=64)&&((best&longest)==longest))break;
        attempts++;
        bool D=i%(deg[x]+1)==0;
        Move start=D?Move{x,-1,-1,bit(x),0}:opening[(i+deg[x]-1)%deg[x]];
        Bits mask=(bit(n)-1)^start.vertices;Wide mid=~middle[x],different=endpt[x];
        if(!D){mid^=middle[start.s1];different^=endpt[start.s1];}
        Bits used=start.edges,many=0;
        taken[0]=start;
        int k=1;
        while(Wide valid=mid&different){
            int j=countr_zero(valid);
            if(valid&(valid-1)){
                unsigned int r=rnd();
                if(r&1)j=127-countl_zero(valid);
                else if(r&2)j=countr_zero(valid&(valid-1));
            }
            auto z=moves[j];
            taken[k++]=z;
            mask^=z.vertices;
            mid^=middle[z.b]^middle[z.s1]^middle[z.s2];
            different^=endpt[z.b]^endpt[z.s1]^endpt[z.s2];
            many|=used&z.edges;
            used|=z.edges;
        }
        int margin=n-5*(k+alpha-n);
        int needs=armed?0:D?0:(mask&bit(a)?12:4);
        if(margin<needs)continue;
        int s=0;
        for(int j=0;j<k;j++){
            auto z=taken[j];
            if(mask&bit(z.b))continue;
            for(Bits b=z.edges&~many;b;b&=b-1)s|=1<<seg[countr_zero(b)];
        }
        s&=flex;
        int value=popcount(unsigned(s))+16*popcount(unsigned(s&high))+256*popcount(unsigned(s&longest));
        if(value>score){
            best=s;score=value;length=k;copy_n(taken,k,saved);
        }
        if(best==flex)break;
    }
    if(best<0)return -1;
    assert((best&longest)==longest);
    check(saved,length,best,alpha);
    return best;
}
// On short exceptional boards test all operations by a bounded search.
// best[s] is the greatest remaining budget seen so far at this position.
vector<int> best;
bool extra(Bits s,int left){
    if(left<0||best[s]>=left)return false;
    best[s]=left;
    bool independent=true;
    for(int i=0;i<n;i++)if(s&bit(i))
        for(int j=0;j<deg[i];j++){
            int y=adj[i][j];
            if(!(s&bit(y)))continue;
            independent=false;
            for(int k=0;k<deg[i];k++){
                int z=adj[i][k];
                if(!(s&bit(z))&&extra(s^bit(i)^bit(y)^bit(z),left-1))return true;
            }
        }
    if(independent)return true;
    if(!(s&bit(x)))return extra(s|bit(x),left);
    if(extra(s^bit(x),left-1))return true;
    // U if this neighbor is occupied, L otherwise.
    for(int i=0;i<deg[x];i++)
        if(extra(s^bit(x)^bit(adj[x][i]),left-1))return true;
    return false;
}
long long fullSearch;

void visit(int flex,int alpha){
    for(int i=0;i<m;i++)for(int j=0;j<i;j++){
        if(u[i]==u[j]&&w[i]==w[j]&&h[i]==0&&h[j]==0){
            for(int k:{i,j})if(flex>>k&1){
                assert(h[k]<=3);h[k]+=2;visit(flex,alpha+1);h[k]-=2;flex^=1<<k;
            }
            return;
        }
    }
    int supported=solve(flex,alpha);
    if(supported<0){
        // Only the exact lower corner is settled here. All positive
        // extensions must come back through the recursion.
        ++fail;
        assert(n<=15);
        for(armed=1;armed<=15;armed++){
            for(int r=1;r<=armed;r++){
                int b=v;
                for(int i=0;i<m;i++)b+=h[i];
                x=b+r-1;
                int bound=alpha+(armed+1)/2-essential*(armed%2);
                if(solve(0,bound)<0){
                    ++fullSearch;
                    assert(n<=20);
                    best.assign(bit(n),-1);
                    assert(extra(bit(n)-1,n+n/5-bound));
                }
            }
        }
        x=a;armed=0;supported=0;
    }
    int left=flex^supported;
    for(int k=0;k<m;k++)if(left>>k&1){
        assert(h[k]<=3);h[k]+=2;visit(flex,alpha+1);h[k]-=2;flex^=1<<k;
    }
}
#ifndef CORE_ROOT
int main(){
    while(cin>>row>>v>>a>>p){
        assert(v>=2&&v<=7&&0<=a&&a<v);
        m=v+3;
        for(int j=0;j<m;j++){
            int c;assert(cin>>c);u[j]=c/10;w[j]=c%10;
            assert(0<=u[j]&&u[j]<w[j]&&w[j]<v);
        }
        x=a;seed=17+(++counter);
        for(int b=0;b<(1<<m);b++){
            int bias=0;
            for(int j=0;j<m;j++){h[j]=b>>j&1;bias+=h[j];}
            int mx[2]={-1,-1},req[2]={};
            for(int r=0;r<(1<<v);r++){
                int y=popcount(unsigned(r));
                for(int j=0;j<m;j++)y-=((r>>u[j]&1)+(r>>w[j]&1)+h[j]>=2);
                for(int z=0;z<2;z++){
                    if(z&&(r>>a&1))continue;
                    if(y>mx[z]){mx[z]=y;req[z]=r;}
                    if(y==mx[z])req[z]&=r;
                }
            }
            if((req[0]&p)!=p&&(req[1]&p)!=p)continue;
            essential=mx[0]-mx[1];patterns++;
            visit((1<<m)-1,mx[0]+bias);
        }
        cout<<"row "<<row<<" no "<<counter<<" patterns "<<patterns<<" plays "<<plays<<" attempts "<<attempts<<" exceptions "<<fail<<" peak "<<peak<<endl;
    }
    assert(cin.eof()&&counter==60&&patterns==12296);
    cout<<"D "<<totals[0]<<" U vacant "<<totals[1]<<" U occupied "<<totals[2]
        <<" direct "<<direct<<" all operations "<<fullSearch<<endl;
}
#endif
