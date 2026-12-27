// Rank four with any number of branches at one neighbor of the root.
#define ROOT_STATION_LIBRARY
#include "check_root_station.cpp"

namespace neighbor {
using namespace outside;
Count corners=0,exceptions=0,replayed=0,extended=0;
int smallest=100,largest=0;

void visit(int flex,int alpha){
    prepare();++corners;
    int lock=0,medium=0;
    for(int j=0;j<m;j++){
        if(h[j]>=4&&(flex>>j&1))lock|=1<<j;
        if(h[j]>=2&&(flex>>j&1))medium|=1<<j;
    }
    int support=-1,score=-1;
    Proof chosen{};
    Bits bad=0;
    for(int j=0;j<deg[x];j++)bad|=bit(adj[x][j]);
    for(int i=0;i<8192;i++){
        if(!bad&&support>=0&&i>=12&&(i>=48||(support&medium)==medium))break;
        Proof z{};play(i,flex,alpha,z);
        int raw=n-5*(z.len+alpha-n);
        if(raw<4)continue;
        // Cover the corner itself, one or more attachment points at a time.
        Bits next=raw>=6||z.start<0?0:bad&z.mask;
        if(next!=bad){
            z.verify(alpha);++replayed;
            bad=next;
        }
        // For a strictly larger core a margin of 4 becomes at least 6.
        if((z.support&lock)!=lock)continue;
        int value=popcount(unsigned(z.support))+16*popcount(unsigned(z.support&medium));
        if(value>score){support=z.support;score=value;chosen=z;}
        if(!bad&&support==flex)break;
    }
    if(support<0||bad){
        ++exceptions;
        assert(n<=22&&n>=6);
        ::best.assign(bit(n),-1);
        assert(extra(bit(n)-1,n-alpha+(n-6)/5));
        int slack=n-5*(station::cost()+alpha-n);
        assert(slack>=6);
        smallest=min(smallest,slack);largest=max(largest,n);
    }
    if(support<0)support=0;
    else{
        assert(n-5*(chosen.len+alpha-n)>=4);
        chosen.verify(alpha);++extended;
    }
    for(int left=flex&~support;left;left&=left-1){
        int j=countr_zero(unsigned(left));
        h[j]+=2;visit(flex,alpha+1);h[j]-=2;flex^=1<<j;
    }
}

void run(){
    int total=0;
    while(cin>>row>>v>>a>>p>>lower){
        assert(v>=2&&v<=7&&0<=a&&a<v);
        m=v+3;
        for(int j=0;j<m;j++){
            int c;assert(cin>>c);u[j]=c/10;w[j]=c%10;
            assert(0<=u[j]&&u[j]<=w[j]&&w[j]<v);
        }
        x=a;counter++;
        station::build_group();
        for(int b=0;b<(1<<m);b++){
            if(!station::first(b))continue;
            int bias=0,mx=-1;
            for(int i=0;i<m;i++){
                h[i]=b>>i&1;
                if(u[i]==w[i]||(!h[i]&&(lower>>i&1)))h[i]+=2;
                for(int j=0;j<i;j++)if(u[i]==u[j]&&w[i]==w[j]&&!h[j]&&!h[i])h[i]=2;
                bias+=(h[i]+1)/2;
            }
            for(int r=0;r<(1<<v);r++){
                int y=popcount(unsigned(r));
                for(int j=0;j<m;j++)y-=((r>>u[j]&1)+(r>>w[j]&1)+(h[j]&1)>=2);
                mx=max(mx,y);
            }
            seed=27+(++total);
            visit((1<<m)-1,bias+mx);
        }
    }
    assert(cin.eof()&&counter==85&&total==18873);
    cout<<"patterns "<<total<<" corners "<<corners<<" attempts "<<attempts
        <<" direct "<<replayed<<" extend "<<extended<<" full "<<exceptions
        <<" peak "<<peak<<" full_peak "<<largest<<" full_margin "<<smallest<<endl;
}
}
int main(){neighbor::run();}
