// Rank four with any number of branches at distance two from the root.
#define ROOT_STATION_LIBRARY
#include "check_root_station.cpp"

#include <fstream>
string words[16];
int profiles[270][39];
unsigned int state=27;
unsigned int toss(){
    state^=state<<13;state^=state>>17;state^=state<<5;return state;
}
struct Action{
    Bits use,set;
    char kind;
};
// Check a paid trace against the graph, independently of the candidate lists.
void audit(int y,const string &word,const vector<Action> &trace,int fee,Bits end){
    bool edge[64][64]{};
    for(int i=0;i<n;i++)for(int j=0;j<deg[i];j++)edge[i][adj[i][j]]=true;
    auto path=[&](Bits pair,Bits target){
        assert(popcount(pair)==2&&popcount(target)==1&&!(pair&target));
        int a=countr_zero(pair),b=countr_zero(pair^bit(a)),c=countr_zero(target);
        return edge[a][b]&&(edge[a][c]||edge[b][c]);
    };
    Bits s=(bit(n)-1)^bit(y);
    string projected;
    for(auto [take,put,c]:trace){
        assert(!((take|put)&bit(y))&&(s&take)==take&&!(s&put)&&!(take&put));
        if(c=='J')assert(path(take,put));
        else if(c=='F')assert(!take&&put==bit(x));
        else if(c=='R'){
            Bits other=(take^bit(x))|put;
            assert((take&bit(x))&&(!other||(popcount(other)==1&&edge[x][countr_zero(other)])));
        }else{
            projected+=c;
            if(c=='C')assert(!put&&path(take,bit(y)));
            if(c=='D')assert(path(take|bit(y),put));
            if(c=='U')assert(!take&&popcount(put)==1&&edge[y][countr_zero(put)]);
            if(c=='L')assert(!put&&popcount(take)==1&&edge[y][countr_zero(take)]);
        }
        s=(s&~take)|put;fee-=c!='F';
    }
    assert(s==end&&projected==word&&fee==0);
    for(int i=0;i<n;i++)if(s&bit(i))
        for(int j=0;j<n;j++)if(s&bit(j))assert(!edge[i][j]);
}

int disc=0;
bool special(int y,int alpha){
    ++disc;
    const Bits full=(bit(n)-1)^bit(y);
    Bits nbr[64]{};
    vector<Action> jumps,events[256];
    for(int i=0;i<n;i++)for(int j=0;j<deg[i];j++)nbr[i]|=bit(adj[i][j]);
    assert(!(nbr[x]&bit(y))&&x!=y);
    for(int i=0;i<n;i++)for(int j=0;j<deg[i];j++){
        int k=adj[i][j];
        if(i==y){events[unsigned('U')].push_back({0,bit(k),'U'});events[unsigned('L')].push_back({bit(k),0,'L'});}
        for(int l=0;l<deg[i];l++)if(l!=j){
            int r=adj[i][l];
            if(y==k)events[unsigned('D')].push_back({bit(i),bit(r),'D'});
            else if(y==i)events[unsigned('D')].push_back({bit(k),bit(r),'D'});
            else if(y==r)events[unsigned('C')].push_back({bit(i)|bit(k),0,'C'});
            else jumps.push_back({bit(i)|bit(k),bit(r),'J'});
        }
    }
    int high[32];fill(high,high+32,-10000);
    for(int round=0;round<4;round++)for(int id:{1,2,7,4,5,6,8,9,3,10,11,12,13,14,15}){
        const string &word=words[id];
        int bias=n-6-5*(alpha-n);
        for(char c:word)bias+=c=='C'?-5:c=='D'?5:c=='U'?10:0;
        for(int rep=0;rep<(128<<(round*2));rep++){
            Bits s=full;vector<Action> trace;
            int h=0;
            size_t index=0;
            for(int count=0;count<n+8;count++){
                auto valid=[&](Action a){return (a.use&s)==a.use&&!(a.set&s);};
                bool conflict=false;
                for(Bits b=s;b;b&=b-1)if(nbr[countr_zero(b)]&s){conflict=true;break;}
                if(!conflict&&index==word.size()){
                    if(high[2*id+1]<bias-5*h||(!(s&nbr[y])&&high[2*id]<bias-5*h))
                        audit(y,word,trace,h,s);
                    high[2*id+1]=max(high[2*id+1],bias-5*h);
                    if(!(s&nbr[y]))high[2*id]=max(high[2*id],bias-5*h);
                    break;
                }
                Action choices[256];int cnt=0;
                if(index<word.size())for(auto a:events[int(word[index])])if(valid(a))choices[cnt++]=a;
                if(!cnt||toss()%3==0)for(auto a:jumps)if(valid(a))choices[cnt++]=a;
                if(!cnt||toss()%12==0){
                    if(s&bit(x)){
                        choices[cnt++]={bit(x),0,'R'};
                        for(Bits b=nbr[x];b;b&=b-1){
                            Bits j=b&-b;
                            choices[cnt++]={bit(x)|(j&s),j&~s,'R'};
                        }
                    }else choices[cnt++]={0,bit(x),'F'};
                }
                assert(cnt>0&&cnt<256);Action a=choices[toss()%cnt];trace.push_back(a);
                s^=a.use|a.set;
                h+=a.kind!='F';
                index+=a.kind!='R'&&a.kind!='F'&&a.kind!='J';
            }
        }
        int left=0;
        for(auto &profile:profiles){
            bool ok=false;
            for(int i=0;i<32;i++)if(profile[i+1]!=-1000&&profile[i+1]+high[i]+5*profile[0]>=0)ok=true;
            if(!ok)left++;
        }
        if(!left)return true;
    }
    return false;
}

void input(const char *file){
    ifstream t(file);
    int size,peg,missing,width,count,tmp;
    assert(t>>size>>peg>>missing>>width>>count);
    assert(size==1&&peg==5&&missing==-1000&&width==16&&count==270);
    for(auto &a:words)assert(t>>a);
    for(int i=0;i<12;i++)assert(t>>tmp);
    for(auto &r:profiles)for(auto &a:r)assert(t>>a);
}
extern int offset;
namespace neighbor {
using namespace outside;
Count corners=0,exceptions=0,replayed=0,extended=0;
int searched=0,unsupported=0;

void visit(int flex,int alpha){
    prepare();++corners;
    int lock=0,medium=0;
    for(int j=0;j<m;j++){
        if(h[j]>=4&&(flex>>j&1))lock|=1<<j;
        if(h[j]>=2&&(flex>>j&1))medium|=1<<j;
    }
    int support=-1,score=-1;
    Proof chosen{};
    Bits bad=0,near=0,adjacent[64]{};
    for(int j=0;j<deg[x];j++){
        int p=adj[x][j];near|=bit(p);
        for(int k=0;k<deg[p];k++)adjacent[p]|=bit(adj[p][k]);
        bad|=adjacent[p];
    }
    bad&=~(near|bit(x));
    for(int i=0;i<16384;i++){
        if(!bad&&support>=0&&i>=12&&(i>=48||(support&medium)==medium))break;
        Proof z{};play(i,flex,alpha,z);
        int raw=n-5*(z.len+alpha-n);
        if(raw<5)continue;
        // Cover the corner itself, one or more attachment points at a time.
        Bits next=raw>=9?0:bad;
        if(next&&raw>=8&&z.start<0)next&=z.mask;
        if(next&&raw>=7)for(Bits b=near&z.mask;b;b&=b-1)next&=~adjacent[countr_zero(b)];
        if(next&&z.start>=0){
            int p=adj[x][z.start];
            if(raw>=7||(z.mask&bit(p)))next&=~(adjacent[p]&~z.mask);
        }
        if(next!=bad){
            z.verify(alpha);++replayed;
            bad=next;
        }
        // For a strictly larger core a margin of 7 becomes at least 9.
        if(raw<7||(z.support&lock)!=lock)continue;
        int value=popcount(unsigned(z.support))+16*popcount(unsigned(z.support&medium));
        if(value>score){support=z.support;score=value;chosen=z;}
        if(!bad&&support==flex)break;
    }
    if(bad){
        ++exceptions;
        if(9<=n&&n<=19){
            ::best.assign(bit(n),-1);
            if(extra(bit(n)-1,n-alpha+(n-9)/5)){assert(station::cost()<=n-alpha+(n-9)/5);++searched;bad=0;}
        }
        for(Bits b=bad;b;b&=b-1)assert(special(countr_zero(b),alpha));
    }
    if(support<0){assert(n<=57);support=0;++unsupported;}
    else{
        assert(n-5*(chosen.len+alpha-n)>=7);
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
            if(total%3==offset)visit((1<<m)-1,bias+mx);
        }
    }
    assert(cin.eof()&&counter==85&&total==18873);
    cout<<"patterns "<<total<<" corners "<<corners<<" attempts "<<attempts
        <<" direct "<<replayed<<" extend "<<extended<<" extra "<<exceptions
        <<" peak "<<peak<<" searched "<<searched<<" special "<<disc
        <<" unsupported "<<unsupported<<endl;
}
}
int offset=0;
int main(int argc,char**argv){
    assert(argc==3);
    input(argv[1]);offset=atoi(argv[2]);assert(0<=offset&&offset<3);
    neighbor::run();
}
