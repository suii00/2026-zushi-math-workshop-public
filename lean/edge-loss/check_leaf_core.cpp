// Root anywhere on the core, attachment arbitrary. See LeafCore.md.
#define CORE_ROOT
#include "check_leaf_root.cpp"

namespace core {
int slack;
long long bases,skipped,weak;
Wide usingedge[64];

int search_core(int flex,int alpha){
    Move saved[64];
    int length=0;
    setup();
    fill(usingedge,usingedge+q,0);
    for(int j=0;j<nm;j++)
        for(Bits b=moves[j].edges;b;b&=b-1)usingedge[countr_zero(b)]|=Wide(1)<<j;
    if(armed)++direct;else ++plays;
    peak=max(peak,(long long)n);
    int best=-1,score=-1;
    int high=0,longest=0;
    for(int j=0;j<m;j++){
        if(h[j]>=2)high|=1<<j;
        if(h[j]>=4)longest|=1<<j;
    }
    high&=flex;longest&=flex;
    int tries=high?8:3;slack=-1;
    for(int i=0;i<8192;i++){
        if(i>=tries&&best>=0&&((best&high)==high||i>=48)&&
           (best&longest)==longest&&(slack>=12||i>=192))break;
        attempts++;
        bool D=i>30 && i%(deg[x]+1)==0;
        Move start=D?Move{x,-1,-1,bit(x),0}:opening[(i+deg[x]-1)%deg[x]];
        Bits mask=(bit(n)-1)^start.vertices;Wide mid=~middle[x],different=endpt[x];
        if(!D){mid^=middle[start.s1];different^=endpt[start.s1];}
        Bits used=start.edges,many=0;
        bool prefer=!armed&&i%8<7;
        Wide virgin=D?~Wide{0}:~usingedge[countr_zero(start.edges)];
        taken[0]=start;
        int k=1;
        while(Wide valid=mid&different){
            if(prefer&&(valid&virgin))valid&=virgin;
            int j=countr_zero(valid);
            if(valid&(valid-1)){
                unsigned int r=rnd();
                if(i%8<7&&(r&3)==1)j=127-countl_zero(valid^(Wide(1)<<(127-countl_zero(valid))));
                else if(r&1)j=127-countl_zero(valid);
                else if(r&2)j=countr_zero(valid&(valid-1));
            }
            auto z=moves[j];
            if(prefer)virgin&=~(usingedge[countr_zero(z.edges)]|usingedge[63-countl_zero(z.edges)]);
            taken[k++]=z;
            mask^=z.vertices;
            mid^=middle[z.b]^middle[z.s1]^middle[z.s2];
            different^=endpt[z.b]^endpt[z.s1]^endpt[z.s2];
            many|=used&z.edges;
            used|=z.edges;
        }
        int margin=n-5*(k+alpha-n);
        if(margin<0)continue;
        int s=0;
        for(int j=0;j<k;j++){
            auto z=taken[j];
            if(mask&bit(z.b))continue;
            for(Bits b=z.edges&~many;b;b&=b-1)s|=1<<seg[countr_zero(b)];
        }
        s&=flex;
        int value=popcount(unsigned(s))+16*popcount(unsigned(s&high))+256*popcount(unsigned(s&longest));
        value+=4096*popcount(unsigned(s&longest))+32*min(margin,12)+(margin>=12?128:0);
        if(value>score){slack=margin;
            best=s;score=value;length=k;copy_n(taken,k,saved);
        }
        if(best==flex&&(armed||slack>=12))break;
    }
    if(best<0)return -1;
    assert((best&longest)==longest);
    check(saved,length,best,alpha,slack);
    return best;
}
int upperAlpha(Bits s){
    if(!s)return 0;
    int r=countr_zero(s);
    Bits z=bit(r);
    for(int j=0;j<deg[r];j++)z|=bit(adj[r][j]);
    return max(upperAlpha(s^bit(r)),1+upperAlpha(s&~z));
}
// Check one core explicitly with each possible attachment.
void singles(int alpha,int margin){
    int b=v;
    for(int i=0;i<m;i++)b+=h[i];
    // d<=10 on every leafless core, so b>=62 already gives margin 12.
    if(b>=62)return;
    bases++;
    int old=slack;
    auto bakseed=seed;
    // The best play need not cover further extensions at this corner.
    search_core(0,alpha);
    int newlow=slack;slack=old;seed=bakseed;
    if(newlow>=12){++skipped;return;}
    margin=max(margin,newlow);

    for(int l=1;l+margin<15;l++){
        int charge=l==1?2:l==2?1:l%2?3:2;
        if((b+l)<16||5*charge<=l+margin)continue;
        assert(b+l<=61);
        armed=l;
        for(a=0;a<b;a++){
            int bound=alpha+(l+1)/2;
            if(search_core(0,bound)<0){
                assert(n<=30);
                int exact=upperAlpha(bit(n)-1);
                if(exact==bound||search_core(0,exact)<0){
                    cout<<"direct "<<counter<<" "<<b<<" "<<n<<" "<<exact<<endl;
                    assert(n<=22);best.assign(bit(n),-1);
                    assert(extra(bit(n)-1,n+n/5-exact));
                    fullSearch++;
                }
            }
        }
        armed=0;
    }
    a=x;
}
// Enumerate the small even extensions still short of 12 units of slack.
// Passing margin by value is necessary: subsequent searches change slack.
void low(int first,int allowed,int alpha,int margin){
    if(margin>=12)return;
    singles(alpha,margin);
    for(int j=first;j<m;j++)if(allowed>>j&1){
        h[j]+=2;
        low(j,allowed,alpha+1,margin+2);
        h[j]-=2;
    }
}
void visit(int flex,int alpha){
    for(int i=0;i<m;i++)for(int j=0;j<i;j++){
        if(u[i]==u[j]&&w[i]==w[j]&&h[i]==0&&h[j]==0){
            for(int k:{i,j})if(flex>>k&1){
                h[k]+=2;visit(flex,alpha+1);h[k]-=2;flex^=1<<k;
            }
            return;
        }
    }
    int supported=search_core(flex,alpha);
    assert(supported>=0);
    if(slack<12){
        weak++;
        if(slack<10)for(int j=0;j<m;j++)if(h[j]<4)supported&=~(1<<j);
        low(0,supported,alpha,slack);
    }
    int left=flex^supported;
    for(int k=0;k<m;k++)if(left>>k&1){
        assert(h[k]<=3);h[k]+=2;visit(flex,alpha+1);h[k]-=2;flex^=1<<k;
    }
}

// Can all marks be compulsory? Test both the core and the core with
// the attachment forbidden. Splitting an edge at the attachment matters
// only through the two new parities.
bool possible(int j,int side,int omit){
    int top=-100,common=0;
    for(int r=0;r<(1<<v);r++){
        if(r&omit)continue;
        int y=popcount(unsigned(r));
        for(int k=0;k<m;k++){
            int l=r>>u[k]&1,b=r>>w[k]&1;
            if(k==j){
                y-=(l+side>=2)+(b+(1^side^h[k])>=2);
            }else y-=l+b+h[k]>=2;
        }
        if(y>top){top=y;common=r;}
        if(y==top)common&=r;
    }
    return (common&p)==p;
}
bool necessary(){
    if(!p||possible(-1,0,0))return true;
    for(int j=0;j<v;j++)if(possible(-1,0,1<<j))return true;
    for(int j=0;j<m;j++)for(int i=0;i<2;i++)if(possible(j,i,0))return true;
    return false;
}
void run(int part){
    while(cin>>row>>v>>a>>p){
        assert(v>=2&&v<=7&&0<=a&&a<v);
        m=v+3;
        for(int j=0;j<m;j++){
            int c;assert(cin>>c);u[j]=c/10;w[j]=c%10;
            assert(0<=u[j]&&u[j]<w[j]&&w[j]<v);
        }
        x=a;seed=17+(++counter);
        if((counter-1)%6!=part)continue;
        for(int b=0;b<(1<<m);b++){
            int bias=0;
            for(int j=0;j<m;j++){h[j]=b>>j&1;bias+=h[j];}
            if(!necessary())continue;
            int mx=0;
            for(int r=0;r<(1<<v);r++){
                int y=popcount(unsigned(r));
                for(int j=0;j<m;j++)y-=((r>>u[j]&1)+(r>>w[j]&1)+h[j]>=2);
                mx=max(mx,y);
            }
            patterns++;
            visit((1<<m)-1,mx+bias);
        }
        cout<<"row "<<row<<" no "<<counter<<" patterns "<<patterns
            <<" plays "<<plays<<" attempts "<<attempts<<" weak "<<weak
            <<" peak "<<peak<<" bases "<<bases<<" skipped "<<skipped
            <<" direct "<<direct<<" full "<<fullSearch<<endl;
    }
    assert(cin.eof()&&counter==63);
}
} // namespace core

int main(int argc,char **argv){
    assert(argc==2&&argv[1][0]>='0'&&argv[1][0]<='5'&&!argv[1][1]);
    core::run(argv[1][0]-'0');
}
