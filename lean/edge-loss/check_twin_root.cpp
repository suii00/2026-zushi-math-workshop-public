// Two-leaf cores, new root outside. See TwinRoot.md.
#define CORE_ROOT
#include "check_leaf_root.cpp"

namespace outside {
using Count=long long;
Count bases,armChecks,armFails,yFails;
int maxWeak;
int same,lower;

Wide usingedge[64];

struct Proof{
    int margin, fork, support, len, start;
    Bits mask;
    unsigned char trace[64];
    void verify(int alpha) const{
        Move seq[64];
        seq[0]=start<0?Move{x,-1,-1,bit(x),0}:opening[start];
        for(int j=1;j<len;j++)seq[j]=moves[trace[j]];
        int expected=n-5*(len+alpha-n);
        assert(expected>=0);
        check(seq,len,support,alpha,expected);
        Bits terminal=(bit(n)-1)^bit(x);
        if(start>=0)terminal^=bit(seq[0].s1);
        for(int j=1;j<len;j++)terminal^=bit(seq[j].b)^bit(seq[j].s1)^bit(seq[j].s2);
        assert(terminal==mask);
        bool full=(mask&bit(x))!=0;
        assert(margin==expected-(start<0?0:full?12:4));
        assert(fork==expected-(start<0?(full?4:2):full?11:5));
    }
};
struct Data{
    int top=-100,fork=-100,longest=0;
    Proof first{},y{},extend{};
    Proof list[128],opens[64];
    int cnt=0,oc=0;
    Bits common=~Bits(0);
    bool force=false;
    void retain(const Proof &z,bool extra){
        if(z.margin>top){top=z.margin;first=z;}
        if(z.fork>fork){fork=z.fork;y=z;}
        if(z.margin>=6&&(common&~z.mask)){
            common&=z.mask;
            assert(oc<64);opens[oc++]=z;
        }
        if(extra||(z.support&longest)!=longest)return;
        if(!force||z.margin>extend.margin){extend=z;force=true;}
        if(z.margin<10)return;
        for(int i=0;i<cnt;i++)if((z.support&~list[i].support)==0)return;
        for(int i=0;i<cnt;)if((list[i].support&~z.support)==0)list[i]=list[--cnt];else ++i;
        if(cnt<128)list[cnt++]=z;
    }
};
void prepare(){
    setup();
    fill(usingedge,usingedge+q,0);
    for(int j=0;j<nm;j++)
        for(Bits b=moves[j].edges;b;b&=b-1)usingedge[countr_zero(b)]|=Wide(1)<<j;
    peak=max(peak,(long long)n);
}

void play(int i,int flex,int alpha,Proof &z){
    attempts++;
    bool D=i%(deg[x]+1)==0;
    z.start=D?-1:(i+deg[x]-1)%deg[x];
    Move start=D?Move{x,-1,-1,bit(x),0}:opening[z.start];
    Bits mask=(bit(n)-1)^start.vertices;
    Wide mid=~middle[x],different=endpt[x];
    if(!D){mid^=middle[start.s1];different^=endpt[start.s1];}
    Bits used=start.edges,many=0;
    bool prefer=i%8<7;
    Wide virgin=D?~Wide{0}:~usingedge[countr_zero(start.edges)];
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
        auto w=moves[j];
        if(prefer)virgin&=~(usingedge[countr_zero(w.edges)]|usingedge[63-countl_zero(w.edges)]);
        z.trace[k++]=static_cast<unsigned char>(j);
        mask^=w.vertices;
        mid^=middle[w.b]^middle[w.s1]^middle[w.s2];
        different^=endpt[w.b]^endpt[w.s1]^endpt[w.s2];
        many|=used&w.edges;
        used|=w.edges;
    }
    int raw=n-5*(k+alpha-n);
    bool full=(mask&bit(x))!=0;
    z.mask=mask;z.len=k;
    z.margin=raw-(D?0:full?12:4);
    z.fork=raw-(D?(full?4:2):full?11:5);
    int s=0;
    if(flex){
        if(!D&&!full&&!(start.edges&many))s|=1<<seg[countr_zero(start.edges)];
        for(int j=1;j<k;j++){
            auto y=moves[z.trace[j]];
            if(mask&bit(y.b))continue;
            for(Bits b=y.edges&~many;b;b&=b-1)s|=1<<seg[countr_zero(b)];
        }
    }
    z.support=s&flex;
}

int exact(Bits s){
    if(!s)return 0;
    Bits neighbors=0;
    int v=-1,degBest=-1;
    for(Bits b=s;b;b&=b-1){
        int i=countr_zero(b);
        Bits z=0;
        for(int j=0;j<deg[i];j++)z|=bit(adj[i][j]);
        z&=s;
        int d=popcount(z);
        if(d<=1)return 1+exact(s&~(z|bit(i)));
        if(d>degBest){neighbors=z;v=i;degBest=d;}
    }
    s^=bit(v);
    return max(exact(s),1+exact(s&~neighbors));
}

void unresolved(char tag,int position,int length,int alpha){
    if(tag=='Y')++yFails;else ++armFails;

    cout<<tag<<' '<<counter<<' '<<position<<' '<<length<<' '<<alpha;
    for(int i=0;i<m;i++)cout<<' '<<h[i];
    cout<<'\n';
}

void singles(Data &data,int alpha){
    ++bases;
    maxWeak=max(maxWeak,n);
    Proof z{};
    for(int i=0;i<(n>=40?256:80);i++){
        if(data.top>=12||(data.top>=6&&data.common==0))break;
        play(i,0,alpha,z);
        data.retain(z,true);
    }
    if(data.fork<0){
        for(int i=0;i<1536&&data.fork<0;i++){
            play(i,0,alpha,z);
            data.retain(z,true);
        }
    }
    if(data.fork<0&&same)unresolved('Y',x,0,alpha);
    else if(data.fork>=0&&data.top<12)data.y.verify(alpha);
    if(data.top>=12){data.first.verify(alpha);return;}
    if(data.top>=0)data.first.verify(alpha);
    for(int j=0;j<data.oc;j++)data.opens[j].verify(alpha);
    int b=n;
    for(Bits left=data.common&(bit(b)-1)&~Bits(p);left;left&=left-1){
        int position=countr_zero(left);
        for(int l=1;l<=14;l++){
            int fee=l==1?2:l==2?1:l%2?3:2;
            if(data.top>=0&&5*fee<=l+data.top)continue;
            if(b+l>61){cerr<<"big "<<counter<<" "<<b<<" "<<l<<" "<<data.top<<endl;exit(1);}
            a=position;armed=l;
            prepare();++armChecks;
            int bound=alpha+(l+1)/2;
            bool ok=false;
            for(int i=0;i<1024;i++){
                if(i==80)bound=exact(bit(n)-1);
                play(i,0,bound,z);
                if(z.margin>=0){z.verify(bound);ok=true;break;}
            }
            if(!ok)unresolved('A',position,l,bound);
        }
    }
    armed=0;a=x;
}

void low(int first,int allowed,int alpha,int margin){
    if(margin>=12)return;
    Data d;
    prepare();singles(d,alpha);
    for(int j=first;j<m;j++)if(allowed>>j&1){
        h[j]+=2;
        low(j,allowed,alpha+1,margin+2);
        h[j]-=2;
    }
}

void visit(int flex,int alpha);
void split(const Data& d,int flex,int must,int alpha){
    int top=0,win=-1,best=-1;
    int count=popcount(unsigned(must));
    for(int j=0;j<m;j++)if(h[j]>=2)top|=1<<j;
    for(int k=0;k<d.cnt;k++){
        const auto &z=d.list[k];
        if(must&~z.support)continue;
        int keep=flex&z.support;
        if(keep==flex)return;
        int value=popcount(unsigned(keep))+16*popcount(unsigned(keep&top));
        if(value>win){win=value;best=keep;}
    }
    if(best<0){
        assert(must);
        for(int j=0;j<m;j++)if(must>>j&1)h[j]+=2;
        visit(flex,alpha+count);
        for(int j=0;j<m;j++)if(must>>j&1)h[j]-=2;
        return;
    }
    for(int k=0;k<m;k++)if((flex&~best)>>k&1){
        split(d,flex,must|(1<<k),alpha);
        flex^=1<<k;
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
    prepare();++plays;
    Data d;Proof z{};
    for(int j=0;j<m;j++)if(h[j]>=4&&(flex>>j&1))d.longest|=1<<j;
    int limit=flex?16:0;
    for(int i=0;i<16384;i++){
        if(i>=limit&&d.force&&(d.cnt||(i>=64&&(!d.longest||d.extend.margin>=6))||(i>=1024&&d.extend.margin>=1)))break;
        play(i,flex,alpha,z);
        d.retain(z,false);
        if(z.margin>=12&&z.support==flex)break;
    }
    assert(d.force);
    if(d.cnt){
        for(int i=0;i<d.cnt;i++)d.list[i].verify(alpha);
        if(d.top<12)singles(d,alpha);else d.first.verify(alpha);
        if(flex)split(d,flex,0,alpha);
    }else{
        int allowed=d.longest,margin=d.extend.margin;
        if(allowed&&margin>=-1){
            d.extend.verify(alpha);
            for(int k=0;k<m;k++)if(allowed>>k&1){
                h[k]+=2;low(k,allowed,alpha+1,margin+2);h[k]-=2;
            }
            prepare();
        }else if(allowed){
            cerr<<"low "<<counter<<" "<<n<<" "<<margin<<endl;exit(1);
        }
        if(d.top<12)singles(d,alpha);else d.first.verify(alpha);
        int left=flex&~allowed;
        for(int k=0;k<m;k++)if(left>>k&1){
            assert(h[k]<=3);h[k]+=2;visit(flex,alpha+1);h[k]-=2;flex^=1<<k;
        }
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
                y-=(l+side>=2)+(b+(1^side^(h[k]&1))>=2);
            }else y-=l+b+(h[k]&1)>=2;
        }
        if(y>top){top=y;common=r;}
        if(y==top)common&=r;
    }
    return (common&p)==p;
}
bool necessary(){
    for(int d : {0,1<<a}){if(!p||possible(-1,0,d))return true;
    for(int j=0;j<v;j++)if(possible(-1,0,d|(1<<j)))return true;
    for(int j=0;j<m;j++)for(int i=0;i<2;i++)if(possible(j,i,d))return true;}
    return false;
}
void run(int part){
    while(cin>>row>>v>>a>>p>>lower){
        assert(v>=2&&v<=7&&0<=a&&a<v);
        m=v+3;
        for(int j=0;j<m;j++){
            int c;assert(cin>>c);u[j]=c/10;w[j]=c%10;
            assert(0<=u[j]&&u[j]<=w[j]&&w[j]<v);
        }
        x=a;seed=17+(++counter);
        if((counter-1)%12!=part)continue;
        for(int b=0;b<(1<<m);b++){
            int bias=0;
            for(int j=0;j<m;j++){h[j]=(b>>j&1)+2*(u[j]==w[j]);bias+=(h[j]+1)/2;}
            if(!necessary())continue;
            same=!p||possible(-1,0,0)||possible(-1,0,1<<a);
            int mx=0;
            for(int r=0;r<(1<<v);r++){
                int y=popcount(unsigned(r));
                for(int j=0;j<m;j++)y-=((r>>u[j]&1)+(r>>w[j]&1)+(h[j]&1)>=2);
                mx=max(mx,y);
            }
            patterns++;
            visit((1<<m)-1,mx+bias);
        }
        cerr<<"row "<<row<<" no "<<counter<<" patterns "<<patterns
            <<" plays "<<plays<<" attempts "<<attempts<<" peak "<<peak<<" maxWeak "<<maxWeak
            <<" bases "<<bases<<" arms "<<armChecks<<" failures "<<armFails<<" Y "<<yFails<<endl;
    }
    assert(cin.eof()&&counter==66);
    cout.flush();
}
}
#ifndef TWIN_LIBRARY
int main(int argc,char **argv){
    assert(argc==2);
    int part=stoi(argv[1]);
    assert(0<=part&&part<12);
    outside::run(part);
}
#endif
