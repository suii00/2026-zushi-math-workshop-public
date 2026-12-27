// Two leaves with the root on the core. See TwinCore.md.
#define TWIN_LIBRARY
#include "check_twin_root.cpp"
namespace inner {
using namespace outside;
struct Ban{
    int removed,segment,left,right;
    int f[128]{};
};
bool both(){
    if(!p)return true;
    vector<Ban> choices;
    choices.push_back({0,-1,0,0});
    for(int j=0;j<v;j++)if(!(p>>j&1))choices.push_back({1<<j,-1,0,0});
    for(int i=0;i<m;i++)for(int t=0;t<2;t++)choices.push_back({0,i,t,1^t^(h[i]&1)});
    vector<int> extra;
    for(int i=0;i<m;i++)for(int t=0;t<2;t++){
        extra.push_back(int(choices.size()));
        choices.push_back({0,i,t,t^(h[i]&1)});
    }
    int basis[128]={};
    for(int r=0;r<(1<<v);r++){
        int penalty[14]={};
        basis[r]=popcount(unsigned(r));
        for(int i=0;i<m;i++){
            penalty[i]=((r>>u[i]&1)+(r>>w[i]&1)+(h[i]&1)>=2);
            basis[r]-=penalty[i];
        }
        for(auto &z:choices)if(z.segment>=0){
            int i=z.segment;
            z.f[r]=penalty[i]-(r>>u[i]&z.left)-(r>>w[i]&z.right);
        }
    }
    auto can=[&](const Ban &b,const Ban &c){
        int value=-100,common=0;
        int omit=b.removed|c.removed;
        for(int r=0;r<(1<<v);r++)if(!(r&omit)){
            int y=basis[r]+b.f[r]+c.f[r];
            if(y>value){value=y;common=r;}
            if(y==value)common&=r;
        }
        return (common&p)==p;
    };
    int size=int(choices.size());
    for(int j=0;j<size;j++){
        if(can(choices[0],choices[j]))return true;
        if(j>=size-int(extra.size()))continue;
        for(int i=1;i<j;i++){
            if(choices[i].segment>=0&&choices[i].segment==choices[j].segment)continue;
            if(can(choices[i],choices[j]))return true;
        }
    }
    return false;
}
using Perm=array<int,10>;
vector<Perm> perms;
void build_group(){
    int order[7]={0,1,2,3,4,5,6};
    perms.clear();
    do{
        if(order[x]!=x)continue;
        Perm map{};
        auto rec=[&](auto&& self,int i,int left)->void{
            if(i==m){perms.push_back(map);return;}
            int l=order[u[i]],r=order[w[i]];
            if(l>r)swap(l,r);
            for(int j=0;j<m;j++)if((left>>j&1)&&l==u[j]&&r==w[j]){
                map[i]=j;self(self,i+1,left^(1<<j));
            }
        };
        rec(rec,0,(1<<m)-1);
    }while(next_permutation(order,order+v));
    assert(!perms.empty());
}
bool first(int b){
    for(const auto &perm:perms){
        int c=0;
        for(int i=0;i<m;i++)if(b>>i&1)c|=1<<perm[i];
        if(c<b)return false;
    }
    return true;
}
Bits neighbor[64];
void build(){
    prepare();
    for(int i=0;i<n;i++){
        neighbor[i]=0;
        for(int j=0;j<deg[i];j++)neighbor[i]|=bit(adj[i][j]);
    }
}
int mode;
void strategy(int i,int flex,int alpha,Proof &z){
    attempts++;
    bool D=i%(deg[x]+1)==0;
    z.start=D?-1:(i+deg[x]-1)%deg[x];
    Move start=D?Move{x,-1,-1,bit(x),0}:opening[z.start];
    Bits mask=(bit(n)-1)^start.vertices;
    Wide mid=~middle[x],different=endpt[x];
    if(!D){mid^=middle[start.s1];different^=endpt[start.s1];}
    Bits used=start.edges,many=0;
    int variant=mode>=0?mode:int(rnd()%8);
    bool prefer=true;Wide trail=0;
    Wide virgin=D?~Wide{0}:~usingedge[countr_zero(start.edges)];
    int k=1;
    while(Wide valid=mid&different){
        if(variant<6){
            if(variant<=4&&(valid&trail))valid&=trail;
            if(valid&virgin)valid&=virgin;
            if(variant==5&&(valid&trail))valid&=trail;
        }
        int j=countr_zero(valid);
        if(valid&(valid-1)){
            if(variant>=6){
                int best=-10000000;
                unsigned random=rnd();
                for(Wide opts=valid;opts;opts&=opts-1){
                    int l=countr_zero(opts);
                    const auto z=moves[l];
                    int a=z.s1,b=z.b,c=z.s2;
                    if(!(mask&bit(a)))swap(a,c);
                    int gain=popcount(neighbor[a]&mask)+popcount(neighbor[b]&mask)-popcount(neighbor[c]&mask)+int((neighbor[a]>>c)&1);
                    int v=(virgin>>l)&1;
                    int cur=2*gain+v+(variant==6?3*((neighbor[c]&mask)==bit(b)):variant==7?3*int((trail>>l)&1):-2*(deg[a]>2));
                    int score=cur*64+int(random&255);
                    random=random*1664525+1013904223;
                    if(score>best){best=score;j=l;}
                }
            }else{
            unsigned int r=rnd();
            if(i%8<7&&(r&3)==1)j=127-countl_zero(valid^(Wide(1)<<(127-countl_zero(valid))));
            else if(r&1)j=127-countl_zero(valid);
            else if(r&2)j=countr_zero(valid&(valid-1));
            }
        }
        auto w=moves[j];
        if(prefer)virgin&=~(usingedge[countr_zero(w.edges)]|usingedge[63-countl_zero(w.edges)]);
        z.trace[k++]=static_cast<unsigned char>(j);
        trail=endpt[w.b]|endpt[(mask&bit(w.s1))?w.s1:w.s2];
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

// Use the first principal move as U on most trials. The least successful
// branch only forces more explicit tests, never a claim of infeasibility.
using Count=long long;
int part;
constexpr int chunks=48;
Count cases,cores,lows,baseChecks,corners,noFork,noArms,armTests,armTried;
Count verifyCount,fastDirect,deepDirect;
int directPeak;
int ustart(int i){
    return i%12==11?i*(deg[x]+1):i/deg[x]*(deg[x]+1)+i%deg[x]+1;
}
int fee(int l){
    return 5*(l==1?2:l==2?1:l%2?3:2)-l;
}
int fee0(int l){
    return 5*(l==1?0:l<=3?1:2)-l;
}
struct Selected{
    Proof z;
    int raw;
    bool done=false;
    void approve(int alpha){
        if(done)return;
        ++verifyCount;
        z.verify(alpha);
        assert(raw==n-5*(z.len+alpha-n));
        done=true;
    }
};
struct Box{
    int mx=-100,high=-100,lock=0;
    Selected best,longer;
    Selected regions[80],hands[96];
    int len=0,number=0;
    Bits common=~Bits(0);
    void retain(const Proof &z,int raw,bool coverage){
        if(raw>mx){mx=raw;best={z,raw};}
        if(raw>=12&&number<96){
            if(raw>=18)common&=z.mask;
            hands[number++]={z,raw};
        }
        if(!coverage||raw<0||(lock&~z.support))return;
        if(raw>high){high=raw;longer={z,raw};}
        if(raw<22)return;
        for(int i=0;i<len;i++)if((z.support&~regions[i].z.support)==0)return;
        for(int i=0;i<len;)if((regions[i].z.support&~z.support)==0)regions[i]=regions[--len];else ++i;
        if(len<80)regions[len++]={z,raw};
    }
};
// Add an auxiliary arm ending in a new retained vertex. The old internal
// vertices shift by one. A second arm can use the standard 'armed' field.
void directGraph(int b,int i,int l,int j,int r,int stem,int alpha){
    if(b+l+r<16)return;
    if(b+l+r>61){
        cerr<<"big "<<counter<<" "<<b<<" "<<i<<" "<<l<<" "<<j<<" "<<r<<" "<<stem<<endl;exit(1);
    }
    ++fastDirect;directPeak=max(directPeak,b+l+r);
    u[m]=i+(i>=v);w[m]=v;h[m]=l-1;
    a=stem?b+stem:j+(j>=v);
    ++v;++m;armed=r;
    build();assert(n==b+l+r&&a<n-r);
    int bound=alpha+(l+1)/2+(r+1)/2;
    bool ok=false;
    for(int k=0;k<4096;k++){
        if(k==96)bound=exact(bit(n)-1);
        Proof z{};
        strategy(ustart(k),0,bound,z);
        if(n-5*(z.len+bound-n)>=0){
            z.verify(bound);ok=true;break;
        }
    }
    if(!ok){
        ++deepDirect;
        if(n>22){cerr<<"deep "<<counter<<" "<<n<<endl;exit(1);}
        best.assign(bit(n),-1);
        assert(extra(bit(n)-1,n+n/5-bound));
    }
    --m;--v;a=x;armed=0;
}

struct Arm{
    int highest=-100;
    Bits empty=0;
    void test(int core,int i,int l,int alpha){
        if(highest>=0)return;
        assert(core+l<=61);
        ++armTests;armed=l;a=i;build();
        int upper=alpha+(l+1)/2;
        Proof bestPlay{};
        for(int k=0;k<96;k++){
            ++armTried;
            Proof z{};
            strategy(ustart(k),0,upper,z);
            int score=n-5*(z.len+upper-n);
            if(score>highest){highest=score;bestPlay=z;}
            if(score>=12)break;
            if(score>=6&&((~z.mask&~empty)&(bit(core)-1))){
                empty|=~z.mask;z.verify(upper);
                if(!((~empty)&(bit(core)-1)))break;
            }
        }
        if(highest>0)bestPlay.verify(upper);
        highest=max(0,highest); // theorem for one leaf
        armed=0;a=x;
    }
    bool covers(int i,int r) const {
        return highest>=fee(r)||bool((empty>>i)&1);
    }
};
constexpr int order[]={3,5,1,7,4,9,6,11,2,8,13,10,12,14};
void pairs(int b,int alpha,int margin,Bits* left,const int* vacant){
    Arm arm[64][15];
    ++noArms;
    for(int i=0;i<b;i++)for(Bits set=left[i];set;set&=set-1){
        int j=countr_zero(set);
        assert(i<j);
        for(int l:order){
            if(fee(l)+12<=margin)break;
            if(fee0(l)+12<=vacant[i])continue;
            for(int r:order){
                if(fee(l)+fee(r)<=margin||fee0(l)+fee(r)<=vacant[i])break;
                if(fee(l)+fee0(r)<=vacant[j]||b+l+r<16)continue;
                auto &s=arm[i][l], &t=arm[j][r];
                if(s.covers(j,r)||t.covers(i,l))continue;
                s.test(b,i,l,alpha);
                if(s.covers(j,r))continue;
                t.test(b,j,r,alpha);
                if(!t.covers(i,l))directGraph(b,i,l,j,r,0,alpha);
            }
        }
    }
}

void fork(int b,int alpha,int margin,Bits allow){
    ++noFork;
    for(Bits s=allow;s;s&=s-1){
        int i=countr_zero(s);
        directGraph(b,i,1,i,1,0,alpha);
        if(margin<7)for(int l=1;l<=14;l++)for(int r=l;r<=14;r++){
            if(l+r==2||fee(l)+fee(r)<=margin)continue;
            directGraph(b,i,l,i,r,0,alpha);
        }
        if(margin<11)for(int t=1;t<=27;t++)
            for(int l=1;l<=14;l++)for(int r=l;r<=14;r++){
                if(t+l+r+margin>=30)continue;
                directGraph(b,i,t+l,0,r,t,alpha);
            }
    }
}

void singles(Box &d,int alpha){
    ++baseChecks;
    int b=n;
    for(int i=0;i<96;i++){
        if(d.mx>=24||popcount(d.common)<=1)break;
        Proof z{};
        strategy(ustart(i),0,alpha,z);
        d.retain(z,n-5*(z.len+alpha-n),false);
    }
    int margin=max(1,d.mx);
    if(d.mx>=1)d.best.approve(alpha);
    if(margin>=24)return;
    Bits allow=(bit(b)-1)&~Bits(p),common=allow;
    for(int i=0;i<d.number;i++){
        auto& score=d.hands[i];
        if(score.raw<18||!(common&~score.z.mask))continue;
        score.approve(alpha);common&=score.z.mask;
        if(popcount(common)<=1)return;
    }
    if(margin>=16)for(int i=0;i<d.number;i++){
        auto& score=d.hands[i];
        if(score.raw<16)continue;
        Bits found=0;
        for(Bits z=common&score.z.mask;z;z&=z-1){
            int site=countr_zero(z);
            for(int j=0;j<deg[site];j++)
                if((neighbor[adj[site][j]]&score.z.mask)==bit(site)){found|=bit(site);break;}
        }
        if(found){score.approve(alpha);common&=~found;}
        if(popcount(common)<=1)return;
    }
    Bits left[64]{};
    int vacant[64];
    fill(vacant,vacant+b,-100);
    for(Bits z=common;z;z&=z-1)left[countr_zero(z)]=z&(z-1);
    bool any=popcount(common)>1;
    for(int k=0;k<d.number&&any;k++){
        auto &score=d.hands[k];
        Bits holes=common&~score.z.mask;
        if(!holes)continue;
        bool change=false;
        for(Bits zz=holes;zz;zz&=zz-1){
            int i=countr_zero(zz);
            if(vacant[i]<score.raw){vacant[i]=score.raw;change=true;}
            if(left[i]&holes){left[i]&=~holes;change=true;}
        }
        if(change){
            score.approve(alpha);
            any=false;
            for(int j=0;j<b;j++)if(left[j]){any=true;break;}
        }
    }
    if(margin<13)fork(b,alpha,margin,allow);
    if(any)pairs(b,alpha,margin,left,vacant);
}

void low(int flex,int alpha,int inherited){
    if(inherited>=24)return;
    ++lows;
    build();
    Box d;
    bool all=false;
    int required=inherited>=22?0:flex;
    for(int k=0;k<32;k++){
        Proof z{};
        strategy(ustart(k),required,alpha,z);
        int raw=n-5*(z.len+alpha-n);
        if(raw>=22&&z.support==required){
            z.verify(alpha);all=true;
        }
        d.retain(z,raw,false);
        if(d.mx>=24||popcount(d.common)<=1)break;
    }
    if(d.mx>=24)d.best.approve(alpha);else singles(d,alpha);
    if(all)return;
    for(int j=0;j<m;j++)if(flex>>j&1){
        h[j]+=2;
        low(flex,alpha+1,inherited+2);
        h[j]-=2;flex^=1<<j;
    }
}
void visit(int flex,int alpha);
void split(const Box& d,int flex,int must,int alpha){
    int top=0,win=-1,best=-1;
    int count=popcount(unsigned(must));
    for(int j=0;j<m;j++)if(h[j]>=2)top|=1<<j;
    for(int k=0;k<d.len;k++){
        const auto &z=d.regions[k].z;
        if(must&~z.support)continue;
        int keep=flex&z.support;
        if(keep==flex)return;
        int val=popcount(unsigned(keep))+16*popcount(unsigned(keep&top));
        if(val>win){win=val;best=keep;}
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
    build();++cores;
    Box d;
    for(int j=0;j<m;j++)if(h[j]>=4&&(flex>>j&1))d.lock|=1<<j;
    int limit=flex?8:4;
    for(int i=0;i<8192;i++){
        if(i>=limit&&(d.len||(i>=32&&!d.lock)||
           (d.high>=n-38&&((i>=48&&d.high>=18)||(i>=192&&d.high>=8)))))break;
        Proof z{};
        strategy(ustart(i),flex,alpha,z);
        int raw=n-5*(z.len+alpha-n);d.retain(z,raw,true);
        if(raw>=24&&z.support==flex)break;
    }
    if(d.len)for(int j=0;j<d.len;j++)d.regions[j].approve(alpha);
    else if(d.lock){assert(d.high>=0);d.longer.approve(alpha);}
    if(d.mx>=24)d.best.approve(alpha);else singles(d,alpha);
    if(d.len){
        if(flex)split(d,flex,0,alpha);
    }else{
        int allowed=d.lock,margin=d.high;
        for(int j=0;j<m;j++)if(allowed>>j&1){
            h[j]+=2;low(allowed,alpha+1,margin+2);h[j]-=2;allowed^=1<<j;
        }
        int left=flex&~d.lock;
        for(int i=0;i<m;i++)if(left>>i&1){
            assert(h[i]<=3);h[i]+=2;visit(flex,alpha+1);h[i]-=2;flex^=1<<i;
        }
    }
}
void process(int b,int alpha){
    ++cases;
    if((cases-1)%chunks!=part)return;
    ++corners;
    mode=-1;seed=27+cases;
    visit((1<<m)-1,alpha);
    cerr<<counter<<"/"<<b<<" corners "<<corners<<" cores "<<cores<<" low "<<lows<<" attempts "<<attempts
        <<" base "<<baseChecks<<" y "<<noFork<<" arm "<<noArms<<" first "<<armTests<<" trials "<<armTried<<" full "<<fastDirect<<" deep "<<deepDirect<<" peak "<<peak<<" direct "<<directPeak<<" verify "<<verifyCount<<endl;
}
void run(){
    int total=0,remaining=0;
    while(cin>>row>>v>>a>>p>>lower){
        assert(v>=2&&v<=7&&0<=a&&a<v);
        m=v+3;
        for(int j=0;j<m;j++){
            int c;assert(cin>>c);u[j]=c/10;w[j]=c%10;
            assert(0<=u[j]&&u[j]<=w[j]&&w[j]<v);
        }
        x=a;counter++;
        build_group();

        for(int b=0;b<(1<<m);b++){
            if(!first(b))continue;
            int bias=0;++total;
            for(int i=0;i<m;i++){
                h[i]=b>>i&1;
                if(u[i]==w[i]||(!h[i]&&(lower>>i&1)))h[i]+=2;
                for(int j=0;j<i;j++)if(u[i]==u[j]&&w[i]==w[j]&&!h[j]&&!h[i])h[i]=2;
                bias+=(h[i]+1)/2;
            }
            if(!both())continue;
            int mx=0;
            for(int r=0;r<(1<<v);r++){
                int y=popcount(unsigned(r));
                for(int j=0;j<m;j++)y-=((r>>u[j]&1)+(r>>w[j]&1)+(h[j]&1)>=2);
                mx=max(mx,y);
            }
            ++remaining;
            process(b,bias+mx);
        }

    }
    assert(cin.eof()&&counter==85&&total==18873&&remaining==5910);
    cout<<part<<" "<<corners<<" "<<cores<<" "<<lows<<" "<<attempts
        <<" "<<baseChecks<<" "<<noFork<<" "<<noArms<<" "<<armTests<<" "<<armTried
        <<" "<<fastDirect<<" "<<deepDirect<<" "<<peak<<" "<<directPeak<<" "<<verifyCount<<endl;
}
}
int main(int argc,char **argv){
 using namespace inner;
 assert(argc==2);part=stoi(argv[1]);assert(0<=part&&part<chunks);
 run();
}
