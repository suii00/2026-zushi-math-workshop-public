// Arbitrarily distant shared tree, with x on the core. See LongStation.md.
// Input one set of guaranteed tree profiles and all doubly marked kernels.
#include <numeric>
#include <fstream>
#include <string>
#include <cassert>
#define TWIN_LIBRARY
#include "check_twin_root.cpp"
// Kernels with distinct x and y, each fixed by the automorphisms.
namespace marked {
using namespace outside;
int y, lowerMask, flags, biasY;
long long total,active,by[4],distBranches;
using Perm=array<int,11>;
vector<Perm> perms;
void build_group(){
    int order[8]={0,1,2,3,4,5,6,7};
    perms.clear();
    do{
        if(order[x]!=x||order[y]!=y)continue;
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
void visit(int flex,int alpha);
void distance(int flex,int alpha){
    // Cases in which x,y are adjacent, or share a neighbor, are excluded.
    int nextX[8]{},nextY[8]{};
    for(int j=0;j<m;j++)if(!h[j]){
        if(u[j]==x)nextX[w[j]]=j+1;
        if(w[j]==x)nextX[u[j]]=j+1;
        if(u[j]==y)nextY[w[j]]=j+1;
        if(w[j]==y)nextY[u[j]]=j+1;
    }
    for(int i=0;i<v;i++)if(nextX[i]&&nextY[i]){
        for(int j:{nextX[i]-1,nextY[i]-1})if(flex>>j&1){
            h[j]+=2;distance(flex,alpha+1);h[j]-=2;flex^=1<<j;
        }
        return;
    }
    ++distBranches;
    visit(flex,alpha);
}
// Test the parity formula independently by ordinary independent-set recursion.
void check_alpha(int alpha,int flag){
    setup();
    Bits both=bit(n)-1;
    assert(exact(both)==alpha&&exact(both^bit(y))==alpha-biasY);
    int possible=0;
    for(int t:{0,1}){
        Bits s=t?both:both^bit(y);
        bool all=true;
        for(int i=0;i<v;i++)if((p>>i&1)&&exact(s^bit(i))==alpha-(t?0:biasY))all=false;
        if(all)possible|=1<<t;
    }
    assert(possible==flag);
}
void generate(int mod,int offset){
    assert(0<=offset&&offset<mod);
    while(cin>>row>>v>>a>>y>>p>>lowerMask){
        assert(v>=2&&v<=8&&0<=a&&a<v&&0<=y&&y<v&&y!=a);
        m=v+3;
        for(int j=0;j<m;j++){
            int c;assert(cin>>c);u[j]=c/10;w[j]=c%10;
            assert(0<=u[j]&&u[j]<=w[j]&&w[j]<v);
        }
        x=a;counter++;
        build_group();
        for(int b=0;b<(1<<m);b++){
            if(!first(b))continue;
            int bias=0,mx[2]={-1,-1},common[2]{};
            ++total;
            for(int i=0;i<m;i++){
                h[i]=b>>i&1;
                if(u[i]==w[i]||((u[i]==x&&w[i]==y)||(u[i]==y&&w[i]==x))||(!h[i]&&(lowerMask>>i&1)))h[i]+=2;
                for(int j=0;j<i;j++)if(u[i]==u[j]&&w[i]==w[j]&&!h[j]&&!h[i])h[i]=2;
                bias+=(h[i]+1)/2;
            }
            for(int r=0;r<(1<<v);r++){
                int value=popcount(unsigned(r));
                for(int j=0;j<m;j++)value-=((r>>u[j]&1)+(r>>w[j]&1)+(h[j]&1)>=2);
                for(int t=(r>>y)&1;t<=1;t++){
                    if(value>mx[t]){mx[t]=value;common[t]=r;}
                    else if(value==mx[t])common[t]&=r;
                }
            }
            biasY=mx[1]-mx[0];
            assert(0<=biasY&&biasY<=1);
            flags=0;
            for(int t=0;t<=1;t++)if((common[t]&p)==p)flags|=1<<t;
            if(total%mod==offset)check_alpha(bias+mx[1],flags);
            if(!flags)continue;
            ++active;++by[flags];
            if(active%mod!=offset)continue;
            seed=128+(unsigned int)active;
            distance((1<<m)-1,bias+mx[1]);
        }
    }
    assert(cin.eof()&&counter==492&&total==303342&&active==63655);
    assert(by[1]==1047&&by[2]==416&&by[3]==62192);
    cout<<"records "<<counter<<" parity "<<total<<" active "<<active<<" flags "<<by[1]<<" "<<by[2]<<" "<<by[3]<<" base "<<distBranches<<endl;
}
} // namespace marked


namespace marked {
using Row=array<int,32>;
struct Scores{
    vector<Row> rows,original;
    Wide yes[32][128];
    Wide all;
    void add(const Row &r){
        original.push_back(r);
        for(const auto &z:rows)if(le(z,r))return;
        erase_if(rows,[&](const Row &z){return le(r,z);});
        rows.push_back(r);
    }
    static bool le(const Row &s,const Row &t){
        for(int i=2;i<32;i++)if(s[i]>t[i])return false;
        return true;
    }
    void finish(){
        assert(!rows.empty()&&rows.size()<=120);
        for(const auto &r:original)
            assert(any_of(rows.begin(),rows.end(),[&](const Row &z){return le(z,r);}));
        all=(Wide(1)<<rows.size())-1;
        for(int i=2;i<32;i++)for(int j=0;j<128;j++){
            yes[i][j]=0;
            for(int k=0;k<(int)rows.size();k++)
                if(rows[k][i]+j>=64)yes[i][j]|=Wide(1)<<k;
        }
    }
    Wide cover(int slot,int margin)const{
        assert(2<=slot&&slot<32);
        return margin < -64 ? 0 : yes[slot][min(margin+64,127)];
    }
};
Scores tables[2][4];
string words[16];
void input(const char *file){
    ifstream t(file);
    int size,peg,missing,width,count,tmp;
    assert(t>>size>>peg>>missing>>width>>count);
    assert(size==1&&peg==5&&missing==-1000&&width==16&&count==270);
    for(auto &a:words)assert(t>>a);
    const string expected[]={"-","D","U","DC","DD","DL","DU","UC","UD","UL","DLC",
                             "UCC","UCD","UCL","UCU","UCUC"};
    assert(equal(begin(words),end(words),begin(expected)));
    for(int i=0;i<12;i++)assert(t>>tmp);
    for(int k=0;k<count;k++){
        int marked;Row r{};
        assert(t>>marked);assert(marked==0||marked==1);
        for(auto &a:r)assert(t>>a);
        for(int i=0;i<6;i++)assert(t>>tmp);
        for(int b:{0,1}){
            Row s=r;
            for(int i=1;i<16;i++){
                int bonus=5*max(marked,b)-6;
                for(char c:words[i])bonus+=c=='D'?5:c=='U'?10:c=='C'?-5:0;
                for(int e:{0,1})if(s[2*i+e]!=missing)s[2*i+e]+=bonus;
            }
            for(int f=1;f<=3;f++)if(f>>marked&1)tables[b][f].add(s);
        }
    }
    for(auto &a:tables)for(int f=1;f<=3;f++){
        a[f].finish();
        cout<<" "<<a[f].rows.size();
    }
    cout<<endl;
}

struct Record{
    unsigned char trace[72]{};
    int len=0,start=-1,word=-1,support=0,star=0,once=0,any=0;
    Bits end=0;
};
Bits nbr[64];
Wide regular,ySingle,singleEnds[64];
Move direct[128];
int sizeMoves;
void initialize(){
    prepare();
    assert(x!=y&&n<=60&&q<64&&nm+deg[y]<128);
    ySingle=0;
    for(int i=0;i<n;i++){
        nbr[i]=0;
        for(int j=0;j<deg[i];j++)nbr[i]|=bit(adj[i][j]);
        singleEnds[i]=0;
    }
    assert(!(nbr[x]&nbr[y])&&!(nbr[x]&bit(y)));
    regular=((Wide(1)<<nm)-1)&~middle[y]&~endpt[y];
    copy_n(moves,nm,direct);
    sizeMoves=nm;
    for(int j=0;j<deg[y];j++){
        int a=adj[y][j];
        Wide w=Wide(1)<<sizeMoves;
        ySingle|=w;singleEnds[a]=w;
        direct[sizeMoves++]={y,a,-1,bit(a),bit(idx[y][j])};
        usingedge[idx[y][j]]|=w;
    }
}

long long trials=0,goodAttempts=0;
bool tryword(int i, int id,int start,int flex,Record &sol){
    ++trials;
    sol.word=id;sol.start=start;
    Move open=start<0?Move{x,-1,-1,bit(x),0}:opening[start];
    Bits s=(bit(n)-1)^bit(y)^open.vertices;
    Wide mid=~(middle[x]|middle[y]),diff=endpt[x]^endpt[y],ones=ySingle;
    if(start>=0){
        mid&=~middle[open.s1];diff^=endpt[open.s1];ones^=singleEnds[open.s1];
    }
    int length=1,wordpos=0,len=(int)words[id].size();
    Bits used=open.edges,many=0;
    Wide virgin=start<0?~Wide(0):~usingedge[countr_zero(open.edges)];
    for(;;){
        Wide legal=regular&mid&diff,events=0;
        if(wordpos<len){
            char next=words[id][wordpos];
            events=next=='U'?(ySingle^ones):next=='L'?ones:
                next=='C'?(mid&diff&endpt[y]):((mid&~diff&endpt[y])|(diff&middle[y]));
            if(!legal&&!events)return false;
        }else if(!legal)break;
        unsigned int r=rnd();
        Wide opts=events&&(!legal||(r&7)<6)?events:legal;
        if(i%8<7&&(opts&virgin))opts&=virgin;
        int j=countr_zero(opts);
        if((r&8)&&(opts&(opts-1)))j=127-countl_zero(opts);
        if((r&16)&&(opts&(opts-1)))j=(r&8)?127-countl_zero(opts^(Wide(1)<<j)):countr_zero(opts&(opts-1));
        assert(j<sizeMoves);
        if(events>>j&1)wordpos++;
        assert(length<(int)size(sol.trace));
        sol.trace[length++]=static_cast<unsigned char>(j);
        auto z=direct[j];
        Bits flip=z.vertices&~bit(y);
        s^=flip;
        for(Bits b=flip;b;b&=b-1){
            int a=countr_zero(b);
            mid^=middle[a];diff^=endpt[a];ones^=singleEnds[a];
        }
        virgin&=~usingedge[countr_zero(z.edges)];
        virgin&=~usingedge[63-countl_zero(z.edges)];
        many|=z.edges&used;used|=z.edges;
    }
    for(Bits b=s;b;b&=b-1)if(nbr[countr_zero(b)]&s)return false;
    ++goodAttempts;
    sol.end=s;sol.len=length;
    int sup=0,star=0;
    for(int k=0;k<length;k++){
        auto z=k==0?open:direct[sol.trace[k]];
        if(s&bit(z.b))continue;
        for(Bits b=z.edges&~many;b;b&=b-1){
            int e=1<<seg[countr_zero(b)];
            if(z.b==y)star|=e;
            else sup|=e;
        }
    }
    int once=0,any=0;
    for(Bits b=used&~many;b;b&=b-1)once|=1<<seg[countr_zero(b)];
    for(Bits b=(bit(q)-1)&~used;b;b&=b-1)any|=1<<seg[countr_zero(b)];
    sol.once=once&flex;sol.any=(any|once)&flex;
    sol.support=sup&flex;sol.star=(sup|star)&flex;
    return true;
}
// Rebuild the underlying graph using only the marked kernel and lengths.
// Never inspect the masks determining whether a candidate move is legal.
struct Audit{
    int id[64][64]{},left[64],right[64],road[64];
    void rebuild(){
        int count=0,fresh=v;
        for(int j=0;j<m;j++){
            int a=u[j];
            for(int i=0;i<=h[j];i++){
                int b=i<h[j]?fresh++:w[j];
                assert(a!=b&&id[a][b]==0&&count<64);
                left[count]=a;right[count]=b;road[count]=j;
                id[a][b]=id[b][a]=++count;
                a=b;
            }
        }
        assert(fresh==n&&count==q&&q==n+3&&n<=60);
        for(int r=0;r<n;r++){
            assert(deg[r]>=2);
            for(int j=0;j<deg[r];j++)assert(id[r][adj[r][j]]);
        }
    }
    void clear(){
        for(int e=0;e<q;e++){
            int a=left[e],b=right[e];
            id[a][b]=id[b][a]=0;
        }
    }

    void check(const Record &z,int flex)const{
        bool occ[64];
        fill_n(occ,n,true);
        occ[y]=false; // y is simulated by the tree, never tested here.
        int hits[64]{},pivot[64];
        auto use=[&](int a,int b){
            int e=id[a][b]-1;
            assert(e>=0);
            ++hits[e];pivot[e]=b;
        };
        occ[x]=false;
        if(z.start>=0){
            int a=opening[z.start].s1;
            assert(a!=y&&occ[a]);
            use(a,x);occ[a]=false;
        }
        int pos=0;
        auto emit=[&](char letter){
            assert(pos<(int)words[z.word].size()&&words[z.word][pos]==letter);
            ++pos;
        };
        for(int i=1;i<z.len;i++){
            auto mv=direct[z.trace[i]];
            int a=mv.s1,b=mv.b,c=mv.s2;
            use(a,b);
            if(c<0){
                assert(b==y);
                emit(occ[a]?'L':'U');
                occ[a]=!occ[a];
                continue;
            }
            assert(a!=c);
            use(c,b);
            if(b==y){
                emit('D');
                assert(occ[a]!=occ[c]);
                swap(occ[a],occ[c]);
            }else{
                assert(occ[b]);
                occ[b]=false;
                if(a==y||c==y){
                    int t=(a==y?c:a);
                    emit(occ[t]?'C':'D');
                    occ[t]=!occ[t];
                }else{
                    assert(occ[a]!=occ[c]);
                    swap(occ[a],occ[c]);
                }
            }
        }
        assert(pos==(int)words[z.word].size());
        Bits end=0;
        for(int i=0;i<n;i++)if(occ[i])end|=bit(i);
        assert(end==z.end);
        int once=0,any=0,good=0,star=0;
        bool neighbor=false;
        for(int e=0;e<q;e++){
            int a=left[e],b=right[e];
            assert(!occ[a]||!occ[b]);
            if((a==y&&occ[b])||(b==y&&occ[a]))neighbor=true;
            int flag=(1<<road[e])&flex;
            if(hits[e]<=1)any|=flag;
            if(hits[e]!=1)continue;
            once|=flag;
            if(!occ[pivot[e]]){
                star|=flag;
                if(pivot[e]!=y)good|=flag;
            }
        }
        assert(neighbor==bool(nbr[y]&z.end));
        assert(z.once==once&&z.any==any&&z.support==good&&z.star==star);
    }
};
Audit audit;
long long audited=0;
// Rescue a direct corner by solving the core without ever landing on y.
// Exactly one jump consumes y. This is a projected D, with y empty at
// the tree end. Extra D and U at x are allowed, each for one unit.
int rescues=0;
void supplement(Wide &need,const Scores &T,int alpha){
    assert(n<=20);
    struct Step{int a,b,c;};
    int full=(1<<n)-1;
    vector<int> queue{full},prev(full+1,-1),length(full+1);
    vector<Step> last(full+1);
    prev[full]=full;
    for(size_t head=0;head<queue.size();head++){
        int s=queue[head];
        int h=length[s];
        Wide gain=need&T.cover(3,n-5*(h+alpha-n));
        if(!gain)break;
        bool independent=true;
        for(int j=0;j<n;j++)if((s>>j&1)&&(nbr[j]&s))independent=false;
        if(independent&&!(s>>y&1)){
            vector<Step> seq;
            for(int t=s;t!=full;t=prev[t])seq.push_back(last[t]);
            reverse(seq.begin(),seq.end());
            assert((int)seq.size()==h);
            bool occ[64];
            fill_n(occ,n,true);
            int count=0;
            for(auto [a,b,c]:seq){
                assert(occ[b]);
                if(c<0){
                    assert(b==x);
                    if(a>=0)assert(a!=y&&occ[a]&&audit.id[a][x]);
                }else{
                    assert(a>=0&&occ[a]&&!occ[c]&&c!=y);
                    assert(audit.id[a][b]&&audit.id[b][c]);
                    count+=a==y||b==y;
                    occ[c]=true;
                }
                if(a>=0)occ[a]=false;
                occ[b]=false;
            }
            assert(count==1);
            for(int e=0;e<q;e++)assert(!occ[audit.left[e]]||!occ[audit.right[e]]);
            need&=~gain;
            ++rescues;
            return;
        }
        auto add=[&](int t,Step mv){
            if(prev[t]>=0)return;
            queue.push_back(t);
            length[t]=h+1;prev[t]=s;last[t]=mv;
        };
        if(s>>x&1){
            int r=s^(1<<x);
            add(r,{-1,x,-1});
            for(int j=0;j<deg[x];j++){
                int a=adj[x][j];
                if(s>>a&1)add(r^(1<<a),{a,x,-1});
            }
        }
        for(int j=0;j<nm;j++){
            int a=moves[j].s1,b=moves[j].b,c=moves[j].s2;
            if(!(s>>b&1))continue;
            if(s>>c&1)swap(a,c);
            if(!(s>>a&1)||(s>>c&1)||c==y)continue;
            add(s^(1<<a)^(1<<b)^(1<<c),{a,b,c});
        }
    }
}


long long corners=0,firstUse[16]{},extended=0;
int most=0;
struct Option{
    int slot,base,good,once,any;
    Record replay;
    bool checked;
    Wide pay(int required,const Scores &T)const{
        if(required&~any)return 0;
        int risk=required&~good;
        if(!risk)return T.cover(slot,base+2);
        int penalty=6*popcount(unsigned(risk))+3*popcount(unsigned(risk&~once));
        return T.cover(slot,base-penalty);
    }
    bool dominates(const Option &z)const{
        return slot==z.slot&&base>=z.base&&!(z.good&~good)&&!(z.once&~once)&&!(z.any&~any);
    }
};
constexpr int wordlist[]={1,2,1,7,2,1,4,5,1,2,6,8,7,2,1,9,1,7,2,5,11,2,1,8,3,10,12,13,14,15};
constexpr int limit=65536;
void visit(int flex,int alpha){
    ++corners;
    assert(v+accumulate(h,h+m,0)<=60);
    initialize();
    audit.rebuild();
    auto &T=tables[biasY][flags];
    Wide need=T.all,longNeed=need,medNeed=need,allNeed=need;
    int lock=0,medium=0;
    for(int j=0;j<m;j++){
        if(h[j]>=3&&(flex>>j&1))lock|=1<<j;
        if(h[j]>=2&&(flex>>j&1))medium|=1<<j;
    }
    vector<Option> list;
    auto take=[&](const Record &z,bool star,int charge=0){
        bool checked=false;
        int slot=2*z.word+int(star);
        int base=n-5*(z.len+alpha-n+charge);
        Wide got=T.cover(slot,base);
        if(need&got){
            audit.check(z,flex);checked=true;++audited;
            need&=~got;firstUse[z.word]++;
        }
        int support=star||charge?z.star:z.support;
        Option opt{slot,base,support,z.once,charge?z.once:z.any,z,checked};
        Wide lifted=opt.pay(lock,T);
        if(!lifted)return;
        longNeed&=~lifted;
        medNeed&=~opt.pay(medium,T);allNeed&=~opt.pay(flex,T);
        for(auto &z:list)if(z.dominates(opt))return;
        list.push_back(opt);
    };
    int i=0;
    for(;i<limit;i++){
        if(!need&&!longNeed&&(!allNeed||(i>=16&&(!medNeed||i>=40))))break;
        Record z;
        int id=wordlist[i%size(wordlist)];
        int start=(int)(rnd()%(deg[x]+1))-1;
        if(!tryword(i,id,start,flex,z))continue;
        if(!(z.end&nbr[y]))take(z,false);
        take(z,true);
        if((z.end&nbr[y])||z.star!=z.support)take(z,false,2);
    }
    most=max(most,i);
    if(need)supplement(need,T,alpha);
    if(need||longNeed){
        cerr<<"incomplete "<<row<<" "<<counter<<" "<<active<<" "<<n<<" "<<flex
            <<" "<<lock<<" "<<popcount(need)<<" "<<popcount(longNeed)<<" ";
        for(int j=0;j<m;j++)cerr<<h[j];
        cerr<<endl;
        abort();
    }
    // Seed only the order of attempts. All usable traces are replayed
    // before considering any cone of positive length increments.
    for(const auto &q:list)if(!q.checked){
        audit.check(q.replay,flex);++audited;
    }
    audit.clear();
    auto accepted=[&](int required){
        Wide rem=T.all;
        for(const auto&q:list)if(!(rem&=~q.pay(required,T)))return true;
        return false;
    };
    auto split=[&](auto &&self,int pending,int free)->void{
        int support=pending|lock;
        if(!accepted(support)){
            assert(pending&&!(pending&lock));
            for(int b=pending;b;b&=b-1)h[countr_zero(unsigned(b))]+=2;
            visit(free,alpha+popcount(unsigned(pending)));
            for(int b=pending;b;b&=b-1)h[countr_zero(unsigned(b))]-=2;
            return;
        }
        for(int level:{medium,flex&~medium})
        for(int b=free&~support&level;b;b&=b-1)if(accepted(support|(b&-b)))support|=b&-b;
        for(int left=free&~support;left;left&=left-1){
            int e=left&-left;
            self(self,pending|e,free);free^=e;
        }
    };
    split(split,0,flex);
    ++extended;
}
} // namespace marked
int main(int argc,char**argv){
    assert(argc==4);
    cout<<"profiles";
    marked::input(argv[1]);
    marked::generate(atoi(argv[2]),atoi(argv[3]));
    using namespace marked;
    assert(extended==corners);
    cout<<"corners "<<corners<<" trials "<<trials<<" legal "<<goodAttempts
        <<" peak "<<peak<<" extra "<<rescues<<" audited "<<audited<<" max_trials "<<most<<endl;
    cout<<"direct";
    for(auto k:firstUse)cout<<" "<<k;
    cout<<endl;
}
