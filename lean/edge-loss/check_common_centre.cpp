// CommonCentre.md. Two adjacent near endpoints may act as a single
// branch at the centre. Alternate treatment of two and four such arms
// at the first vacancy uses the explicit occupancy of the centre.
#define CHECK_SPLIT_JOIN
#include "check_split_join.cpp"

namespace common_centre {
using namespace split_join;
using outer_join::outside;
using outer_join::with_mate;

Kids cat(Kids v,const Kids& w){
    v.insert(v.end(),w.begin(),w.end());
    return v;
}

// On a cut with an opening on the lower side, words are read
// from the *upper* side. Directions are exchanged, in the same order.
char reverse_letter(char c){
    if(c=='S')return 'D';
    if(c=='D')return 'S';
    if(c=='R')return 'U';
    check(c=='U');
    return 'R';
}

struct Together {
    bool opening;
    using State=array<int,3>;
    set<State> seen;


    // The two right-hand words describe the two original arms.
    // The left-hand word describes the combined arm at h.
    void visit(int t,int i,int j){
        if(t<0||i<0||j<0||!seen.insert({t,i,j}).second)return;
        auto append=[](int w,char c,bool rev){
            return c?code(words[w]+(rev?reverse_letter(c):c)):w;
        };
        auto add=[&](char a,char b,char c){
            visit(append(t,a,opening),append(i,b,opening),append(j,c,false));
        };
        for(char a:{'S','R','U','D'}){
            add(a,a,0);
            add(a,0,a);
        }
        add('U','S','S');
        add('D','S','R');
        add('D','R','S');
        add(0,'U','R');
        add(0,'R','U');
        add(0,'D','S');
        add(0,'S','D');
    }

    explicit Together(bool open):opening(open){
        visit(0,0,0);
        cout<<"word triples "<<seen.size()<<" opening "<<opening<<endl;
    }
    bool has(const Table& a,int row)const{
        for(int i=0;i<D;i++)if(a.cells[row*D+i]!=none)return true;
        return false;
    }
    Table combine(const Table& v,const Table& w)const{
        check(v.tag==B&&w.tag==B);
        Table out(B);
        // No reservations on either upper edge of a combined arm.
        vector<State> active;
        for(auto& s:seen)if(has(v,s[1])&&has(w,s[2]))active.push_back(s);
        for(auto [t,i,j]:active)for(auto [u,k,l]:active){
            int p=v.cells[D*i+k],q=w.cells[D*j+l];
            if(p==none||q==none)continue;
            out.cells[D*t+u]=max(out.cells[D*t+u],p+q);
        }
        return out;
    }
};

struct PairTypes {
    set<Kids> failed;
    Kids weak;
    Ends first,preferred;

    void build(const Together& full_pair,const Ends& blank,const Kids& ids){
        Together open(true);
        // Fix one full lower bound for each joint representative.
        Kids labels;
        for(auto& v:blank){
            auto i=find_if(ids.begin(),ids.end(),[&](int k){return v.up.above(T[k]);});
            check(i!=ids.end());
            labels.push_back(*i);
        }
        int n=0,priority=0;
        for(int i=0;i<int(blank.size());i++)for(int j=i;j<int(blank.size());j++){
            ++n;
            auto& x=blank[i];
            auto& y=blank[j];
            Virt v;
            v.up=full_pair.combine(x.up,y.up);
            v.down=open.combine(x.down,y.up);
            plus_table(v.down,open.combine(y.down,x.up),0);
            // No simultaneous opening of the centre and the pair.
            v.down.cells[0]=none;
            keep(first,v);
            auto [l,r]=minmax(labels[i],labels[j]);
            if(failed.count({l,r})){
                ++priority;
                keep(preferred,v);
            }
        }
        cout<<"paired arms "<<n<<" kept "<<first.size()<<" priority "<<priority
            <<" kept "<<preferred.size()<<endl;
        check(!first.empty()&&!preferred.empty());
    }
};

// K arms in K/2 pairs. The mate of arm i has index i xor 1.
// The centre starts and ends empty. A borrowed neighbour starts
// and ends occupied, and can depart and return at most once.
template<int K>
struct Close {
    static constexpr int size=[](){
        int n=1;
        for(int i=0;i<K;i++)n*=W;
        return n;
    }();
    array<int,K> place;
    int go[W][4];
    enum {s,r,u,d};
    vector<bool> seen,done;
    int used=0,legal=0;
    Close():seen(6*size,false),done(size,false){
        place[0]=1;
        for(int i=1;i<K;i++)place[i]=place[i-1]*W;
        for(int i=0;i<W;i++)for(int k=0;k<4;k++)go[i][k]=code(words[i]+"SRUD"[k]);
        visit(0,0,0);
        cout<<"arms "<<K<<" states "<<used<<" records "<<legal<<endl;
    }
    void visit(int h,int j,int tuple){
        int key=(h+2*j)*size+tuple;
        if(seen[key])return;
        seen[key]=true;
        ++used;
        if(!h&&j!=1&&!done[tuple]){
            done[tuple]=true;
            ++legal;
        }
        array<int,K> q;
        for(int i=0;i<K;i++)q[i]=tuple/place[i]%W;
        auto add=[&](int hp,int jp,int i,int a,int k=-1,int b=0){
            int t=go[q[i]][a];
            if(t<0)return;
            int v=tuple+(t-q[i])*place[i];
            if(k>=0){
                int l=go[q[k]][b];
                if(l<0)return;
                v+=(l-q[k])*place[k];
            }
            visit(hp,jp,v);
        };
        for(int i=0;i<K;i++){
            if(!h){
                add(1,j,i,u);
                add(1,j,i,s,i^1,s);
            }else{
                add(0,j,i,d);
                if(j==0)add(0,1,i,r);
                if(j==1)add(0,2,i,s);
                for(int k=0;k<K;k++)if(k!=i)add(0,j,i,s,k,r);
            }
            add(h,j,i,u,i^1,r);
            add(h,j,i,d,i^1,s);
        }
    }
    // Maximise a sum over two legal tuples. Replace one play
    // coordinate at a time and charge the corresponding full table.
    int value(const Kids& ids)const{
        check(ids.size()==K);
        vector<int> cur(size,none),next(size,none);
        for(int i=0;i<size;i++)if(done[i])cur[i]=0;
        for(int j=0;j<K;j++){
            fill(next.begin(),next.end(),none);
            auto& cell=T[ids[j]].cells;
            for(int l=0;l<size;l++)if(cur[l]!=none){
                int i=l/place[j]%W;
                for(int x=0;x<W;x++)if(cell[i*D+x]!=none){
                    int k=l+(x-i)*place[j];
                    next[k]=max(next[k],cur[l]+cell[i*D+x]);
                }
            }
            cur.swap(next);
        }
        int m=none;
        for(int i=0;i<size;i++)if(done[i])m=max(m,cur[i]);
        return m;
    }
};

void remaining(const Together& pair,const Kids& ids,PairTypes& kinds){
    Close<2> two;
    auto& bad=kinds.failed;
    auto& weak=kinds.weak;
    int input=0;
    for(int i:ids)for(int j:ids)if(i<=j){
        ++input;
        if(two.value({i,j})>=0)continue;
        bad.insert({i,j});
        retain(weak,pair.combine(T[i],T[j]));
    }
    cout<<"pairs "<<input<<" not closed "<<bad.size()<<" kept "<<weak.size()<<endl;
    Close<4> four;
    int tried=0;
    for(auto& x:bad)for(auto& y:bad)if(x<=y){
        ++tried;
        check(four.value(cat(x,y))>=0);
    }
    cout<<"double pairs closed "<<tried<<endl;
}

struct Hub:Test {
    int spare;
    Hub(){
        // Temporarily borrow one occupied neighbour of the centre.
        // It is restored in each play. It has no score or charge here.
        Table t(A);
        for(int i:{0,code("SR")})for(int j:{0,code("SR")})
            t.cells[i*D+j]=0;
        spare=save(t);
    }
    bool closes(Kids x){
        if(loop(x)>=0)return true;
        if(x.size()>2)return false;
        x.push_back(spare);
        return loop(x)>=0;
    }
    // Check every multiset of three having no reducible singleton
    // or pair. In fact no such multiset occurs in the final checks.
    Lists residual(const Kids& ids){
        Lists z={{}};
        Kids weak;
        int tries=0,fail=0;
        for(int i:ids)if(!closes({i})){
            weak.push_back(i);
            z.push_back({i});
        }
        for(int i:weak)for(int j:weak)if(i<=j&&!closes({i,j})){
            z.push_back({i,j});
            for(int k:weak)if(j<=k&&!closes({j,k})&&!closes({i,k})){
                ++tries;
                fail+=!closes({i,j,k});
            }
        }
        cout<<"residual "<<ids.size()<<" weak "<<weak.size()<<" kept "<<z.size()
            <<" triples "<<tries<<" failed "<<fail<<endl;
        check(!fail);
        return z;
    }


    // In the two final exceptions at an isolated centre, move the
    // cut to the last unmarked arm. Test all joint representatives
    // whose full part dominates its chosen full representative.
    int moved,restored;
    void recut(const Kids& g,const Ends& first,const Ends& blank){
        check(!g.empty()&&g.size()<=2);
        auto start=endpoint(A,g);
        for(auto& u:first)if(!plain(u,start)){
            ++moved;
            auto t=g;
            t.back()=save(u.up);
            auto centre=endpoint(A,t);
            int n=0;
            for(auto& v:blank)if(v.up.above(T[g.back()])){
                check(plain(v,centre));
                ++n;
            }
            check(n);
            restored+=n;
        }
    }

    // One bit per mate. First try every nonempty reduction.
    // Without a mate and without remaining children, disallow loans.
    void batch(int q,bool ext,const Ends& first,const Ends& blank,
               const Lists& input,const set<Kids>& movable){
        using Bits=unsigned long long;
        auto mates=ext?mate[q]:Kids{-1};
        check(!mates.empty()&&mates.size()<64);
        Bits mask=(1ULL<<mates.size())-1;
        vector<Context> tests;
        for(auto& v:first)tests.emplace_back(q==B?outside(v):v);
        map<Kids,Bits> store;
        map<Kids,bool> reductions;
        int trials[5]={};
        auto test=[&](auto&& self,const Kids& x)->Bits{
            auto it=store.find(x);
            if(it!=store.end())return it->second;
            int n=int(x.size());
            check(n<=5);
            Bits ok=0;
            for(int m=1;m<(1<<n)&&ok!=mask;m++){
                Kids a,b;
                for(int j=0;j<n;j++)(m>>j&1?a:b).push_back(x[j]);
                if(a.size()>3)continue;
                bool can;
                if(!ext&&b.empty())can=loop(a)>=0;
                else{
                    if(!reductions.count(a))reductions[a]=closes(a);
                    can=reductions.at(a);
                }
                if(can)ok|=self(self,b);
            }
            if(ok!=mask){
                check(n+ext<=4);
                for(int j=0;j<int(mates.size());j++)if(!(ok>>j&1)){
                    auto t=ext?prepend(mates[j],x):x;
                    auto h=with_mate(q,t);
                    if(q==B)h=outside(h);
                    ++trials[n];
                    if(all_of(tests.begin(),tests.end(),[&](auto& v){return v.ok(h);}))
                        ok|=1ULL<<j;
                }
            }
            store[x]=ok;
            return ok;
        };
        moved=restored=0;
        for(auto& g:input){
            Bits z=test(test,g);
            if(z!=mask){
                check(q==A&&!ext&&movable.count(g));
                recut(g,first,blank);
            }
        }
        cout<<"centre "<<name(q)<<" mates "<<mates.size()<<" inputs "<<input.size()
            <<" checked "<<store.size()<<" direct";
        for(int a:trials)cout<<" "<<a;
        cout<<" moved "<<moved<<" restored "<<restored<<endl;
    }

    void run(){
        Together pair(false);
        auto blank=extend(B,bare),near=join(B,anchors,bare);
        auto b=full(blank),n=full(near);
        cout<<"blank "<<blank.size()<<" full "<<b.size()<<" near full "<<n.size()<<endl;
        PairTypes kinds;
        remaining(pair,b,kinds);
        kinds.build(pair,blank,b);
        for(int q:{A,B})for(bool ext:{false,true})if(q==A||ext){
            Kids normal=ext?(q==A?P[B]:collect({A,B})):Kids{};
            auto loose=residual(cat(normal,n));
            Lists all,plus;
            set<Kids> movable;
            auto add=[&](const Kids& reserved,const Kids& other,bool allow_extra){
                auto t=cat(reserved,other);
                if(!ext&&other.empty())movable.insert(t);
                all.push_back(t);
                if(allow_extra)for(int k:kinds.weak)
                    plus.push_back(cat(reserved,prepend(k,other)));
            };
            // At least one unmatched near vertex. Keep one unmarked
            // arm. All others have distinct proximal designations.
            for(int i:b)for(auto& t:loose)add({i},t,true);

            // A perfect matching of near vertices. With a mate, no
            // additional arm is necessary. At an isolated centre,
            // ignore a second matching edge and retain both its arms.
            if(ext){
                for(auto& t:loose)add({},t,true);
            }else for(int i:b)for(int j:b)if(i<=j)
                add({i,j},{},kinds.failed.count({i,j}));
            batch(q,ext,kinds.first,blank,all,movable);
            batch(q,ext,kinds.preferred,blank,plus,{});
        }
    }
};
}

#ifndef CHECK_COMMON_CENTRE
int main(){
    induction();
    common_centre::Hub v;
    v.run();
}
#endif
