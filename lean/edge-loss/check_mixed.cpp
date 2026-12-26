// Two plays scored against one independent set, in a matched tree.
// See Mixed.md, BeyondCover.md and MatchedLeaves.md.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

constexpr int W=17, D=2*W, N=D*D, none=-100000;
const array<string,W> words={"","S","U","SR","UR","SD","UD","URU","SS","URUR","SRU","SU","US","SUR","URD","URR","URS"};

void check(bool b){
    if(!b)throw runtime_error("failed finite check");
}

int code(const string& s){
    auto i=find(words.begin(),words.end(),s);
    return i==words.end()?-1:int(i-words.begin());
}

bool leaves=false;
enum Mode { Branch, Loop, Root };
struct State {
    bool hole;
    string top;
    array<string,4> child{};
    auto operator<=>(const State&) const = default;
};
struct Record {
    int top,value;
    array<int,4> child{};
    auto operator<=>(const Record&) const = default;
};

// Project the moves containing x onto all incident edges. The root has
// no upper edge. Flags are added only after all incident moves are over.
struct Generator {
    int k;
    Mode mode;
    set<State> seen;
    array<set<Record>,2> out;

    void stop(const State& s){
        // Only a leaf of the matched tree may use the empty word at the upper edge.
        if(mode==Branch && k!=0 && s.top.empty())return;
        // Leaf slots: the odd child and, in the extended tree, the extra leaf.
        for(int i=leaves?2:1;i<k;i++)if(s.child[i].empty())return;
        if(mode==Loop && !s.hole)return;
        for(int side:{0,1}){
            // Type 0 belongs to the target independent set. Type 1 is outside it.
            Record r{code(s.top),s.hole?0:(side?-2:1)};
            for(int i=0;i<k;i++)r.child[i]=code(s.child[i]);
            out[side].insert(r);
            if(mode==Loop || side==int(s.hole))continue;
            if(mode==Branch){
                Record a=r;a.top+=W;out[side].insert(a);
            }
            for(int i=0;i<k;i++){
                Record b=r;b.child[i]+=W;b.value+=2;out[side].insert(b);
            }
        }
    }
    void visit(const State& s){
        if(code(s.top)<0)return;
        for(int i=0;i<k;i++)if(code(s.child[i])<0)return;
        if(!seen.insert(s).second)return;
        stop(s);
        auto next=[&](int i,char u,int j=-2,char v=' '){
            State t=s;t.hole=!t.hole;
            (i<0?t.top:t.child[i])+=u;
            if(j!=-2)(j<0?t.top:t.child[j])+=v;
            visit(t);
        };
        if(s.hole){
            if(mode==Branch)next(-1,'R');      // land at x over parent
            for(int i=0;i<k;i++)next(i,'U');   // land at x over child i
        }else{
            if(mode==Branch)next(-1,'S');
            for(int i=0;i<k;i++){
                next(i,'D');                   // leave x over child i
                if(mode==Branch){
                    next(i,'S',-1,'U');        // child i over x to parent
                    next(i,'R',-1,'D');        // parent over x to child i
                }
                for(int j=0;j<k;j++)if(i!=j)next(i,'S',j,'R');
            }
        }
    }
};

using Scripts=array<vector<Record>,2>;
const Scripts& scripts(int k,Mode mode){
    static map<pair<int,Mode>,Scripts> cache;
    check(0<=k && k<=4);
    auto key=make_pair(k,mode);
    if(!cache.count(key)){
        Generator g{k,mode,{},{}};
        g.visit(State{mode!=Branch,""});
        for(int i:{0,1})cache[key][i].assign(g.out[i].begin(),g.out[i].end());
    }
    return cache.at(key);
}


// Lower bounds on 9 * (sum of two scores) - 4 * vertex count,
// plus 48 for each tree matching edge within the complement.
// Count each such edge at its endpoint nearer the root.
// A rank-one array is a sum of a row and a column in the max-plus sense.
constexpr int COUPLE=48,extra_credit=30;
bool general=false;
constexpr int scale=9,cutoff=40,cap=40,units=4;
struct Rank{
    array<array<int,D>,2>a;
    Rank(){for(auto& x:a)x.fill(none);}
};
vector<Rank> R;
struct Table{
    int odd,tag; // parity on the matched tree, ignoring extra leaves
    array<int,N> cells;
    vector<int> decomp;
    Table(int p,int q):odd(p),tag(q){cells.fill(none);}
    int gain()const{return cells[0];}
    bool above(const Table&t)const{
        for(int i:{1*D+2,2*D+1,2*D+2,1*D+1,3*D+3,4*D+4,4*D+1,4*D+2,2*D+4,1*D+4,5*D+5,6*D+6,7*D+7}) if(cells[i]<t.cells[i])return false;
        for(int i=0;i<N;i++) if(cells[i]<t.cells[i]) return false;
        return true;
    }
    void add(const Rank&t){
        for(int i=0;i<D;i++)if(t.a[0][i]!=none){
            for(int j=0;j<D;j++)if(t.a[1][j]!=none){
                int z=t.a[0][i]+t.a[1][j];
                cells[i*D+j]=max(cells[i*D+j],z>=-cutoff ? min(z,cap) : none);
            }
        }
    }
    // Decompose the entire joint table. Start with its rows up to shifts.
    // Extend each row to a rectangle dominated by the joint table, then
    // keep enough rectangles for their pointwise maximum to recover it.
    void factor(){
        for(int i=0;i<D;i++){
            if(*max_element(cells.begin()+i*D,cells.begin()+(i+1)*D)==none)continue;
            bool found=false;
            for(int t:decomp){
                int d=none;bool ok=true;
                for(int j=0;j<D;j++){
                    int x=cells[i*D+j],y=R[t].a[1][j];
                    if((x==none)!=(y==none)){ok=false;break;}
                    if(x!=none){
                        if(d==none)d=x-y;
                        else if(d!=x-y){ok=false;break;}
                    }
                }
                if(ok){R[t].a[0][i]=d;found=true;break;}
            }
            if(!found){
                decomp.push_back(R.size());
                Rank r;r.a[0][i]=0;
                copy_n(cells.begin()+i*D,D,r.a[1].begin());R.push_back(r);
            }
        }
        vector<pair<int,int>> scores;
        for(int t:decomp){
            auto &r=R[t];int score=0;
            for(int i=0;i<D;i++){
                int c=100000;
                for(int j=0;j<D;j++)if(r.a[1][j]!=none){
                    int z=cells[i*D+j];
                    if(z==none){c=none;break;}
                    c=min(c,z-r.a[1][j]);
                }
                r.a[0][i]=c;
                if(c!=none)for(int j=0;j<D;j++)if(r.a[1][j]!=none&&c+r.a[1][j]==cells[i*D+j])++score;
            }
            scores.push_back({-score,t});
        }
        sort(scores.begin(),scores.end());decomp.clear();
        array<int,N>covered;covered.fill(none);
        for(auto [s,t]:scores){
            auto &r=R[t];bool improves=false;
            for(int i=0;i<D;i++)if(r.a[0][i]!=none)for(int j=0;j<D;j++)if(r.a[1][j]!=none){
                int v=r.a[0][i]+r.a[1][j];
                check(v<=cells[i*D+j]);
                if(v==cells[i*D+j] && covered[i*D+j]==none){improves=true;covered[i*D+j]=v;}
            }
            if(improves)decomp.push_back(t);
        }
        check(covered==cells);
    }
};
vector<Table>T;
int save(Table t){t.factor();T.push_back(t);return T.size()-1;}



// Independently recompute the full table whenever we retain a new
// representative. Iterate over pairs of local records directly.
void direct(const Table& a,const vector<int>& kids){
    int k=int(kids.size());
    array<vector<Record>,2> lists;
    for(int s:{0,1})for(auto& rec:scripts(k,Branch)[a.tag]){
        bool possible=true;
        for(int i=0;i<k;i++){
            auto& t=T[kids[i]];
            int v=rec.child[i];
            if(v>=W && t.tag==a.tag){possible=false;break;}
            bool found=false;
            for(int j=0;j<D;j++)if(t.cells[s?j*D+v:v*D+j]!=none){
                found=true;break;
            }
            if(!found){possible=false;break;}
        }
        if(possible)lists[s].push_back(rec);
    }
    array<int,N> cells;cells.fill(none);
    for(auto& x:lists[0])for(auto& y:lists[1]){
        int z=scale*(x.value+y.value)-units;
        if(!a.odd && a.tag && T[kids[0]].tag){
            check(general && T[kids[0]].odd);
            z+=COUPLE;
        }
        bool ok=true;
        for(int i=0;i<k;i++){
            int d=T[kids[i]].cells[x.child[i]*D+y.child[i]];
            if(d==none){ok=false;break;}
            z+=d;
        }
        if(ok&&z>=-cutoff){
            auto& c=cells[x.top*D+y.top];
            c=max(c,min(z,cap));
        }
    }
    check(a.cells==cells);
}

vector<int> pool[2][2];
// Treat a child as an edge of the scoring matching only when the
// two endpoint types differ. Both plays now target the same set.
// Use the same rank term in both plays before taking separate maxima.
Table joint(int q,const vector<int>& kids,Mode mode=Branch){
    int p=mode==Loop?0:1;

    for(int i:kids)p^=T[i].odd;
    Table a(p,q);
    int k=kids.size();
    vector<int> r(k);
    auto go=[&](auto&& self,int j)->bool{
        if(j>=0){
            for(int i:T[kids[j]].decomp){
                r[j]=i;
                if(self(self,j-1))return true;
            }
            return false;
        }
        Rank z;
        for(auto&rec:scripts(k,mode)[q]){
            int u=mode==Loop?0:scale*rec.value;
            if(mode!=Loop&&!p&&q&&T[kids[0]].tag)u+=COUPLE/2;
            bool legal=true;
            int pos[2]={u,u};
            for(int i=0;i<k;i++){
                int v=rec.child[i];
                if(v>=W&&T[kids[i]].tag==q){legal=false;break;}
                for(int g:{0,1})if(pos[g]!=none){
                    int d=R[r[i]].a[g][v];
                    if(d==none){pos[g]=none;continue;}
                    pos[g]+=d;
                }
                if(pos[0]==none&&pos[1]==none){legal=false;break;}
            }
            if(!legal)continue;
            for(int g:{0,1})if(pos[g]!=none){
                int &u=z.a[g][rec.top];u=max(u,pos[g]-units*(g==0&&mode!=Loop));
            }
        }
        a.add(z);
        if(mode==Loop)return a.gain()>=0;
        if(mode==Branch)for(int t:pool[p][q])if(a.above(T[t]))return true;
        return false;
    };
    go(go,k-1);
    return a;
}
void ins(Table s,const vector<int>& kids){
    auto& group=pool[s.odd][s.tag];
    for(int i:group)if(s.above(T[i]))return;
    erase_if(group,[&](int j){return T[j].above(s);});
    direct(s,kids);
    group.push_back(T.size());save(s);
}
int loop(vector<int> v){
    sort(v.begin(),v.end());
    static map<vector<int>,int> mem;
    if(!mem.count(v))mem[v]=joint(1,v,Loop).gain();
    return mem[v];
}

// Root x (type q) and its leaf u (type l). When u is an extra leaf,
// the caller replaces the charge for a matched-tree vertex by its bonus.
// In either play we may start with x vacant or with u vacant.
int root_score(int q,int l,const vector<int>& kids){
    int award=l?-2:1;
    int answer=none;
    for(int first:{0,1})for(int second:{0,1}){
        // zero: x hole, leaf u added as first child. one: leaf u hole.
        vector<Record> good[2];
        for(int s:{0,1}){
            int fl=s?second:first;
            int k=kids.size();
            static map<array<int,4>,vector<Record>> cache;
            auto key=array{q,l,k,fl};
            auto [it,created]=cache.try_emplace(key);
            auto &records=it->second;
            if(created)for(auto r:scripts(k+1-fl,fl?Branch:Root)[q]){
                int z=r.value;
                if(fl){
                    if(r.top==code("U"))z+=award;
                    else if(r.top==code("U")+W&&l&&!q)z+=award+2;
                    else if(r.top==code("UD")){}
                    else if(r.top==code("UD")+W&&q&&!l)z+=2;
                    else continue;
                }else{
                    int b=r.child[0];
                    if(b>=W){
                        if(!l||q||(b!=W&&b!=code("SR")+W))continue;
                        // Generator::stop already credited the reservation.
                        b-=W;
                    }
                    if(b==0||b==code("SR"))z+=award;
                    else if(b!=code("S"))continue;
                    for(int i=0;i<k;i++)r.child[i]=r.child[i+1];
                }
                r.value=z;records.push_back(r);
            }
            for(const auto&r:records){
                bool ok=true;
                for(int i=0;i<k&&ok;i++){
                    int v=r.child[i];
                    if(v>=W&&T[kids[i]].tag==q)ok=false;
                    if(!leaves)continue;
                    bool exists=false;
                    for(int j=0;j<D;j++)if(T[kids[i]].cells[s?j*D+v:v*D+j]!=none){
                        exists=true;break;
                    }
                    if(!exists)ok=false;
                }
                if(!ok)continue;
                good[s].push_back(r);
            }
        }
        for(auto a:good[0])for(auto b:good[1]){
            int z=scale*(a.value+b.value)-2*units+(q&&l?COUPLE:0);
            bool ok=true;
            for(int i=0;i<int(kids.size());i++){
                int d=T[kids[i]].cells[a.child[i]*D+b.child[i]];
                if(d==none){ok=false;break;}
                z+=d;
            }
            if(ok)answer=max(answer,z);
            if(leaves&&answer+extra_credit+units>=4)return answer;
        }
    }
    return answer;
}
void verify_roots(){
    for(int q:{0,1})for(int l:{0,1}){
        if((!q&&!l)||(!general&&l))continue;
        vector<int> e=pool[0][1];
        if(q)e.insert(e.end(),pool[0][0].begin(),pool[0][0].end());
        int cnt=0,pairs=0,min1=1000,min2=1000,min0=root_score(q,l,{});
        for(int x:e){
            cnt++;
            int a=root_score(q,l,{x});
            min1=min(min1,a);
            if(loop({x})>=0)continue;
            for(int y:e)if(x<=y&&loop({y})<0&&loop({x,y})<0){
                pairs++;
                int b=root_score(q,l,{x,y});
                min2=min(min2,b);
            }
        }
        check(min1>=-6 && min2>=-6);
        if(!q&&l){
            // When the centre has no other child left, restore a minimal
            // closed group. One child is covered by min1. For the edge
            // alone, start at the leaf and score the occupied centre.
            check(2*scale-2*units>=-6);
            int n2=0,n3=0,lo2=1000,lo3=1000;
            for(int i:e)if(loop({i})<0)for(int j:e)if(j>=i&&loop({j})<0){
                if(loop({i,j})>=0){
                    ++n2;lo2=min(lo2,root_score(q,l,{i,j}));continue;
                }
                for(int k:e)if(k>=j&&loop({k})<0&&loop({i,k})<0&&loop({j,k})<0){
                    ++n3;lo3=min(lo3,root_score(q,l,{i,j,k}));
                }
            }
            check(lo2>=-6 && lo3>=-6);
            cout<<"restored "<<n2<<" "<<n3<<" minima "<<lo2<<" "<<lo3<<endl;
        }else check(min0>=-6);
        if(general)cout<<q<<" "<<l<<" ";
        cout<<"root cases 1 "<<cnt<<" "<<pairs<<" minima "<<min0<<" "<<min1<<" "<<min2<<endl;
    }
}
// Attach at most one extra leaf per target vertex. It contributes
// 30 to the joint score and lies outside the matched vertex count.
void leaf_checks(){
    int cnt[4]={};
    for(int p:{0,1})for(int i:pool[0][p]){
        if(loop({i})>=0)++cnt[1];
        else if(loop({i,i})>=0)++cnt[2];
        else { check(loop({i,i,i})>=0); ++cnt[3]; }
    }
    cout<<"copies "<<cnt[1]<<" "<<cnt[2]<<" "<<cnt[3]<<endl;

    // Use an extra leaf at the root. The matched child is still required.
    vector<vector<int>> rest={{}};
    auto &e=pool[0][1];
    for(int i:e)if(loop({i})<0){
        rest.push_back({i});
        for(int j:e)if(i<=j&&loop({j})<0&&loop({i,j})<0)rest.push_back({i,j});
    }
    int n=0,lo=100;
    for(int i:pool[1][1])for(auto r:rest){
        r.insert(r.begin(),i);
        int v=root_score(0,1,r)+extra_credit+units;
        lo=min(lo,v);++n;
    }
    cout<<"extra root "<<rest.size()<<" "<<n<<" minimum "<<lo<<endl;
    check(lo>=4);
}
void run(){
    int extra=-1;
    if(leaves){
        Table v(0,1);
        for(int i:{0,1,3,W,3+W})for(int j:{0,1,3,W,3+W})
            v.cells[i*D+j]=extra_credit-2*scale*(int(i!=1)+int(j!=1));
        extra=save(v);
    }
    for(int q:{0,1})ins(joint(q,{}),{});
    if(leaves)ins(joint(0,{extra}),{extra});
    set<vector<int>> done;
    for(int round=1;;round++){
        int last=int(T.size()),fct=0;
        // The type-0 parent has only type-1 children. A type-1
        // parent may have an even child of either type. In an even
        // branch the sole odd child is matched to the branch root.
        for(int q:{0,1}){
            auto odd=pool[1][1-q],even=pool[0][1];
            if(q&&general)odd.insert(odd.end(),pool[1][1].begin(),pool[1][1].end());
            if(q)even.insert(even.end(),pool[0][0].begin(),pool[0][0].end());
            auto test0=[&](vector<int> v){
                auto k=v;k.push_back(-q-1);
                if(done.insert(k).second)ins(joint(q,v),v);
            };
            auto test=[&](vector<int> v){
                test0(v);
                if(!leaves||q)return;
                v.insert(v.begin()+T[v[0]].odd,extra);
                test0(v);
            };
            for(int i:odd)test({i});
            for(int i:even){
                test({i});
                if(loop({i})>=0)continue;
                for(int j:odd)test({j,i});
                for(int j:even)if(j>=i&&loop({j})<0){
                    test({i,j});
                    if(loop({i,j})>=0)continue;
                    for(int k:odd)test({k,i,j});
                    for(int k:even)if(k>=j&&loop({k})<0&&loop({i,k})<0&&loop({j,k})<0){
                        check(loop({i,j,k})>=0);
                        test({i,j,k});fct++;
                    }
                }
            }
        }
        if(last==int(T.size())){
            cout<<"rounds "<<round<<" inputs "<<done.size()+2+leaves<<" direct "<<T.size()-leaves<<" irreducible triples "<<fct<<endl;
            for(int p:{0,1})cout<<(p?"odd":"even")<<" independent "<<pool[p][0].size()
                                 <<" complement "<<pool[p][1].size()<<endl;
            break;
        }
    }
    if(leaves)leaf_checks();else verify_roots();
}
int main(int argc,char** argv){
    leaves=argc==2 && string(argv[1])=="--leaves";
    general=leaves || (argc==2 && string(argv[1])=="--general");
    check(argc==1 || general);
    run();
}
