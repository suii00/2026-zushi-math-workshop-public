// Verify 5*s_M + s_C >= 3*nu - 2 for a tree with a perfect matching.
// c++ -std=c++20 -O3 -Wall -Wextra -pedantic check_weighted.cpp -o check_weighted
// ./check_weighted < weighted_profiles.txt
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

constexpr int W=16, D=2*W, none=-100000;
const array<string,W> words={"","S","U","SR","UR","SD","UD","URU","SS","URUR","SRU","SU","US","SUR","URD","URR"};

void check(bool b){
    if(!b)throw runtime_error("failed finite check");
}

int code(const string& s){
    auto i=find(words.begin(),words.end(),s);
    return i==words.end()?-1:int(i-words.begin());
}

// The same incident-edge projection as check_paired, now with URD and URR.
enum Mode { Branch, Loop, Root };
struct State {
    bool hole;
    string top;
    array<string,5> child{};
    auto operator<=>(const State&) const = default;
};
struct Record {
    int top, value;
    array<int,5> child{};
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
        // Only an actual leaf may use the empty word at the upper edge.
        if(mode==Branch && k!=0 && s.top.empty())return;
        // A leaf child can only be the unique odd subtree. Put that first.
        for(int i=1;i<k;i++)if(s.child[i].empty())return;
        if(mode==Loop && !s.hole)return;
        for(int side:{0,1}){
            // Side 0 favours vertices of x's colour. Side 1 favours the others.
            Record r{code(s.top),s.hole?0:(side?-1:1)};
            for(int i=0;i<k;i++)r.child[i]=code(s.child[i]);
            out[side].insert(r);
            if(mode==Loop || side==int(s.hole))continue;
            if(mode==Branch){
                Record a=r;a.top+=W;out[side].insert(a);
            }
            for(int i=0;i<k;i++){
                Record b=r;b.child[i]+=W;++b.value;out[side].insert(b);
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
            if(mode==Branch)next(-1,'S');      // leave x over parent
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
    check(0<=k && (k<=4 || (k==5 && mode==Loop)));
    auto key=make_pair(k,mode);
    if(!cache.count(key)){
        Generator g{k,mode,{},{}};
        g.visit(State{mode!=Branch,""});
        for(int i:{0,1})cache[key][i].assign(g.out[i].begin(),g.out[i].end());
    }
    return cache.at(key);
}

const int P=6;
using Form=array<int,P>;
Form K(int x){Form a{};a[0]=x;return a;}
bool ge(const Form& a,const Form& b){
    for(int i=0;i<P;i++)if(a[i]<b[i])return false;
    return true;
}
Form add(Form a,const Form& b,int e=1){
    for(int i=0;i<P;i++)a[i]+=e*b[i];
    return a;
}
// A row entry is the maximum of finitely many affine forms. Removing
// a form dominated in every coefficient preserves the maximum.
struct Row{
    vector<Form> terms;
    void insert(Form t){
        for(auto& u:terms)if(ge(u,t))return;
        erase_if(terms,[&](const Form& u){return ge(t,u);});
        terms.push_back(t);
    }
};
struct Ray{
    int q=-1,p=-1,id=-1;
    array<array<int,D>,2> v{},d{};
    bool variable=false;
};
vector<Ray> T(4096);
vector<int> F[2][2];
int wt(int q,int side){return q==side?5:1;}
// A cell is "-", a constant, or "constant/slope". The two rows of
// each profile share a single nonnegative integer parameter.
int bounded_int(const string& s,int bound){
    size_t pos=0;
    int x=stoi(s,&pos);
    check(pos==s.size() && -bound<=x && x<=bound);
    return x;
}

void load(){
    int i,count=0,prev=-1;
    while(cin>>i){
        check(prev<i && i<3000);
        prev=i;
        ++count;
        auto& t=T[i];
        t.id=i;
        check(bool(cin>>t.q>>t.p));
        check((t.q==0 || t.q==1) && (t.p==0 || t.p==1));
        F[t.q][t.p].push_back(i);
        string token;
        for(int s:{0,1}){
            if(s)check(bool(cin>>token) && token=="|");
            int finite=0;
            for(int j=0;j<D;j++){
                check(bool(cin>>token));
                if(token=="-"){t.v[s][j]=none;continue;}
                ++finite;
                auto cut=token.find('/');
                t.v[s][j]=bounded_int(token.substr(0,cut),100);
                if(cut!=string::npos){
                    t.d[s][j]=bounded_int(token.substr(cut+1),8);
                    t.variable=true;
                }
            }
            check(finite>0);
        }
    }
    check(cin.eof() && count==193);
    for(int q:{0,1})for(int p:{0,1}){
        int rays=0;
        for(int i:F[q][p])rays+=T[i].variable;
        cout<<"profiles "<<q<<" "<<p<<" total "<<F[q][p].size()<<" variable "<<rays<<endl;
    }
}

// Each row of trans writes one original parameter in terms of at most
// five independent nonnegative integers. Column zero is the constant.
struct Domain{
   int n=0;
   array<Form,P> trans{};
   Domain(int a=0):n(a){for(int j=1;j<=n;j++)trans[j][j]=1;}
   Form apply(const Form& f)const{
       Form r=K(f[0]);
       for(int j=1;j<P;j++)if(f[j])r=add(r,trans[j],f[j]);
       return r;
   }
   Domain bump(int i)const{
       Domain y=*this; for(auto& a:y.trans)a[0]+=a[i];return y;
   }
   Domain fix(int i)const{
       Domain y=*this;for(auto& a:y.trans){a[i]=a[n];a[n]=0;}--y.n;return y;
   }
   Domain order(int i,int j)const{
       Domain y=*this;for(auto& a:y.trans)a[i]+=a[j];return y;
   }
};
// An output before coverage. Multiply each column by its weight here,
// reversing the child columns. A five-child branch uses only the first
// three explicitly. At q's crossing and in the other run's loop the
// last two can be inserted for a nonnegative combined contribution.
struct Tree{
    int q,p,n;
    array<array<Row,D>,2> a{};
    Tree()=default;
    Tree(int q0,const vector<int>& u,Mode mode=Branch,bool require_cross=false):q(q0),p(mode!=Loop),n(0){
        bool inserted=mode==Branch&&u.size()==5;
        int k=inserted?3:int(u.size());
        vector<int> vars;
        for(int i:u)vars.push_back(T[i].variable?++n:0);
        check(n<P);
        if(inserted){
            check(q==1);
            for(int i=1;i<5;i++)check(u[i]==19);
        }
        for(int i:u){check(T[i].q==1-q);p^=T[i].p;}
        for(int s:{0,1}){
            int w=wt(q,s);
            for(auto& r:scripts(k,mode)[s]){
                if((inserted || require_cross) && s==q){
                    bool cross=words[r.top%W].find_first_of("UD")!=string::npos;
                    for(int i=0;i<k;i++)if(words[r.child[i]%W].find_first_of("SR")!=string::npos)cross=true;
                    if(!cross)continue;
                }
                Form gain=K(mode==Loop?0:w*(4*r.value-1));
                bool valid=true;
                for(int i=0;i<k;i++){
                    int j=r.child[i],x=T[u[i]].v[1-s][j];
                    if(x==none){valid=false;break;}
                    gain[0]+=w*x;
                    gain[vars[i]]+=w*T[u[i]].d[1-s][j];
                }
                if(valid)a[s][r.top].insert(gain);
            }
        }
    }
    Tree restriction(const Domain& domain)const{
        Tree tr;tr.q=q;tr.p=p;tr.n=domain.n;
        for(int s:{0,1})for(int j=0;j<D;j++)for(auto& v:a[s][j].terms)tr.a[s][j].insert(domain.apply(v));
        return tr;
    }
    bool reaches(int value=0)const{
        Form aim=K(value);
        for(auto& u:a[0][0].terms)for(auto& v:a[1][0].terms)if(ge(add(u,v),aim))return true;
        return false;
    }
    // The acceptance test. Each pair of requested words may use
    // different witnesses. All word pairs use the same target parameter.
    bool certifies(const Ray& t,const Form& param)const{
        for(int i=0;i<D;i++)if(t.v[0][i]!=none)for(int j=0;j<D;j++)if(t.v[1][j]!=none){
            int a0=wt(q,0),a1=wt(q,1);
            Form target=K(a0*t.v[0][i]+a1*t.v[1][j]);
            int delta=a0*t.d[0][i]+a1*t.d[1][j];
            for(int l=0;l<=n;l++)target[l]+=delta*param[l];
            bool ok=false;
            for(auto& u:a[0][i].terms){
                for(auto& v:a[1][j].terms)if(ge(add(u,v),target)){ok=true;break;}
                if(ok)break;
            }
            if(!ok)return false;
        }
        return true;
    }
    // Search only for small nonnegative affine parameters. The tests
    // with top and rows are filters. No profile is accepted here
    // without the full coefficient check in certifies().
    bool covered()const{
        array<array<Form,D>,2> top;
        for(int s:{0,1})for(int j=0;j<D;j++){
            auto& M=top[s][j];M.fill(none);
            for(auto& x:a[s][j].terms)for(int l=0;l<=n;l++)M[l]=max(M[l],x[l]);
        }
        for(int i:F[q][p]){
            auto& t=T[i];
            Form L{},U{};
            bool ok=true;
            for(int l=0;l<=n;l++){
                array<array<int,17>,2> rows;
                for(auto& r:rows)r.fill(100000);
                int minimum[2]={100000,100000};
                for(int s:{0,1})for(int j=0;j<D;j++)if(t.v[s][j]!=none){
                    int k=t.d[s][j]+8;
                    int v=top[s][j][l]-(l?0:wt(q,s)*t.v[s][j]);
                    rows[s][k]=min(rows[s][k],v);
                    minimum[s]=min(minimum[s],v);
                }
                if(!t.variable){
                    if(minimum[0]+minimum[1]<0){ok=false;break;}
                    continue;
                }
                U[l]=l?6:64;
                for(int a0=0;a0<17;a0++)if(rows[0][a0]<100000)
                for(int b=0;b<17;b++)if(rows[1][b]<100000){
                    int c=rows[0][a0]+rows[1][b],d=wt(q,0)*(a0-8)+wt(q,1)*(b-8);
                    if(d>0)U[l]=min(U[l],c<0?-1:c/d);
                    if(d==0&&c<0)U[l]=-1;
                    if(d<0&&c<0)L[l]=max(L[l],(-c-d-1)/(-d));
                }
                if(U[l]<L[l]){ok=false;break;}
            }
            if(!ok)continue;

            Form val=L;
            auto visit=[&](auto self,int depth)->bool{
                if(depth>n)return certifies(t,val);
                for(int u=L[depth];u<=U[depth];u++){val[depth]=u;if(self(self,depth+1))return true;}
                return false;
            };
            if(visit(visit,0))return true;
        }
        return false;
    }
};

// Order all parameters, pass to successive differences, then split
// a variable into zero and its positive part (subtracting one).
// Failure at the depth limit rejects the test.
constexpr int levelmax=5;
template<class F>
bool verify(int n,const F& f){
    if(f(Domain(n)))return true;
    if(n==0)return false;
    vector<int> perm;
    for(int i=1;i<=n;i++)perm.push_back(i);
    do{
        Domain d(n);
        for(int i=1;i<n;i++)d=d.order(perm[i],perm[i-1]);
        auto recur=[&](auto self,Domain a,int depth)->bool{
            if(f(a))return true;
            if(!a.n||depth>=levelmax)return false;
            for(int j=1;j<=a.n;j++){
                if(self(self,a.fix(j),depth+1)&&self(self,a.bump(j),depth+1))return true;
            }
            return false;
        };
        if(!recur(recur,d,0))return false;
    }while(next_permutation(perm.begin(),perm.end()));
    return true;
}
map<vector<int>,bool> cache;
bool loop(vector<int> u){
    sort(u.begin(),u.end());
    if(!cache.count(u)){
        auto t=Tree(1-T[u[0]].q,u,Loop);
        cache[u]=verify(t.n,[&](const Domain& d){return t.restriction(d).reaches();});
    }
    return cache.at(u);
}
void fixed_regular(int q, const vector<int>& kids);
int inputs[2]={};
void test(int q,vector<int> kids){
    auto t=Tree(q,kids);
    ++inputs[q];
    fixed_regular(q,kids);
    check(verify(t.n,[&](const Domain& d){return t.restriction(d).covered();}));
}
int counts[2][6]={};
void countcases(){
 for(int q:{0,1}){
    auto B=F[1-q][0],U=F[1-q][1];
    test(q,{});
    for(int y:U)test(q,{y});
    for(int x:B)test(q,{x});
    for(int x:B)if(!loop({x})){
        counts[q][0]++;
        for(int u:U)test(q,{u,x});
        for(int y:B)if(y>=x&&!loop({y}))test(q,{x,y});
        for(int y:B)if(y>=x&&!loop({y})&&!loop({x,y})){
            counts[q][1]++;
            for(int u:U)test(q,{u,x,y});
            for(int z:B)if(z>=y&&!loop({z})&&!loop({x,z})&&!loop({y,z})){
                counts[q][2]++;
                test(q,{x,y,z});
                if(loop({x,y,z}))continue;
                counts[q][3]++;
                for(int u:U)test(q,{u,x,y,z});
                for(int w:B)if(w>=z&&!loop({w})&&!loop({x,w})&&!loop({y,w})&&!loop({z,w})&&!loop({x,y,w})&&!loop({x,z,w})&&!loop({y,z,w})){
                    counts[q][4]++;
                    test(q,{x,y,z,w});
                    if(loop({x,y,z,w}))continue;
                    check(q==1&&x==19&&x==y&&x==z&&x==w&&!T[x].variable);
                    check(loop({x,x,x,x,x}));
                    check(T[x].v[0][code("U")]+T[x].v[0][code("SR")]>=0);
                    auto pairT=Tree(q,{x,x},Loop);
                    check(!pairT.a[0][0].terms.empty() && pairT.a[0][0].terms[0][0]>=0);
                    for(int v:U)test(q,{v,x,x,x,x});
                    test(q,{x,x,x,x,x});
                    counts[q][5]++;
                }
            }
        }
    }
    cout<<"orientation "<<q<<" inputs "<<inputs[q]<<" residual";
    for(int i:counts[q])cout<<" "<<i;
    cout<<endl;
 }
}

// Fixed leaves, arms and short forks. In wrapper() the first child is
// the mate of the root and already contains the varying continuation.
int leaf[2],arm[2],one[2],two[2],fresh=3000;
int constant(int q,vector<int> kids){
    auto b=Tree(q,kids);
    int i=fresh++;
    auto& t=T[i];t.id=i;t.q=q;t.p=b.p;
    for(int s:{0,1})for(int j=0;j<D;j++){
        check(b.a[s][j].terms.size()<=1);
        int a=none;
        if(!b.a[s][j].terms.empty()){
            int num=b.a[s][j].terms[0][0];
            check(num%wt(q,s)==0);
            a=num/wt(q,s);
        }
        t.v[s][j]=a;
    }
    return i;
}
Tree wrapper(const Tree& y,int arms){
    Tree t;t.p=0;t.q=1-y.q;t.n=y.n;
    for(int s:{0,1})for(auto& r:scripts(1+arms,Root)[s]){
        int coeff=4*r.value-1;
        bool valid=true;
        for(int j=1;j<=arms;j++){
            int u=T[arm[y.q]].v[1-s][r.child[j]];
            if(u==none){valid=false;break;}
            coeff+=u;
        }
        if(!valid)continue;
        for(auto& f:y.a[1-s][r.child[0]].terms)t.a[s][0].insert(add(f,K(coeff*wt(t.q,s))));
    }
    return t;
}
void roots(){
    for(int q:{0,1})leaf[q]=constant(q,{});
    for(int q:{0,1})arm[q]=constant(q,{leaf[1-q]});
    for(int q:{0,1}){
        one[q]=constant(q,{arm[1-q]});two[q]=constant(q,{arm[1-q],arm[1-q]});
    }
    for(int q:{0,1}){
        int total=0;
        auto check_root=[&](const Tree& r){
            ++total;
            check(verify(r.n,[&](const Domain& d){return r.restriction(d).reaches(-8);}));
        };
        int t=1-q;
        for(int x:F[t][0])for(int y:{leaf[t],one[t],two[t]})for(int a=1;a<=2;a++){
            vector<int> kids={y,x};
            for(int j=0;j<a;j++)kids.push_back(arm[t]);
            check_root(Tree(q,kids,Root));
        }
        for(int x:F[q][0])for(int a=1;a<=2;a++){
            check_root(wrapper(Tree(t,{x}),a));
            check_root(wrapper(Tree(t,{x,arm[q]}),a));
        }
        cout<<"roots "<<q<<" "<<total<<endl;
    }
}

// Fixed hole of the favoured colour, as in WeightedFixed.md.
// The root h has orientation 0. When q=1, compute a branch at its
// child and combine it with the other child of h, which is a leaf.
int fixed_regular_count[2]={};
Tree at_hole(int q,const vector<int>& kids,bool crossing=false){
    if(!q)return Tree(q,kids,Root);
    auto child=Tree(1,kids,Branch,crossing);
    Tree out;out.n=child.n;out.q=0;out.p=0;
    for(int s:{0,1})for(auto& r:scripts(2,Root)[s]){
        int other=T[leaf[1]].v[1-s][r.child[0]];
        if(other==none)continue;
        for(auto& f:child.a[1-s][r.child[1]].terms)
            out.a[s][0].insert(add(f,K((4*r.value-1+other)*wt(0,s))));
    }
    return out;
}

bool reaches(const Tree& t,int bound){
    return verify(t.n,[&](const Domain& d){return t.restriction(d).reaches(bound);});
}
void fixed_regular(int q,const vector<int>& kids){
    if(kids.empty() || !T[kids[0]].p)return;
    if(kids[0]==1-q){
        // Profiles 0 and 1 demand a script with empty top word.
        // Thus a nonleaf cannot be covered by them.
        check(T[kids[0]].v[0][0]!=none && !T[kids[0]].variable);
        return;
    }
    ++fixed_regular_count[q];
    check(reaches(at_hole(q,kids),-16));
}

int fixed_special_count[2][6]={};
int fixed_value(int q,vector<int> v){
    static map<vector<int>,int> values;
    v.insert(v.begin(),leaf[1-q]);
    if(!values.count(v)){
        auto t=at_hole(q,v);
        int gain=12;
        while(gain>=-16 && !reaches(t,gain))gain-=4;
        // A failed test gives no numerical bound.
        values[v]=(gain>=-16?gain:none);
    }
    return values.at(v);
}

int pair_value(int x,int y){
    static map<pair<int,int>,int> values;
    auto key=make_pair(x,y);
    if(!values.count(key)){
        auto t=Tree(1-T[x].q,{x,y},Loop);
        int gain=0;
        while(gain>=-28 && !reaches(t,gain))gain-=4;
        values[key]=(gain>=-28?gain:none);
    }
    return values.at(key);
}

void fixed_special(int q,const vector<int>& v){
    int k=int(v.size());
    ++fixed_special_count[q][k];
    if(k>2)for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
        auto w=v;
        w.erase(w.begin()+j);
        w.erase(w.begin()+i);
        if(pair_value(v[i],v[j])+fixed_value(q,w)>=-16)return;
    }
    if(k<=3){check(fixed_value(q,v)>=-16);return;}
    // The only remaining case has five copies of profile 19 at the
    // child. Insert two of them as in the five-child test above.
    check(q==1 && k==5 && v==vector<int>(5,19));
    check(reaches(at_hole(1,{leaf[0],19,19,19},true),-16));
}

void fixed_roots(){
    int external=0;
    for(int x:F[1][0]){
        check(reaches(Tree(0,{x},Root),2));
        ++external;
    }
    check(reaches(Tree(0,{leaf[1]},Root),-16));
    check(reaches(Tree(0,{leaf[1],arm[1]},Root),-20));
    for(int q:{0,1}){
        int keep=q?1:2;
        for(int k=keep;k<=5;k++){
            auto go=[&](auto self,vector<int> v)->void{
                if(int(v.size())==k){fixed_special(q,v);return;}
                for(int i:F[1-q][0]){
                    if(!v.empty() && i<v.back())continue;
                    auto u=v;u.push_back(i);
                    bool reduced=true;
                    // No subset of size <= k-keep can close. For a
                    // prefix it suffices to test subsets using i.
                    int n=int(u.size());
                    for(int b=1<<(n-1);b<(1<<n)&&reduced;b++){
                        vector<int> w;
                        for(int j=0;j<n;j++)if(b>>j&1)w.push_back(u[j]);
                        if(int(w.size())<=k-keep && loop(w))reduced=false;
                    }
                    if(reduced)self(self,u);
                }
            };
            go(go,{});
        }
        cout<<"fixed orientation "<<q<<" regular "<<fixed_regular_count[q]<<" special";
        for(int k=keep;k<=5;k++)cout<<" "<<fixed_special_count[q][k];
        cout<<endl;
    }
    cout<<"fixed external "<<external<<endl;
}

int main(){
    load();
    roots();
    countcases();
    fixed_roots();
}
