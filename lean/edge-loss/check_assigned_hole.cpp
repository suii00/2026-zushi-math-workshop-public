// Test arbitrary initial holes, using Half.md for ordinary descendants.
#include <bit>
#define PERFECT_ROOTS
#include "check_half.cpp"

void representatives(){
    verify_words();
    for(;;){
        int last=T.size();
        process(A,collect({B}));
        process(O,collect({E,Y}));
        process(E,collect({E,Y}),-1,0,O);
        process(B,collect({A,Y,E}),A,1);
        process(Y,collect({A,Y,E}),A,2);
        if(last==int(T.size()))break;
    }
    cout<<"representatives";
    for(auto& v:P)cout<<" "<<v.size();
    cout<<endl;
    check(T[0].tag==A&&T[0].cells==direct(A,{}).cells&&loop({0})>=2);
    check(find(P[A].begin(),P[A].end(),0)!=P[A].end());
    for(int t:P[A])check((T[t].cells[0]!=none)==(t==0));
}
vector<vector<int>> buckets(vector<int> src){
    vector<vector<int>> res;
    vector<int>a;
    for(int i:src)if(loop({i})>=0)res.push_back({i});
    else a.push_back(i);
    for(int i:a)for(int j:a)if(i<=j){
        if(loop({i,j})>=0)res.push_back({i,j});
        else for(int k:a)if(k>=j&&loop({i,k})<0&&loop({j,k})<0){check(loop({i,j,k})>=0);res.push_back({i,j,k});}
    }
    return res;
}

// Entries indexed by the two parent words, in local order.
using C=array<int,N>;
const int bad=-10000;
struct CX{
    int q,l;
    C c;
    int checktab(const Table&t)const{int b=bad;for(int i=0;i<N;i++)if(c[i]>bad&&t.cells[i]!=none)b=max(b,c[i]+t.cells[i]);return b;}
};
CX extend(const CX& p,int type,vector<int> x, Mode mode=Branch, int here=-1,int there=-1){
    int k=x.size();
    CX z; z.q=type; z.l=p.l+1;
    z.c.fill(bad);
    auto& script=scripts(k+1,mode);
    auto get=[](int q,int y,int s){return y==-1?role(q,s):((y>>s)&1);};
    // The two requested roles must define independent sets on these edges.
    for(int r=0;r<2;r++){
       check(get(p.q,here,r)||get(type,there,1-r));
       for(int j:x)check(get(p.q,here,r)||role(T[j].tag,1-r));
    }
    for(auto& a:script[get(p.q,here,0)])for(auto& b:script[get(p.q,here,1)]){
       auto d=p.c[a.top*D+b.top];
       if(d<=bad)continue;
       int ids=b.child[0]*D+a.child[0];
       auto ok=[&](int typ,int i){return (a.child[i]<W||get(p.q,here,0)!=get(typ,i==0?there:-1,1))&&(b.child[i]<W||get(p.q,here,1)!=get(typ,i==0?there:-1,0));};
       if(!ok(type,0))continue;
       d+=2*(a.value+b.value)-charge(p.q);
       for(int j=0;j<k;j++){
          if(!ok(T[x[j]].tag,j+1)){d=bad;break;}
          int w=T[x[j]].cells[b.child[j+1]*D+a.child[j+1]];
          if(w==none){d=bad;break;} d+=w;
       }
       z.c[ids]=max(z.c[ids],d);
    }
    return z;
}

CX start(int q){CX top;top.c.fill(bad);top.c[0]=0;top.l=0;top.q=q;return top;}
using Bundle=array<CX,4>;
Bundle step(const Bundle& m, int q,vector<int> x,Mode mode=Branch,int allowed=15){
    Bundle next;
    for(int j=0;j<4;j++){
        CX a=start(q);a.c.fill(bad);a.l=m[0].l+1;
        for(int i=0;i<4;i++)if((allowed>>i&1) && ((i|(((j&1)<<1)|(j>>1)))==3)){
           auto w=extend(m[i],q,x,mode,i,j);
           for(int k=0;k<N;k++)a.c[k]=max(a.c[k],w.c[k]);
        }
        next[j]=a;
    }
    return next;
}

Bundle y0(bool select){
   Bundle z;
   for(auto&w:z)w=start(Y);
   if(!select)return step(z,A,{0},Hole,8);
   auto a=step(z,A,{0},Hole,8);
   Table u(E);
   for(auto&x:scripts(0,Branch)[0])for(auto&y:scripts(0,Branch)[1])u.cells[x.top*D+y.top]=2*(x.value+y.value)-2;
   int h=save(u);
   for(int i:{2,3}){
      auto z0=extend(z[2],A,{h},Hole,2,i);
      for(int k=0;k<N;k++)a[i].c[k]=max(a[i].c[k],z0.c[k]);
   }
   // If Y is made a target in the first play, its leaf is not a target there.
   return a;
}
bool able(const C& c,const Table&t){for(int i=0;i<N;i++)if(c[i]>bad&&t.cells[i]!=none&&c[i]+t.cells[i]>=-2)return true;return false;}
bool above(const Bundle&a,const Bundle&b){
    for(int i=0;i<4;i++)for(int j=0;j<N;j++)if(a[i].c[j]<b[i].c[j])return false;
    return true;
}
vector<Bundle> all;
vector<string> names;
int send(Bundle z,string n){
    for(auto& r:z)for(auto& v:r.c){if(v<-12)v=bad;else if(v>12)v=12;}
    for(int i=0;i<int(all.size());i++)if(above(z,all[i]))return i;
    int j=all.size();
    all.push_back(z);
    names.push_back(n);
    return j;
}

vector<Bundle>bun;
void init(){
    representatives();
    send(y0(true),"s");
    auto c0=y0(false);
    for(auto& k:c0)for(auto& v:k.c)if(v>bad)v+=2;
    send(c0,"d");
    for(int i=0;i<(int)all.size();i++){
       auto z=all[i];
       check(able(z[0].c,T[0]));
       auto b=step(z,B,{});
       check(able(b[3].c,direct(B,{0})));
       bun.push_back(b);
       send(step(b,A,{}), names[i]+"0");
       send(step(b,A,{0},Branch,8), names[i]+"1");
    }
    cout<<"bundles "<<all.size()<<endl;
}
C minima(int q){
   auto& g=q==A?all:bun;
   C m=g[0][q==A?0:3].c;
   for(auto& z:g)for(int i=0;i<N;i++)m[i]=min(m[i],z[q==A?0:3].c[i]);
   return m;
}
bool checkpair(int q,int t,int j){
   auto& g=q==A?all:bun;
   for(int a=0;a<(int)g.size();a++){
       auto& z=g[a];
       bool ok=false;
       for(int r=q==A?0:3;r<=3;r++){
           auto h=extend(z[r],q==A?B:A,{j},Branch,r,q==A?3:0);
           if(able(h.c,T[t])){ok=true;break;}
       }
       if(!ok)return false;
   }
   return true;
}

// Compute a local witness against the incoming bound. In contrast to
// go, do not stop on dominance by a representative. The first rank
// combination attaining the requested inequality suffices.
bool fits(int q,Mode mode,const C& h,const vector<int>& x,int bonus){
    int k=x.size();
    check(1<=k&&k<=3);
    vector<int> key(2*k);
    auto run=[&](auto&& self,int j)->bool{
        if(j>=0){
            key[2*j+1]=T[x[j]].tag;
            for(int t:T[x[j]].decomp){
                key[2*j]=t;
                if(self(self,j-1))return true;
            }
            return false;
        }
        Rank z;
        for(int s:{0,1}){
            int t=role(q,s);
            if(mode==Branch){
                for(auto& a:tail(q,s,key)){
                    int d=R[key[0]].a[1-s][a.first];
                    if(d==none||(a.first>=W&&t==role(T[x[0]].tag,1-s)))continue;
                    z.a[s][a.top]=max(z.a[s][a.top],a.val+d);
                }
            }else{
                check(mode==Hole);
                for(auto& a:scripts(k,Hole)[t]){
                    int d=2*a.value-(s?0:charge(q));
                    bool ok=true;
                    for(int l=0;l<k;l++){
                        int v=a.child[l],w=R[key[2*l]].a[1-s][v];
                        if(w==none||(v>=W&&t==role(T[x[l]].tag,1-s))){ok=false;break;}
                        d+=w;
                    }
                    if(ok)z.a[s][0]=max(z.a[s][0],d);
                }
            }
        }
        for(int i=0;i<D;i++)if(z.a[0][i]!=none)
            for(int j=0;j<D;j++)if(z.a[1][j]!=none&&h[i*D+j]!=bad)
                if(h[i*D+j]+z.a[0][i]+z.a[1][j]+bonus>=-2)return true;
        return false;
    };
    return run(run,k-1);
}

struct Verify{
 int q;C m;Mode mode=Branch;bool forced=false;
 vector<int> pool;vector<vector<int>> extra;
 int checked[6]{},failed[6]{};
 bool solved(vector<int> x){

    if(x.size()<=2&&fits(q,mode,m,x,0))return true;
    for(int mask=1;mask<(1<<x.size())-1;mask++){
       vector<int>u,v;
       for(int j=0;j<(int)x.size();j++)(mask>>j&1?u:v).push_back(x[j]);
       if(u.size()>3||v.size()>2)continue;
       int d=loop(u);if(d==none)continue;
       if(fits(q,mode,m,v,d))return true;
    }
    if(x.size()==3&&fits(q,mode,m,x,0))return true;
    if(mode==Branch&&x.size()==2&&q==A&&checkpair(q,x[0],x[1]))return true;
    // E neighbor at B with only A leaves.
    if(x.size()==2&&q==B&&x[0]==0&&(T[x[1]].tag==E||T[x[1]].tag==Y)){
         int j=x[1];
         Table u=T[j];for(int i=0;i<N;i++)u.cells[i]=T[j].cells[i%D*D+i/D];
         for(auto& z:bun){
             auto h=extend(z[3],T[j].tag,{0},Branch,3,T[j].tag==E?2:3);
             if(able(h.c,T[j]))continue;
             auto g=extend(z[3],T[j].tag,{0},Branch,3,T[j].tag==E?1:3);
             if(able(g.c,u))continue;
             return false;
         }
         return true;
    }
    return false;
 }
 void test(vector<int> x){
   ++checked[x.size()];
   if(solved(x))return;
   if(forced){
       auto old=m;
       for(auto& z:q==A?all:bun){
           m=z[q==A?0:3].c;
           check(solved(x));
       }
       m=old;
       return;
   }
   if(++failed[x.size()]<12){
      cout<<name(q)<<" failed";for(int t:x)cout<<" "<<t;
      cout<<endl;check(false);
   }
 }
 void refresh(){
    cout<<name(q)<<" checks";for(int j=0;j<6;j++)cout<<" "<<checked[j]<<"/"<<failed[j];cout<<endl;
 }
 void run(){
   m=minima(q);
   pool=q==A?collect({B}):collect({A,Y,E});
   extra.push_back({});
   for(int i:pool)if(loop({i})<0){
      extra.push_back({i});
      for(int j:pool)if(j>=i&&loop({j})<0&&loop({i,j})<0)extra.push_back({i,j});
   }
   cout<<name(q)<<" extras "<<extra.size()<<endl;
   for(int i:P[q==A?B:A])for(int j:pool){
       if(T[j].tag==T[i].tag&&j<i)continue;
       if(q==B&&i==0&&T[j].tag==A)continue;
       if(q==B&&forced&&T[j].tag==A)continue;
       for(auto& e:extra){
           if(q==B&&forced&&i==0&&e.empty())continue; // treated as a square
           vector<int> w{i,j};
           w.insert(w.end(),e.begin(),e.end());
           if(w.size()>2)swap(w[0],w[1]);
           test(w);
       }
   }
   refresh();
 }
};

vector<vector<int>> extras(vector<int> pool){
   vector<vector<int>> x={{}};
   for(int i:pool)if(loop({i})<0){
       x.push_back({i});
       for(int j:pool)if(j>=i&&loop({j})<0&&loop({i,j})<0)x.push_back({i,j});
   }
   return x;
}
void init_root(){
    for(auto q:{A,E,O,Y}){
       Verify v{};v.q=q;v.m=start(q).c;v.mode=Hole;
       auto pool=q==A?collect({B}):q==Y?collect({A,Y,E}):collect({E,Y});
       auto e=extras(pool);
       vector<vector<int>> anchors;
       if(q==A)for(int i:P[B])anchors.push_back({i});
       if(q==Y)for(int i:P[A])for(int j:P[A])if(i<=j)anchors.push_back({i,j});
       if(q==E)for(int i:P[O])for(int j:pool)anchors.push_back({i,j});
       if(q==O){
           v.mode=Branch;
           v.m=extend(start(E),O,{},Hole).c;
           for(int i:pool)for(int j:pool)if(i<=j)anchors.push_back({i,j});
       }
       vector<vector<int>> residual;
       for(auto& z:anchors)for(auto& r:e){
           auto a=z;a.insert(a.end(),r.begin(),r.end());
           if(q==Y&&z[0]==0&&any_of(r.begin(),r.end(),[](int i){return T[i].tag==A;}))continue;
           if(a.size()>1)swap(a[0],a[1]);
           if(q==Y&&r.empty()&&!v.solved(a)){
                 check(z[0]==0&&z[1]!=0);residual.push_back(z);continue;
           }
           v.test(a);
       }
       v.refresh();
       if(q==Y){
           auto p=buckets(collect({E,Y}));
           cout<<"special Y initial "<<residual.size()<<" packs "<<p.size()<<endl;
           for(auto& z:residual)for(auto& x:p){

              auto a=z;a.insert(a.end(),x.begin(),x.end());v.test(a);
           }
           v.refresh();
       }
    }
}

// The two B vertices have bits 1 and 8. Their two common A neighbors
// have bits 2 and 4. The upper and lower words are on different edges.
struct Sq{
  int v,a,b;
  auto operator<=>(const Sq&)const=default;
};
array<int,N> square(bool hole,int child){
   array<int,N> mat;mat.fill(bad);
   set<Sq> seen;
   auto rec=[&](auto&& self,int m,int i,int j)->void{
      if(i<0||j<0||!seen.insert(Sq{m,i,j}).second)return;
      if((i||hole)){
         for(int a=0;a<=int(!hole&&(m&1));a++)for(int b=0;b<=int((m&8)&&!child);b++){
            int y=popcount(unsigned(m&6)),x=popcount(unsigned(m&9));
            int r=min(2-y,x-a-b);
            int& v=mat[(i+a*W)*D+j+b*W];
            v=max(v,2*(y-2*x+2*r+2*b));
         }
      }
      auto go=[&](int use,int put,string a,string b){
         if((use&m)==use&&!(put&m))self(self,m^use^put,code(words[i]+a),code(words[j]+b));
      };
      if(!hole){go(1,0,"S","");go(0,1,"R","");}
      go(8,0,"","D");go(0,8,"","U");
      for(int r:{2,4}){
          int t=6-r;
          go(1+r,8,"","");go(8+r,1,"","");
          go(1+r,t,"","");go(8+r,t,"","");
          if(!hole){go(1+r,0,"U","");go(1,r,"D","");}
          go(8,r,"","S");go(8+r,0,"","R");
      }
   };
   rec(rec,hole?14:15,0,0);
   return mat;
}
Bundle sqmove(CX h,bool hole){
   Bundle z;
   for(int p=0;p<4;p++){
     CX& a=z[p];a.q=A;a.l=0;a.c.fill(bad);
     auto x=square(hole,p>>1),y=square(hole,p&1);
     for(int i=0;i<N;i++)if(h.c[i]!=bad)
      for(int j=0;j<N;j++){
       int u=x[(i/D)*D+j%D],v=y[(i%D)*D+j/D];
       if(u!=bad&&v!=bad)a.c[j]=max(a.c[j],u+v+h.c[i]-4);
      }
   }
   return z;
}

void cycle_tests(){
    Table end=direct(B,{});
    for(int i=0;i<N;i++)if((i/D)%W==0||(i%D)%W==0)end.cells[i]=none;
    for(auto& z:bun)check(able(z[3].c,end));
    auto inspect=[](const Bundle& a){
        for(int t:collect({A,Y,E})){
            int p=T[t].tag==A?0:T[t].tag==Y?3:2;
            check(able(a[p].c,T[t]));
        }
    };
    inspect(sqmove(start(Y),true));
    for(auto& z:bun)inspect(sqmove(z[3],false));
    cout<<"cycle ends "<<bun.size()<<" square inputs "<<(bun.size()+1)*collect({A,Y,E}).size()<<endl;

    // The first B incident with the extra edge cannot itself be a target.
    vector<Bundle> forced={y0(false)};
    for(auto& z:bun)forced.push_back(step(z,A,{},Branch,8));
    all=forced;bun.clear();
    for(auto& z:all)bun.push_back(step(z,B,{}));
    cout<<"forced contexts "<<all.size()<<endl;
    for(int q:{A,B}){Verify v{};v.q=q;v.forced=true;v.run();}
}

int main(){
    init();
    for(int q:{A,B}){Verify v{};v.q=q;v.run();}
    init_root();
    cycle_tests();
}
