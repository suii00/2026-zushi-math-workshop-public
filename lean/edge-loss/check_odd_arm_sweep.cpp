// OddArmSweep.md. An exposed connector forces an alternating
// path. Adjacent pairs at its right end use a shared-neighbour
// projection on the cycle y-u-v-z-y.
#define CHECK_CONSECUTIVE_MATCHES
#include "check_consecutive_matches.cpp"

namespace odd_arm_sweep {
using namespace consecutive_matches;

Table clip(Table v){
    v.decomp.clear();
    for(int& i:v.cells)i=i<-cutoff?none:min(cap,i);
    return v;
}

struct Route{int i,j,w;};
vector<Route> ring(bool verbose=true){
   map<pair<int,int>,int> best;
   set<array<int,4>> seen;
   auto run=[&](auto&& self,int o,int a,int b,int hit)->void{
      if(a<0||b<0)return;
      hit|=7^o;
      if(!seen.insert({o,a,b,hit}).second)return;
      if(hit==7&&a&&b){
         for(int i=0;i<=(o&1);i++)for(int j=0;j<=int((o&5)>i);j++){
            auto key=pair{a+i*W,b+j*W};
            int v=2*(j-__builtin_popcount(o));
            if(!best.count(key)||best[key]<v)best[key]=v;
         }
      }
      auto next=[&](int x,const string& p="",const string& q=""){
          self(self,o^x,code(words[a]+p),code(words[b]+q),hit);
      };
      // Track only y,u,v. An edge to z always uses the lower word.
      if(o==3||o==6)next(7);
      if(o&1){
         next(1,"S");
         next(3,o&2?"U":"D");
         next(1,"U","S");next(1,"D","R");
      }else next(1,"R");
      for(int k:{1,4}){
         if(o&k){
            next(k,"","D");
            next(k+2,"",o&2?"R":"S");
         }else next(k,"","U");
      }
   };
   run(run,7,0,0,0);
   vector<Route> out;
   for(auto [k,w]:best)out.push_back({k.first,k.second,w});
   if(verbose)cout<<"square "<<seen.size()<<" "<<out.size()<<endl;
   return out;
}

struct Sweep:Pairs{
   Kids bare_ids;
   Lists original;
   int spare;
   void reduce_extras(){
      Table ref(A);for(int i:{0,code("SR")})for(int j:{0,code("SR")})ref.cells[D*i+j]=0;
      spare=save(ref);
      original=ordinary[B];
      erase_if(ordinary[B],[&](const Kids& t){
         for(int i:t)if(cost({i})>=0)return true;
         return t.size()==2&&cost(t)>=0;
      });
      cout<<"extra "<<ordinary[B].size()<<endl;
   }
   map<Kids,int> borrowed;
   int cost(const Kids& g){
       auto [it,fresh]=borrowed.emplace(g,none);
       if(fresh){
           it->second=loop(g);
           if(g.size()<3)it->second=max(it->second,loop(prepend(spare,g)));
       }
       return it->second;
   }
   map<Kids,Table> rawmap[2];
   Table raw(int q,const Kids& g){
      if(g.size()>=3)return go(q,g,Branch,true);
      auto& r=rawmap[q];
      if(!r.count(g))r.emplace(g,go(q,g,Branch,true));
      return r.at(g);
   }
   template<bool both>
   Virt make(int q,const Kids& g){
      Virt z;z.up.tag=z.down.tag=q;
      int n=g.size();
      check(n>=1&&n<=5);
      for(int mask=0;mask<(1<<n);mask++){
          Kids t,p;for(int j=0;j<n;j++)(mask>>j&1?p:t).push_back(g[j]);
          if(p.size()>3||t.size()>3)continue;
          int w=p.empty()?0:t.empty()?loop(p):cost(p);
          if(w==none)continue;
          plus_table(z.up,raw(q,t),w);
          if constexpr(both)plus_table(z.down,open_at(q,t),w);
      }
      for(int i:{0,W})for(int j=0;j<D;j++)z.up.cells[i*D+j]=z.up.cells[j*D+i]=none;
      for(int& i:z.up.cells)i=i<-cutoff?none:min(i,cap);
      return z;
   }
   // Preserve one child besides the designated one.
   Lists loose(const Kids& ids,int q){
      Lists v;
      for(auto& t:ordinary[q])if(!t.empty())v.push_back(t);
      for(int i:ids)for(auto& t:ordinary[q]){
         if(!t.empty()&&cost({i})>=0)continue;
         if(t.size()>=2){
            if(any_of(t.begin(),t.end(),[&](int j){return cost({i,j})>=0;}))continue;
         }
         auto g=prepend(i,t);
         v.push_back(g);
      }
      return v;
   }
   // Early exit is only used on nonleaves. A partial table
   // above a known representative suffices. Otherwise all splits
   // and the ordinary records (at most three children) are used.
   void adds(Kids& ids,int q,const Kids& g){
        auto dom=[&](const Table& t){for(int i:ids)if(t.above(T[i]))return true;return false;};
        int n=g.size();
        check(n>=1&&n<=4);
        if(n<3){retain(ids,make<false>(q,g).up);return;}
        Table z(q);
        for(int mask=1;mask<(1<<n);mask++){
            Kids p,t;
            for(int j=0;j<n;j++)(mask>>j&1?p:t).push_back(g[j]);
            if(p.size()>3||t.size()>2)continue;
            int w=t.empty()?loop(p):cost(p);
            if(w==none)continue;
            plus_table(z,raw(q,t),w);
            if(dom(z))return;
        }
        if(n==3){
           swap(P[q],ids);
           Table u=go(q,g,Branch,false);
           swap(P[q],ids);
           plus_table(z,u,0);
           if(dom(z))return;
        }
        for(int i=0;n>3&&i<n;i++){
            Kids t=g;t.erase(t.begin()+i);
            if(t.size()>3)continue;
            int w=cost({g[i]});
            if(w==none)continue;
            plus_table(z,raw(q,t),w);
            if(dom(z))return;
        }
        for(int i:{0,W})for(int j=0;j<D;j++)z.cells[D*i+j]=z.cells[D*j+i]=none;
        retain(ids,clip(z));
    }
   Ends step(int q,const Ends& x){
      Ends out;
      for(auto& v:x){
          auto h=v.up;h.decomp.clear();
          auto z=make<true>(q,{save(h)});
          reroot(z,v);
          for(int& i:z.down.cells)i=i<-cutoff?none:min(cap,i);
          keep(out,z);
      }
      if(q==B)for(int i:full(x))for(auto& t:ordinary[q])if(!t.empty()){
         auto z=make<true>(q,prepend(i,t));
         for(int& j:z.down.cells)j=j<-cutoff?none:min(cap,j);
         keep(out,z);
      }
      return out;
   }

   // Close the family of right arms under two further vertices.
   Ends cyc(const Ends& input){
      Ends a=step(A,input);
      for(int k=0;;k++){
         auto next=step(A,step(B,a));
         bool any=false;
         for(auto& h:next)if(none_of(a.begin(),a.end(),[&](auto& i){return h.above(i);})){
            any=true;keep(a,h);
         }
         if(!any){cout<<"rounds "<<k+1<<" right "<<a.size()<<endl;return a;}
      }
   }
   Kids extra_b(const Kids& v){
      Kids z;
      for(int i:v)for(auto& t:ordinary[B])adds(z,B,prepend(i,t));
      return z;
   }
   Ends wrap(const Kids& ids){
      Ends out;for(int i:ids){
          Virt x;x.up=T[i];x.up.decomp.clear();
          out.push_back(x);
      }
      return out;
   }

   Table square(int z){
      static auto all=ring();
      Table h(B);
      for(auto i:all)for(auto j:all){
         int w=T[z].cells[D*i.j+j.j];if(w==none)continue;
         int& a=h.cells[i.i*D+j.i];a=max(a,w+2*(i.w+j.w));
      }
      return h;
   }
   Kids right(int f){
      // The fork needs only a marker at y. On the path we also
      // mark v. First consider a distinct marker, or a shared
      // marker kept at y with another child below u or v.
      auto bare=bare_ids;
      Kids y,q;
      if(!f){
          Kids v=full(marked);
          // At v without a mark, there is no compulsory child.
          // Keep all original possibilities before using borrowing.
          for(auto& t:original)if(!t.empty())adds(v,B,t);
          auto j=save(side({}).up);
          bare=extra_b(v);
          for(auto& t:ordinary[B])if(!t.empty())adds(bare,B,prepend(j,t));
          auto u=save(make<false>(B,{j}).up);
          cout<<"arms "<<v.size()<<" "<<bare.size()<<endl;
          // For a shared marker and a bare pair uv, choose its
          // attachment or use the entire cycle, unless y itself
          // has additional children.
          for(int a:anchors){
             auto h=make<false>(B,{a,u}).up;
             auto p=save(make<false>(B,{a}).up);
             auto b=save(make<false>(B,{p}).up);
             plus_table(h,make<false>(B,{b}).up,0);
             plus_table(h,square(a),0);
             retain(y,h);
             for(auto& t:ordinary[B])if(!t.empty())adds(y,B,prepend(a,prepend(u,t)));
          }
      }
      for(int i:f?full(marked):anchors)for(auto& t:loose(bare,B))
         adds(y,B,prepend(i,t));
      q=f?y:extra_b(y);
      cout<<"right "<<f<<" "<<y.size()<<" "<<q.size()<<endl;
      return q;
   }

   void run(){
      auto l=seeds();
      bare_ids=full(extend(B,bare));
      reduce_extras();
      auto ids=right(0);
      for(int i:right(1))retain(ids,clip(T[i]));
      auto r=wrap(ids);
      cout<<"base "<<l.size()<<" "<<r.size()<<endl;
      auto c=step(B,step(A,l)),d=cyc(step(B,step(A,r)));
      int bad=0;
      for(auto& a:c)for(auto& b:d)bad+=!plain(a,b);
      cout<<"left "<<c.size()<<" right "<<d.size()<<" cuts "<<c.size()*d.size()
          <<" failed "<<bad<<endl;
      check(!bad&&!c.empty()&&!d.empty());
   }
};
}

#ifndef CHECK_ODD_ARM_SWEEP
int main(int argc,char**argv){
   if(argc==2&&string(argv[1])=="--square"){
      for(auto r:odd_arm_sweep::ring(false))cout<<r.i<<" "<<r.j<<" "<<r.w<<"\n";
      return 0;
   }
   check(argc==1);
   induction();
   odd_arm_sweep::Sweep u;
   u.run();
}
#endif
