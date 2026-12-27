// TriangleCover.md. A terminal triangle can occur at any target.
// The two endpoints do not need to be exchangeable with that target.
#define CHECK_THREE_GAPS
#include "check_common_target.cpp"

namespace triangle_cover {
using common_target::retain;
using Lists=vector<Kids>;
using Values=array<int,D>;
using Projection=array<int,N>;

Kids append(Kids a,const Kids& b){
    a.insert(a.end(),b.begin(),b.end());
    return a;
}
Kids first(int i,Kids g){
    g.insert(g.begin(),i);
    return g;
}

Values terminal(bool opening){
    Values a;
    a.fill(none);
    for(int i=opening?0:1;i<W;i++)for(int k=opening?1:2;k<=2;k++){
        int p=k;
        for(char c:words[i]){
            if(c=='S'&&p>0)--p;
            else if(c=='R'&&p<2)++p;
            else if(c=='U'&&p==2)p=0;
            else if(c=='D'&&p==1)continue;
            else{p=-1;break;}
        }
        if(p<0)continue;
        a[i]=max(a[i],-4*p);
        if(p)a[i+W]=max(a[i+W],-4*p);
    }
    return a;
}
int pair_id(bool opening){
    auto a=terminal(opening);
    Table t(B);
    for(int i=0;i<D;i++)for(int j=0;j<D;j++)
        if(a[i]!=none&&a[j]!=none)t.cells[i*D+j]=a[i]+a[j];
    return save(t);
}

// Project the triangle including h onto up to two other children.
// If only one remains, the second word is empty without a reservation.
Projection records(){
    Projection best;
    best.fill(none);
    set<array<int,5>> seen;
    auto visit=[&](auto&& self,int h,int p,int i,int j,int hole)->void{
        if(p<0||p>2||i<0||j<0)return;
        hole|=!h;
        if(!seen.insert({h,p,i,j,hole}).second)return;
        if(hole){
            int d=2*h-1-4*p;
            if(!h){
                best[(i+W)*D+j]=max(best[(i+W)*D+j],d+4);
                best[i*D+j+W]=max(best[i*D+j+W],d+4);
                if(p)d+=4;
            }
            best[i*D+j]=max(best[i*D+j],d);
        }
        auto more=[&](int u,char c){return code(words[u]+c);};
        if(!h){
            if(p==2)self(self,1,0,i,j,hole);
            self(self,1,p,more(i,'U'),j,hole);
            self(self,1,p,i,more(j,'U'),hole);
        }else{
            if(p==1)self(self,0,1,i,j,hole);
            self(self,0,p,more(i,'D'),j,hole);
            self(self,0,p,i,more(j,'D'),hole);
            self(self,0,p+1,more(i,'S'),j,hole);
            self(self,0,p+1,i,more(j,'S'),hole);
            self(self,0,p-1,more(i,'R'),j,hole);
            self(self,0,p-1,i,more(j,'R'),hole);
            self(self,0,p,more(i,'S'),more(j,'R'),hole);
            self(self,0,p,more(i,'R'),more(j,'S'),hole);
        }
    };
    visit(visit,0,2,0,0,0);
    visit(visit,1,1,0,0,0);
    return best;
}
int special(const Kids& g){
    static const auto p=records();
    check(g.size()==2||g.size()==3);
    int best=none;
    for(int i=0;i<N;i++)if(p[i]!=none)
    for(int j=0;j<N;j++)if(p[j]!=none){
        int a=T[g[1]].cells[i/D*D+j/D];
        if(a==none)continue;
        if(g.size()==2){
            if(i%D||j%D)continue;
        }else{
            int b=T[g[2]].cells[(i%D)*D+j%D];
            if(b==none)continue;
            a+=b;
        }
        best=max(best,p[i]+p[j]+a);
    }
    return best;
}

void clip(Table& v){
    for(int& x:v.cells)x=x<-cutoff?none:min(cap,x);
}
void exchange(Table& v){
    v.decomp.clear();
    v.flag=0;
    for(int i=0;i<N;i++)if(v.cells[i]!=none)
        v.cells[i]+=2*((i/D>=W)+(i%D>=W));
    clip(v);
}

enum Extra{C0=types,W0,B0,E,Q,total};
struct Check{
    int spare,triangle;
    map<Kids,int> credit,root_values;
    map<Kids,Table> basic[2],boosted[2];
    map<int,int> bonus_ids;
    Kids pool[total];
    set<Kids> seen[total];

    Check(){
        Table ghost(A);
        for(int i:{0,code("SR")})for(int j:{0,code("SR")})
            ghost.cells[i*D+j]=0;
        spare=save(ghost);
        triangle=pair_id(false);
        check(loop({triangle,triangle,spare})>=0);
    }
    int borrow(const Kids& g){
        auto it=credit.find(g);
        if(it!=credit.end())return it->second;
        int z=loop(g);
        if(g.size()<=2)z=max(z,loop(append(g,{spare})));
        credit.emplace(g,z);
        return z;
    }
    Table raw(int q,const Kids& g){
        if(g.size()>=3)return go(q,g,Branch,true);
        auto& m=basic[q];
        if(!m.count(g))m.emplace(g,go(q,g,Branch,true));
        return m.at(g);
    }
    // Treat up to three children at the first vacancy and up to
    // three by ordinary records. Borrow with a parent and a child.
    Table lift(int q,const Kids& g,const Kids* target=nullptr){
        int n=g.size();
        check(1<=n&&n<=5);
        auto& m=boosted[q];
        if(n<3&&m.count(g))return m.at(g);
        Table z(q);
        if(n<=3)z=raw(q,g);
        for(int mask=1;mask<(1<<n);mask++){
            if(n>=3&&target&&(mask==1||mask==2||mask==4||mask==8))
                for(int i:*target)if(z.above(T[i]))return z;
            Kids p,t;
            for(int j=0;j<n;j++)(mask>>j&1?p:t).push_back(g[j]);
            if(p.size()>3||t.size()>3)continue;
            int w=t.empty()?loop(p):borrow(p);
            if(w!=none)plus_table(z,raw(q,t),w);
        }
        for(int i:{0,W})for(int j=0;j<D;j++)
            z.cells[D*i+j]=z.cells[D*j+i]=none;
        clip(z);
        if(n<3)m.emplace(g,z);
        return z;
    }
    void offer(int k,int q,const Kids& g,bool bonus=false){
        if(!seen[k].insert(g).second)return;
        auto z=g.empty()?raw(q,g):lift(q,g,bonus?nullptr:&pool[k]);
        if(bonus)exchange(z);
        retain(pool[k],z);
    }

    // If a child is compulsory, at most two extras remain. Otherwise
    // keep the last nonempty list when the original list was nonempty.
    struct Sets{Lists extra,alone;};
    Sets reduce(const Kids& ids){
        Sets w;
        w.extra.push_back({});
        w.alone.push_back({});
        Kids weak;
        for(int i:ids){
            w.alone.push_back({i});
            if(borrow({i})<0){
                weak.push_back(i);
                w.extra.push_back({i});
            }
        }
        for(int i:weak)for(int j:weak)if(i<=j){
            w.alone.push_back({i,j});
            if(borrow({i,j})>=0)continue;
            w.extra.push_back({i,j});
            for(int k:weak)if(j<=k&&borrow({i,k})<0&&borrow({j,k})<0){
                check(loop({i,j,k})>=0);
                w.alone.push_back({i,j,k});
            }
        }
        return w;
    }
    // For interchangeable compulsory children of a given kind, keep
    // a smallest ID. If another such child is available, also permit
    // removing the original one with or without one more child.
    bool selected(int i,const Kids& t,const set<int>& choices){
        int others=0;
        for(int j:t)if(choices.count(j)){
            if(j<i)return false;
            ++others;
        }
        if(!others)return true;
        if(borrow({i})>=0)return false;
        for(int j:t)if(others>int(choices.count(j))&&borrow({i,j})>=0)
            return false;
        return true;
    }
    void need(int k,int q,const Kids& ids,const Lists& extra,bool attach=false){
        set<int> choices(ids.begin(),ids.end());
        for(int i:ids)for(auto& t:extra){
            if(k==Y&&!selected(i,t,choices))continue;
            auto g=first(i,t);
            offer(k,q,g);
            if(attach)offer(k,q,first(triangle,g));
        }
    }
    void two(int k,const Kids& fixed,const Kids& ids,const Lists& extra){
        set<int> choices(ids.begin(),ids.end());
        for(int j:ids)for(auto& t:extra)if(selected(j,t,choices))
            for(int i:fixed)offer(k,B,first(i,first(j,t)));
    }
    Kids minimal(Kids ids){
        Kids out;
        for(int i:ids){
            if(any_of(out.begin(),out.end(),[&](int j){return T[i].above(T[j]);}))
                continue;
            erase_if(out,[&](int j){return T[j].above(T[i]);});
            out.push_back(i);
        }
        return out;
    }

    void run(bool allow_w,bool even){
        offer(X,B,{},true);
        offer(L,B,{});
        square();
        pool[A]=P[A];
        for(int turn=1;;turn++){
            auto old=T.size();
            auto w=reduce(pool[B]);
            for(auto& t:w.alone){
                offer(J,A,t);
                offer(A,A,t);
                if(!t.empty())offer(V,A,t);
            }
            for(auto& t:w.extra){
                auto g=first(triangle,t);
                offer(J,A,g);
                offer(A,A,g);
            }
            for(auto& t:w.alone)if(!t.empty())
                offer(V,A,first(triangle,t));
            offer(E,A,{triangle});
            if(even)for(int k:{int(A),int(J),int(E)})
                offer(k,A,{triangle,triangle});
            if(allow_w)need(A,A,pool[X],w.extra,true);
            need(A,A,pool[Y],w.extra,true);
            for(int i:pool[K])for(int j:pool[L])for(auto& t:w.extra){
                auto g=first(i,first(j,t));
                offer(A,A,g);
                offer(A,A,first(triangle,g));
            }
            auto c=reduce(pool[C0]);
            if(allow_w){
                for(auto& t:c.alone)offer(X,B,t,true);
                for(auto& t:c.extra)for(int i:pool[J]){
                    if(!bonus_ids.count(i)){
                        auto z=T[i];
                        exchange(z);
                        bonus_ids[i]=save(z);
                    }
                    offer(W0,B,first(bonus_ids.at(i),t));
                }
            }
            auto l=reduce(pool[B0]);
            need(K,B,append(pool[V],pool[E]),l.extra);
            two(K,pool[J],pool[B0],l.extra);
            for(auto& t:l.alone)offer(L,B,t);
            auto v=reduce(append(pool[A],pool[B0]));
            need(Y,B,pool[A],v.extra);
            need(B,B,pool[J],v.extra);
            need(Q,A,pool[L],w.extra,true);
            two(C0,pool[J],pool[Q],l.extra);
            two(C0,pool[J],pool[A],v.extra);
            pool[B0]=minimal(append(pool[C0],pool[W0]));
            if(T.size()==old){
                cout<<"rounds "<<turn<<" sizes";
                for(auto& p:pool)cout<<" "<<p.size();
                size_t n=0;
                for(auto& s:seen)n+=s.size();
                cout<<" inputs "<<n<<endl;
                break;
            }
        }
    }

    int raw_root(const Kids& g){
        if(!root_values.count(g))root_values[g]=go(A,g,Root,true).gain();
        return root_values.at(g);
    }
    int root_value(const Kids& g){
        int n=g.size(),best=n<=3?raw_root(g):none;
        check(1<=n&&n<=5);
        for(int mask=1;mask<(1<<n);mask++){
            Kids p,t;
            for(int i=0;i<n;i++)(mask>>i&1?p:t).push_back(g[i]);
            if(t.size()>3||p.size()>3)continue;
            int d=t.size()>=2?borrow(p):loop(p);
            if(d!=none&&raw_root(t)!=none)best=max(best,d+raw_root(t));
        }
        return best;
    }
    int start_at_x(const Kids& t){
        auto u=lift(A,t);
        int best=none;
        for(int i:{code("U"),code("UD"),code("U")+W})
        for(int j:{code("U"),code("UD"),code("U")+W}){
            auto f=[](int k){return k==code("UD")?0:k>=W?2:-4;};
            if(u.cells[i*D+j]!=none)
                best=max(best,f(i)+f(j)+u.cells[i*D+j]);
        }
        return best;
    }
    void check_root(int k,int mult){
        auto w=reduce(pool[B]);
        int h=pair_id(true);
        int calls=0,rerooted=0,worst=100,after=100;
        Lists mates;
        if(k==J)mates.push_back({});
        else for(int i:pool[k])mates.push_back({i});
        bool require=!mult||(mult==2&&k==J);
        for(auto& m:mates)for(auto& t:(require?w.alone:w.extra)){
            if(require&&t.empty())continue;
            auto g=append(m,t);
            if(mult)g=first(h,g);
            if(mult==2)g.push_back(triangle);
            int d=root_value(g);
            ++calls;
            worst=min(worst,d);
            if(d<0){
                ++rerooted;
                if(!mult&&k==X&&T[m[0]].gain()!=none)d=max(d,start_at_x(t));
                if(mult&&(g.size()==2||g.size()==3))d=max(d,special(g));
            }
            check(d>=0);
            after=min(after,d);
        }
        cout<<"root "<<(k==J?"-":k==X?"X":k==L?"L":"Y")<<" m="<<mult
            <<" cases "<<calls<<" min "<<worst<<" redo "<<rerooted
            <<" after "<<after<<endl;
    }
};

void dump(){
    auto a=terminal(false),b=terminal(true);
    for(int i=0;i<D;i++)cout<<i<<" "<<a[i]<<" "<<b[i]<<"\n";
    auto p=records();
    for(int i=0;i<N;i++)cout<<i/D<<" "<<i%D<<" "<<p[i]<<"\n";
}
}

#ifndef CHECK_PAIRED_ROOTS
int main(int argc,char** argv){
    check(argc==2);
    string m=argv[1];
    if(m=="--words"){
        triangle_cover::dump();
        return 0;
    }
    check(m=="--none"||m=="--odd"||m=="--even");
    triangle_cover::Check c;
    c.run(m!="--none",m=="--even");
    if(m=="--even")for(int k:{J,L,X,Y})c.check_root(k,2);
    else if(m=="--odd"){
        c.check_root(X,0);
        c.check_root(X,1);
    }else for(int k:{J,L,Y})c.check_root(k,1);
}
#endif
