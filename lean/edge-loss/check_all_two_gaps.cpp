// The shortest path is entirely covered by the matching in H.
// Restrict a new induction on the length of an arm by testing an
// internal edge against the OTHER side from the PREVIOUS induction.
#define CHECK_INTERNAL_GAPS
#include "check_alternate.cpp"

namespace all_two_gaps {
using namespace transverse;
using alternating::needed;
using alternating::near;

// Shared anchor z. Bits 1 and 2 are the occupancies of x and y.
// The upper edge is at x. Both edges leading to z write in the
// same lower word. We do not use jumps over z between x and y.
struct Step {int top,bottom,value;};
vector<Step> records(){
    set<array<int,4>> seen;
    array<int,N> best;best.fill(none);
    auto rec=[&](auto&& self,int o,int a,int b,int visits)->void{
        if(a<0||b<0)return;
        visits|=3-o;
        if(!seen.insert({o,a,b,visits}).second)return;
        if(a&&visits==3){
            int f=!!(o&1)+!!(o&2);
            for(int i=0;i<=(o&1);i++)for(int j=0;j<=int(f>i);j++){
                int p=(a+i*W)*D+b+j*W;
                best[p]=max(best[p],-2*f+2*j);
            }
        }
        auto move=[&](int m,const string& up,const string& down){
            self(self,o^m,code(words[a]+up),code(words[b]+down),visits);
        };
        if(o&1){
            move(1,"S","");
            move(3,o&2?"U":"D","");
            move(1,"U","S");move(1,"D","R");
        }else move(1,"R","");
        for(int t:{1,2}){
            if(o&t){
                move(t,"","D");
                move(3,"",o&(3-t)?"R":"S");
            }else move(t,"","U");
        }
    };
    rec(rec,3,0,0,0);
    vector<Step> out;
    for(int i=0;i<N;i++)if(best[i]!=none)out.push_back({i/D,i%D,best[i]});
    return out;
}
Table shared(int z){
    check(!role(T[z].tag,0));
    static const auto steps=records();
    Table out(B);
    for(auto a:steps)for(auto b:steps){
        int c=T[z].cells[D*a.bottom+b.bottom];
        if(c==none)continue;
        int& r=out.cells[D*a.top+b.top];
        r=max(r,c+2*(a.value+b.value));
    }
    return out;
}

// As in alternating::anchored, with the triangle alternative when
// both endpoint lists of ordinary children are empty.
Kids initial(const Options& ia,const Options& ib){
    Kids anchors=P[A],far,out;
    for(auto& r:ia)for(int i:P[L])retain(anchors,go(A,join({i},r),Branch,true));
    for(int i:anchors)for(auto& r:ib)retain(far,side(join({i},r)).up);
    for(int b:anchors)for(int y:far)for(auto& r:ib)
        retain(out,near(join({b,y},r)));
    cout<<"anchors "<<anchors.size()<<" far "<<far.size()
        <<" distinct "<<out.size()<<" triangle records "<<records().size()<<endl;
    map<int,Kids> bad;
    for(int y:far)for(int i=0;i<int(ib.size());i++)
        if(needed(out,near(join({y},ib[i]))))bad[y].push_back(i);
    for(int b:anchors)for(auto& r:ib){
        auto c=side(join({b},r));
        int best=-1;
        for(int i:far)if(c.up.above(T[i])&&(best<0||bad[i].size()<bad[best].size()))best=i;
        check(best>=0);
        int y0=-1,y1=-1;
        for(int k:bad[best]){
            if(!needed(out,near(join({best},ib[k]))))continue;
            if(y0<0)y0=save(c.up);
            auto x=near(join({y0},ib[k]));
            if(!needed(out,x))continue;
            if(y1<0)y1=save(side(r).up);
            plus_table(x,near(join({b,y1},ib[k])),0);
            if(r.empty()&&ib[k].empty())plus_table(x,shared(b),0);
            retain(out,x);
        }
    }
    cout<<"seeds "<<out.size()<<endl;
    return out;
}

// Only for a vertex with a compulsory external mate. If the incoming
// arm cannot be closed, all four children may have to be retained.
Options remaining(const Kids& arms,const Options& loose){
    auto out=loose;
    for(int h:arms)if(loop({h})<0)for(auto r:loose){
        if(any_of(r.begin(),r.end(),[&](int j){return loop({h,j})>=0;}))continue;
        if(r.size()==2&&loop({h,r[0],r[1]})>=0)continue;
        r.insert(r.begin(),h);
        check(r.size()<=3);out.push_back(r);
    }
    return out;
}
Table extend(int q,const Kids& g){
    if(g.size()<=3)return lift(q,g);
    check(g.size()==4);
    Table z(q);
    for(int m=1;m<15;m++){
        Kids p,t;
        for(int i=0;i<4;i++)(m>>i&1?p:t).push_back(g[i]);
        int d=loop(p);
        if(d==none)continue;
        static map<pair<int,Kids>,Table> cache;
        auto key=make_pair(q,t);
        if(!cache.count(key))cache.emplace(key,go(q,t,Branch,true));
        plus_table(z,cache.at(key),d);
    }
    for(int& x:z.cells)x=x<-cutoff?none:min(x,cap);
    return z;
}

// At the inner end of an arm s=0 means seed or external mate,
// s=1 means the second vertex of a completed internal edge.
// The other index is A (target) or B (outside).
using Family=array<array<Kids,2>,2>;

// Opposite endpoints, with and without residual ordinary children.
// Status zero proves the desired bound at once. Status one forces
// an empty ordinary list on the second vertex of the internal edge.
struct Targets{
    Ends ends[2];
    vector<Context> sparse[2];
    void prepare(){
        for(int b:{0,1})for(auto& x:ends[b])sparse[b].emplace_back(x);
    }
    int status(const Virt& v)const{
        for(int b:{1,0})for(auto& x:sparse[b])if(!x.ok(v))return b+1;
        return 0;
    }
    int direct(const Virt& v)const{
        for(int b:{1,0})for(auto& x:ends[b])if(!plain(v,x))return b+1;
        return 0;
    }
};
using Opposite=array<Targets,2>;

struct Check{
    Options ia=extras(P[B]),ib=extras(collect({A,B}));
    Kids ra=mates(collect({L,Y})),rb=mates(P[J]),seeds=initial(ia,ib);
    map<Kids,Virt> cache[2];
    Virt get(int q,const Kids& g){
        if(cache[q].count(g))return cache[q].at(g);
        auto w=endpoint(q,g);
        if(cache[q].size()<10000)cache[q].emplace(g,w);
        return w;
    }
    Kids incoming(const Family& f,int q,int k){
        return q==A?f[k][B]:join(f[k][A],f[k][B]);
    }
    Kids merged(const Family& f,int q){
        Kids v;
        for(int k:{0,1})for(int i:incoming(f,q,k)){
            if(any_of(v.begin(),v.end(),[&](int j){
                return T[i].tag==T[j].tag&&T[i].above(T[j]);
            }))continue;
            erase_if(v,[&](int j){return T[i].tag==T[j].tag&&T[j].above(T[i]);});
            v.push_back(i);
        }
        for(int k:{0,1})for(int i:incoming(f,q,k))
            check(any_of(v.begin(),v.end(),[&](int j){
                return T[i].tag==T[j].tag&&T[i].above(T[j]);
            }));
        return v;
    }
    Opposite targets(const Family& f){
        Opposite out;
        for(int k:{0,1})for(int q:{A,B}){
            auto& p=out[q];
            auto v=incoming(f,q,k);
            for(int i:v)keep(p.ends[0],get(q,{i}));
            auto& loose=q==A?ia:ib;
            for(auto& g:loose)for(int i:g)check(find(v.begin(),v.end(),i)==v.end());
            // If an arm with some ordinary children is closed,
            // at least one ordinary child remains. A singleton
            // arm itself can only come from the empty list.
            for(auto& g:nonempty(v,loose)){
                if(g.size()==1&&find(v.begin(),v.end(),g[0])!=v.end())continue;
                keep(p.ends[1],get(q,g));
            }
        }
        for(auto& p:out)p.prepare();
        return out;
    }
    template<typename F>
    void external(const Family& f,F put){
        for(int q:{A,B}){
            auto inputs=remaining(merged(f,q),q==A?ia:ib);
            for(auto& r:inputs)for(int m:q==A?ra:rb)put(q,join({m},r));
        }
    }
    template<typename F>
    void first(const Family& f,int k,int q,F put){
        for(auto& g:nonempty(incoming(f,q,k),q==A?ia:ib))put(g);
    }
    template<typename F>
    void second(int q,int i,int d,F put){
        if(d==1)put(Kids{i});
        else for(auto& r:q==A?ib:ia)put(join({i},r));
    }
    Family solve(int stage,const Opposite& prev){
        Family f;f[0][B]=seeds;
        set<Kids> seen[2],started[2][2];
        set<int> finished[2][2][3];
        Kids pending[2][2][3];
        int rounds=0;
        for(;;){
            check(++rounds<=60);
            auto old=f;
            external(old,[&](int q,const Kids& g){
                if(seen[q].insert(g).second)retain(f[0][q],extend(q,g));
            });
            for(int k:{0,1})for(int q:{A,B}){
                first(old,k,q,[&](const Kids& g){
                    if(!started[k][q].insert(g).second)return;
                    int d=stage?prev[1-q].status(get(q,g)):2;
                    if(d)retain(pending[k][q][d],lift(q,g));
                });
                for(int d:{1,2})for(int i:pending[k][q][d])
                    if(finished[k][q][d].insert(i).second)
                        second(q,i,d,[&](const Kids& g){retain(f[1][1-q],lift(1-q,g));});
            }
            if(old==f)break;
        }

        // Recheck ALL inputs on the final families, with no history
        // of generated states or sparse form of the comparisons.
        long long ext=0,four=0,one[3]={},two=0;
        for(int i:seeds)check(!needed(f[0][B],T[i]));
        external(f,[&](int q,const Kids& g){
            check(!needed(f[0][q],extend(q,g)));
            ++ext;four+=g.size()==4;
        });
        for(int k:{0,1})for(int q:{A,B}){
            first(f,k,q,[&](const Kids& g){
                int d=stage?prev[1-q].direct(get(q,g)):2;
                ++one[d];
                if(d)check(!needed(pending[k][q][d],lift(q,g)));
            });
            for(int d:{1,2})for(int i:pending[k][q][d])second(q,i,d,[&](const Kids& g){
                check(!needed(f[1][1-q],lift(1-q,g)));++two;
            });
        }
        cout<<"stage "<<stage<<" rounds "<<rounds<<" arms";
        for(auto& a:f)for(auto& v:a)cout<<" "<<v.size();
        cout<<" external "<<ext<<" four "<<four<<" first "<<one[0]<<" "<<one[1]<<" "<<one[2]
            <<" second "<<two<<endl;
        return f;
    }
    void run(){
        Opposite prev;
        for(int stage=0;stage<=3;stage++){
            auto f=solve(stage,prev);
            prev=targets(f);
            cout<<"ends";
            for(auto& p:prev)for(auto& v:p.ends)cout<<" "<<v.size();
            cout<<" unresolved";
            int total=0;
            for(int l:{0,1})for(int r:{0,1}){
                int miss=0;
                for(auto& x:prev[A].ends[l])for(auto& y:prev[B].ends[r])miss+=!plain(x,y);
                total+=miss;cout<<" "<<miss;
            }
            cout<<endl;
            if(!total)return;
        }
        check(false);
    }
};
}

int main(int argc,char** argv){
    if(argc==2&&string(argv[1])=="--triangle"){
        for(auto s:all_two_gaps::records())cout<<s.top<<" "<<s.bottom<<" "<<s.value<<"\n";
        return 0;
    }
    check(argc==1);
    induction();
    all_two_gaps::Check verify;
    verify.run();
}
