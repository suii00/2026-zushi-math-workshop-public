// No matching edge lies within the connecting path. The remaining
// case alternates between unmatched targets and matched cover vertices.
#define CHECK_ALTERNATE_GAPS
#include "check_transverse.cpp"

namespace alternating {
using namespace transverse;

bool needed(const Kids& v,const Table& h){
    return none_of(v.begin(),v.end(),[&](int i){return h.above(T[i]);});
}
Table near(const Kids& r){
    if(r.size()<4)return go(B,r,Branch,true);
    check(r.size()==4);
    Table z(B);
    for(int m=1;m<15;m++){
        Kids p,t;
        for(int i=0;i<4;i++)(m>>i&1?p:t).push_back(r[i]);
        int d=loop(p);
        if(d==none)continue;
        static map<Kids,Table> cache;
        if(!cache.count(t))cache.emplace(t,go(B,t,Branch,true));
        plus_table(z,cache.at(t),d);
    }
    return z;
}
// Two separate anchor vertices, or one anchor adjacent to both
// endpoints. In the latter case try the two attachment choices.
Kids anchored(const Kids& anchors,const Kids& far,const Options& rest){
    Kids out;
    for(int b:anchors)for(int y:far)for(auto& r:rest)
        retain(out,near(join({b,y},r)));
    cout<<"distinct "<<out.size()<<endl;

    map<int,Kids> bad;
    for(int y:far)for(int i=0;i<int(rest.size());i++)
        if(needed(out,near(join({y},rest[i]))))bad[y].push_back(i);
    for(int b:anchors)for(auto& r:rest){
        auto c=side(join({b},r));
        int best=-1;
        for(int i:far)if(c.up.above(T[i])&&(best<0||bad[i].size()<bad[best].size()))best=i;
        check(best>=0);
        int y0=-1,y1=-1;
        for(int k:bad[best]){
            if(!needed(out,near(join({best},rest[k]))))continue;
            if(y0<0)y0=save(c.up);
            auto x=near(join({y0},rest[k]));
            if(!needed(out,x))continue;
            if(y1<0)y1=save(side(r).up);
            plus_table(x,near(join({b,y1},rest[k])),0);
            retain(out,x);
        }
    }
    return out;
}

// Upper and lower word codes, and the unscaled score inside one square.
struct Quad{int a,b,val;};
vector<Quad> quadmoves(){
    // bits q=1, p=2, x=4, z=8
    set<array<int,4>> seen;
    array<int,N> best;best.fill(none);
    auto rec=[&](auto&&self,int o,int a,int b,int v)->void{
        if(a<0||b<0)return;
        v|=(~o)&5;
        if(!seen.insert({o,a,b,v}).second)return;
        if(v==5&&a){
            int n=__builtin_popcount(o&10),f=__builtin_popcount(o&5);
            // Reserve the peg at q for its upper edge, if requested.
            for(int u=0;u<=(o&1);u++){
                int s=n-2*f+2*min(f-u,2-n);
                int&h=best[(a+u*W)*D+b];h=max(h,s);
            }
        }
        for(int p:{1,2,4,8}){
            int q=p<8?p*2:1,r=p>1?p/2:8;
            if((o&p)&&!!(o&q)!=!!(o&r))self(self,o^(p+q+r),a,b,v);
        }
        auto at=[&](int m,char c){self(self,o^m,code(words[a]+c),b,v);};
        auto bt=[&](int m,char c){self(self,o^m,a,code(words[b]+c),v);};
        if(o&1){
            at(1,'S');
            for(int i:{2,8})at(1+i,(o&i)?'U':'D');
        }else at(1,'R');
        if(o&4){
            bt(4,'D');
            for(int i:{2,8})bt(4+i,(o&i)?'R':'S');
        }else bt(4,'U');
    };
    rec(rec,15,0,0,0);vector<Quad>out;
    for(int k=0;k<N;k++)if(best[k]!=none)out.push_back({k/D,k%D,best[k]});
    return out;
}
void more(Virt& u,int y){
    static auto a=quadmoves();
    for(auto&r:a)for(auto&s:a){
        int t=T[y].cells[r.b*D+s.b];
        if(t==none)continue;
        int&v=u.up.cells[r.a*D+s.a];
        v=max(v,t+2*(r.val+s.val)-4);
    }
}

void add(Virt& l,const Virt& r){
    plus_table(l.up,r.up,0);
    plus_table(l.down,r.down,0);
}

struct Squares{
    Ends ordinary,special;
    void prepare(const Kids& far,const Options& rest){
        int leaf=save(go(A,{}));
        Ends pairs,bare;
        for(int y:far)for(auto& r:rest){
            int a=save(side(join({y},r)).up);
            int b=save(common_target::left(join({leaf,y},r)).up);
            // The two fields temporarily store the full tables at
            // the same target, for the two attachments of its twin.
            Virt z;z.up=endpoint(A,{a}).up;z.down=endpoint(A,{b}).up;
            if(r.empty()){z.kids={y};bare.push_back(z);}
            else keep(pairs,z);
        }
        pairs.insert(pairs.end(),bare.begin(),bare.end());
        for(auto& z:pairs){
            int a=save(z.up),b=save(z.down);
            for(auto& r:rest){
                auto s=common_target::left(join({leaf,a},r));
                add(s,common_target::left(join({b},r)));
                if(r.empty()&&!z.kids.empty()){
                    int y=z.kids[0];
                    more(s,y);
                    // S and UR suffice for the explicit final route.
                    if(T[y].cells[D+1]>=-6&&T[y].cells[4*D+4]>=-2){
                        keep(special,s);
                        continue;
                    }
                }
                keep(ordinary,s);
            }
        }
        cout<<"square pairs "<<pairs.size()<<" sides "
            <<ordinary.size()<<" special "<<special.size()<<endl;
    }
};

struct Families{
    Kids a,b,special,special_a;
    Options rest;
    Kids j,base;
    Squares sq;
    void prepare(){
        rest=extras(collect({A,B}));
        j=mates(P[J]);
        Kids anchors=P[A];
        for(auto& r:extras(P[B]))for(int i:P[L])retain(anchors,go(A,join({i},r),Branch,true));
        Kids far,required,loose;
        for(auto& r:rest){
            retain(loose,side(r).up);
            for(int i:anchors){
                auto h=side(join({i},r)).up;
                retain(far,h);
                if(T[i].gain()==none)retain(required,h);
            }
        }
        cout<<"anchors "<<anchors.size()<<" far "<<far.size()<<" nonleaf "<<required.size()<<endl;
        base=common_target::arm(loose,rest);
        b=anchored(anchors,far,rest);
        cout<<"shared or distinct "<<b.size()<<endl;
        sq.prepare(required,rest);
        for(auto& h:sq.ordinary)retain(b,h.up);
        for(auto& h:sq.special)retain(special,h.up);
        for(int i:special)retain(special_a,lift(A,{i}));
        cout<<"seeds "<<base.size()<<" "<<b.size()<<" special "<<special.size()<<endl;
    }
    Options choices(){
        return reduce(join(join(base,a),special_a),rest);
    }
    void generate(){
        auto seeds=b;
        set<Kids> done;
        for(int round=1;;round++){
            check(round<=20);
            auto olda=a,oldb=b;
            auto y=choices();
            for(int i:oldb)retain(a,lift(A,{i}));
            for(int i:j)for(auto& r:y){
                auto t=join({i},r);
                if(done.insert(t).second)retain(b,lift(B,t));
            }
            if(a!=olda||b!=oldb)continue;
            for(int i:seeds)check(!needed(b,T[i]));
            for(int i:b)check(!needed(a,lift(A,{i})));
            for(int i:j)for(auto& r:y)check(!needed(b,lift(B,join({i},r))));
            cout<<"rounds "<<round<<" tables "<<a.size()<<" "<<b.size()
                <<" final "<<b.size()+j.size()*y.size()<<endl;
            return;
        }
    }
    void root(){
        Ends p[2],q[2];
        for(int i:b)keep(p[0],endpoint(A,{i}));
        for(int i:special)keep(p[1],endpoint(A,{i}));
        q[0]=sq.ordinary;q[1]=sq.special;
        auto y=choices();
        for(int i:j)for(auto& r:y){
            auto z=endpoint(B,join({i},r));
            // Only an actual J leaf can have finite empty words.
            bool exceptional=T[i].gain()!=none&&r.size()==1&&
                find(special_a.begin(),special_a.end(),r[0])!=special_a.end();
            keep(q[exceptional],z);
        }
        for(int l:{0,1})for(int r:{0,1}){
            int misses=0;
            for(auto& x:p[l])for(auto& y:q[r])if(!plain(x,y))++misses;
            cout<<"joint "<<l<<r<<" counts "<<p[l].size()<<" "<<q[r].size()
                <<" manual "<<misses<<endl;
            if(!l||!r)check(misses==0);
        }
    }
};
}
#ifndef CHECK_INTERNAL_GAPS
int main(){
    induction();
    alternating::Families f;
    f.prepare();
    f.generate();
    f.root();
}
#endif
