// ConnectedPairs.md. Reuse the ordinary induction and the two-edge arms.
#define CHECK_CONNECTED_PAIRS
#include "check_adjacent_gaps.cpp"

namespace connected_pairs {
using Ends=vector<Virt>;
using Triple=array<int,3>;

// The two central vertices r,s may both use the same branch z. A jump
// over z with the other two sites r and s is deliberately excluded.
const map<Triple,int>& records(){
    static map<Triple,int> scores;
    if(!scores.empty())return scores;
    const Triple parents={3,1,2}; // z at either site, x only at r, u only at s
    set<array<int,5>> seen;
    auto visit=[&](auto&& self,int o,int v,Triple w)->void{
        if(*min_element(w.begin(),w.end())<0)return;
        v|=3^o;
        if(!seen.insert({o,v,w[0],w[1],w[2]}).second)return;
        if(v==3){
            int f=(o&1)+(o>>1);
            for(int p=0;p<=min(f,1);p++){
                auto t=w;t[0]+=W*p;
                auto [it,fresh]=scores.emplace(t,-2*(f-p));
                if(!fresh)it->second=max(it->second,-2*(f-p));
            }
        }
        auto move=[&](int change,int i,char a,int j=-1,char b=' '){
            auto e=w;e[i]=code(words[w[i]]+a);
            if(j>=0)e[j]=code(words[w[j]]+b);
            self(self,o^change,v,e);
        };
        for(int i=0;i<3;i++)for(int t:{1,2})if(parents[i]&t){
            if(o&t){
                move(t,i,'D');
                move(3,i,o==3?'R':'S');
                for(int j=0;j<3;j++)if(i!=j&&(parents[j]&t))move(t,i,'S',j,'R');
            }else move(t,i,'U');
        }
    };
    for(int o:{0,1,2})visit(visit,o,0,{});
    return scores;
}

bool core(int z,int x,int u){
    check(T[z].tag==A&&T[x].tag==B&&T[u].tag==B);
    for(auto& [a,p]:records())for(auto& [b,q]:records()){
        int i=T[z].cells[D*a[0]+b[0]],j=T[x].cells[D*a[1]+b[1]],k=T[u].cells[D*a[2]+b[2]];
        if(i!=none&&j!=none&&k!=none&&i+j+k+2*(p+q)>=0)return true;
    }
    return false;
}

void chain(const Kids& anchors,const vector<Kids>& rest){
    // If either arm is ordinary or can be closed, AdjacentGaps applies.
    Kids hard;
    for(auto m:branches(rest))retain(hard,T[m.id]);
    vector<Kids> lists;
    for(int i:hard)for(auto r:rest)if(!close_mark({i,0,false},r)){
        check(r.size()<=1);r.push_back(i);lists.push_back(r);
    }
    Ends any,matched;
    for(auto r:lists)for(int a:anchors){
        auto t=r;t.insert(t.begin(),a);
        auto h=side(t);
        keep(any,h);
        if(T[a].gain()==none)keep(matched,h);
    }
    for(auto& x:any)for(auto& y:matched)check(plain(x,y));
    cout<<"chain arms "<<hard.size()<<" lists "<<lists.size()
        <<" sides "<<any.size()<<" "<<matched.size()<<endl;

    // A shared branch belongs to just one side in the first two tests.
    int more=0;
    for(int z:P[A]){
        vector<pair<Virt,Virt>> choices;
        for(auto r:lists){
            auto a=side(r);r.insert(r.begin(),z);
            choices.emplace_back(a,side(r));
        }
        for(auto& [l,a]:choices)for(auto& [r,b]:choices){
            if(plain(a,r)||plain(l,b))continue;
            ++more;
            check(l.kids.size()==1&&r.kids.size()==1);
            check(core(z,l.kids[0],r.kids[0]));
        }
    }
    cout<<"shared "<<P[A].size()*lists.size()*lists.size()<<" core "<<more
        <<" records "<<records().size()<<endl;
}

// An upper edge joining two sites outside the independent set cannot
// be reserved. In side() the down projection enforces this restriction.
Virt combine(const Kids& x){
    if(x.size()<=3)return side(x);
    check(x.size()==4);
    Virt out;
    for(int m=1;m<15;m++){
        Kids p,t;
        for(int i=0;i<4;i++)(m>>i&1?p:t).push_back(x[i]);
        int d=loop(p);if(d==none)continue;
        static map<Kids,Virt> cache;
        if(!cache.count(t))cache[t]=side(t);
        auto& w=cache.at(t);
        plus_table(out.up,w.up,d);
        plus_table(out.down,w.down,d);
    }
    return out;
}

// The bits keep the availability of the two explicit plays, even when
// representatives with different children are compared.
struct Piece{
    Virt v;
    int bits;
    bool above(const Piece& p)const{
        return (bits&p.bits)==p.bits&&v.above(p.v);
    }
};
using Pieces=vector<Piece>;
void insert(Pieces& a,const Piece& u){
    for(auto& p:a)if(u.above(p))return;
    erase_if(a,[&](auto& p){return p.above(u);});
    a.push_back(u);
}

void fork(const Kids& anchors,const vector<Kids>& rest){
    Kids full;
    Pieces far,small,arms;
    int s=code("S"),ur=code("UR"),urur=code("URUR");
    for(int i:anchors)for(auto t:rest){
        t.insert(t.begin(),i);
        auto z=side(t);
        retain(full,z.up);
        int a=0,b=0;
        if(t.size()==1){
            if(T[i].cells[D*s+s]>=-2)a=1;
            if(T[i].cells[D*s+urur]>=2)b|=1;
            if(T[i].cells[D*ur+s]>=0)b|=2;
        }
        insert(small,{z,a});
        z.down=Table(B); // Only the full table of y or v will be used.
        insert(far,{z,b});
    }
    for(auto& y:far){
        int i=save(y.v.up);
        for(auto t:rest){
            t.insert(t.begin(),i);
            insert(arms,{side(t),t.size()==1?y.bits:0});
        }
    }
    cout<<"fork short "<<small.size()<<" far "<<far.size()
        <<" arms "<<arms.size()<<endl;

    // At least one ordinary child remains at r before considering u.
    Kids long_full;
    for(int i:full)for(auto t:rest){
        t.insert(t.begin(),i);
        retain(long_full,side(t).up);
    }
    Ends centre;
    for(int j:full)for(auto t:rest)if(!t.empty()){
        t.insert(t.begin(),j);keep(centre,side(t));
    }
    int counts[3]={};
    for(int i:long_full)for(auto t:rest)if(!t.empty()&&loop({i})<0){
        if(t.size()==2&&(loop({i,t[0]})>=0||loop({i,t[1]})>=0))continue;
        ++counts[t.size()];t.insert(t.begin(),i);
        for(int j:full){auto g=t;g.insert(g.begin(),j);keep(centre,combine(g));}
    }
    for(auto& x:arms)for(auto& r:centre)check(plain(x.v,r));
    cout<<"full "<<full.size()<<" "<<long_full.size()<<" extra "<<counts[1]<<" "
        <<counts[2]<<" centres "<<centre.size()<<endl;

    // With no ordinary child at r, try each of the three incident edges.
    Kids index;
    for(auto& p:arms)index.push_back(save(p.v.up));
    int pairs=0,third=0,last=0;
    for(auto& p:small){
        int h=save(p.v.up);
        Ends sides;
        for(int i:index)sides.push_back(side({h,i}));
        for(int i=0;i<int(index.size());i++)for(int j=0;j<=i;j++){
            ++pairs;
            auto& l=arms[i];auto& r=arms[j];
            if(plain(l.v,sides[j])||plain(r.v,sides[i]))continue;
            ++third;
            if(plain(p.v,side({index[i],index[j]})))continue;
            ++last;
            check(p.bits&&(((l.bits&1)&&(r.bits&2))||((l.bits&2)&&(r.bits&1))));
        }
    }
    cout<<"bare "<<pairs<<" third edge "<<third<<" explicit "<<last<<endl;
}

void run(){
    auto rest=extras(collect({A,B}));
    Kids anchors=P[A];
    for(auto t:extras(P[B]))for(int i:P[L]){
        auto g=t;g.insert(g.begin(),i);
        retain(anchors,go(A,g,Branch,true));
    }
    cout<<"anchors "<<anchors.size()<<endl;
    chain(anchors,rest);
    fork(anchors,rest);
}
}
int main(int argc,char** argv){
    if(argc==2&&string(argv[1])=="--core"){
        for(auto& [w,d]:connected_pairs::records())
            cout<<w[0]<<" "<<w[1]<<" "<<w[2]<<" "<<d<<'\n';
        return 0;
    }
    check(argc==1);
    induction();
    connected_pairs::run();
}
