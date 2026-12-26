// Internal matching edges on a shortest path between two exceptional pairs.
#define CHECK_INTERNAL_GAPS
#include "check_alternate.cpp"

namespace internal_gaps {
using namespace transverse;
using alternating::needed;
using alternating::near;

struct Data{
    Options ia=extras(P[B]),ib=extras(collect({A,B}));
    Kids ra=mates(collect({L,Y})),rb=mates(P[J]);
    Kids anchors=P[A],far,seeds;

    Data(){
        for(auto& r:ia)for(int i:P[L])retain(anchors,go(A,join({i},r),Branch,true));
        for(int i:anchors)for(auto& r:ib)retain(far,side(join({i},r)).up);
        seeds=alternating::anchored(anchors,far,ib);
        cout<<"anchors "<<anchors.size()<<" far "<<far.size()<<" seeds "<<seeds.size()<<endl;
    }

    // Six classes in pairs A,B. A seed or an external match, the first
    // vertex of an internal match, and the second vertex of that match.
    using Family=array<Kids,6>;
    template<typename F>
    void rules(const Family& s,F put){
        auto b=join(s[1],s[5]),all=join(b,join(s[0],s[4]));
        auto left=reduce(b,ia),right=reduce(all,ib);
        for(int i:ra)for(auto& r:left)put(0,join({i},r));
        for(int i:rb)for(auto& r:right)put(1,join({i},r));
        for(auto& r:nonempty(s[1],ia))put(2,r);
        for(auto& r:nonempty(join(s[0],s[1]),ib))put(3,r);
        for(int i:s[3])for(auto& r:ia)put(4,join({i},r));
        for(int i:s[2])for(auto& r:ib)put(5,join({i},r));
    }
    void covered(){
        Family s;
        s[1]=seeds;
        set<Kids> seen[6];
        int rounds=0;
        for(;;){
            check(++rounds<=40);
            auto old=s;
            rules(old,[&](int k,const Kids& r){
                if(seen[k].insert(r).second)retain(s[k],lift(k%2,r));
            });
            if(old==s)break;
        }
        for(int i:seeds)check(!needed(s[1],T[i]));
        int verified=0;
        rules(s,[&](int k,const Kids& r){
            check(!needed(s[k],lift(k%2,r)));++verified;
        });
        cout<<"covered rounds "<<rounds<<" representatives";
        for(auto& v:s)cout<<" "<<v.size();
        cout<<" final "<<verified<<endl;

        Ends l[2],r[2];
        for(int k:{0,1}){
            int t=4*k;
            for(auto& g:nonempty(s[t+1],ia))keep(l[k],endpoint(A,g));
            for(auto& g:nonempty(join(s[t],s[t+1]),ib))keep(r[k],endpoint(B,g));
        }
        for(int k:{0,1})for(int t:{0,1})if(!k||!t){
            for(auto& a:l[k])for(auto& b:r[t])check(plain(a,b));
            cout<<"paired "<<k<<t<<" "<<l[k].size()<<" "<<r[t].size()<<endl;
        }
    }

    // On the alternating odd path use S or SS on one arm, U on
    // the other arm. The second S costs one target peg.
    void long_odd(){
        int c=code("S"),d=code("SS"),u=code("U");
        vector<array<int,3>> choices={{c,u,0},{d,u,2},{u,c,0},{u,d,2}};
        int worst=1000;
        for(int i:seeds)for(int j:seeds){
            int best=none;
            for(auto [a,b,e]:choices)for(auto [p,q,f]:choices){
                int x=T[i].cells[a*D+p],y=T[j].cells[b*D+q];
                if(x!=none&&y!=none)best=max(best,x+y-e-f);
            }
            worst=min(worst,best);
        }
        cout<<"odd S or SS "<<seeds.size()*seeds.size()<<" worst "<<worst<<endl;
        check(worst>=-12);
    }

    // Short odd path. If any cover vertex has residual children,
    // take the one closest to an end. At most one preceding pair
    // and at most three following pairs can occur for k <= 9.
    void extras_odd(){
        Kids h=seeds,small;
        for(int t=1;t<=3;t++){
            auto old=h;
            for(int i:old){
                int m=save(lift(A,{i}));
                for(auto& r:ib)retain(h,lift(B,join({m},r)));
            }
            if(t==1)small=h;
        }
        Ends l,r;
        for(int i:small){
            int m=save(lift(A,{i}));
            for(auto& g:ib)if(!g.empty())keep(l,endpoint(B,join({m},g)));
        }
        for(int i:h)keep(r,endpoint(A,{i}));
        cout<<"odd extras "<<small.size()<<" "<<h.size()
            <<" ends "<<l.size()<<" "<<r.size()<<endl;
        for(auto& a:l)for(auto& b:r)check(plain(a,b));
    }

    // No remaining children along the path. In unresolved pairs
    // keep the whole right arm ending at p1 for a check at x.
    map<int,Ends> other;
    Kids safe;
    int retries=0;
    void bare_odd(){
        map<int,Ends> line;
        for(int i:seeds){
            int j=i;
            for(int t=1;t<=9;t++){
                auto w=endpoint(t%2?A:B,{j});
                line[i].push_back(w);
                j=save(w.up);
            }
        }
        int count=0;
        for(int i:seeds){
            for(int j:seeds)for(int k=3;k<=9;k+=2){
                auto& a=line[i];auto& b=line[j];
                bool ok=false;
                for(int t=1;t<k;t++)if(plain(a[t-1],b[k-t-1])){ok=true;break;}
                if(ok)continue;
                Virt x,y;x.up=T[i];y.up=T[j];
                if(plain(x,b[k-1])||plain(y,a[k-1]))continue;
                keep(other[i],b[k-1]);++count;
            }
            if(other[i].empty())safe.push_back(i);
        }
        cout<<"odd bare "<<4*seeds.size()*seeds.size()
            <<" unresolved "<<count<<" safe "<<safe.size()<<endl;
    }
    void retry(const Virt& x){
        ++retries;
        for(int i:seeds)if(x.up.above(T[i])&&
                all_of(other[i].begin(),other[i].end(),[&](const Virt& t){return plain(x,t);}))return;
        check(false);
    }
    void certify_ends(){
        for(int b:anchors)for(int y:far)for(auto& r:ib){
            auto g=join({b,y},r);
            if(needed(safe,near(g)))retry(left(g));
        }
        cout<<"odd distinct retries "<<retries<<endl;
        retries=0;
        map<int,Kids> pending;
        for(int y:far)for(int k=0;k<int(ib.size());++k)
            if(needed(safe,near(join({y},ib[k]))))pending[y].push_back(k);
        for(int b:anchors)for(auto& r:ib){
            auto h=side(join({b},r));
            int y=-1;
            for(int i:far)if(h.up.above(T[i])&&
                (y<0||pending[i].size()<pending[y].size()))y=i;
            check(y>=0);
            int a=-1,c=-1;
            for(int k:pending[y]){
                if(a<0)a=save(h.up);
                auto g=join({a},ib[k]);auto z=near(g);
                if(!needed(safe,z))continue;
                if(c<0)c=save(side(r).up);
                auto f=join({b,c},ib[k]);plus_table(z,near(f),0);
                if(!needed(safe,z))continue;
                auto w=left(g),u=left(f);
                plus_table(w.up,u.up,0);plus_table(w.down,u.down,0);
                retry(w);
            }
        }
        cout<<"odd shared retries "<<retries<<endl;
    }
};
}

int main(){
    induction();
    internal_gaps::Data d;
    d.covered();
    d.long_odd();
    d.extras_odd();
    d.bare_odd();
    d.certify_ends();
}
