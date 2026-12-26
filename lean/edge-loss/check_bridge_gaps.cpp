// The two marked edges are connected by a path of bridges. All lengths.
#define CHECK_ADJACENT_GAPS
#include "check_one_gap.cpp"

namespace bridge {
using Ends=vector<Virt>;

// The inner endpoint x has only its child y. Start at y instead of x.
// The path is the child of x. No reservation on either of these edges.
void from_far(Virt& x,const Virt& y){
    auto& records=scripts(1,Branch)[1];
    for(auto& a:records)if(a.top<W&&a.child[0]<W)
    for(auto& b:records)if(b.top<W&&b.child[0]<W){
        int v=y.down.cells[a.top*D+b.top];
        if(v==none)continue;
        int& h=x.down.cells[a.child[0]*D+b.child[0]];
        h=max(h,v+2*(a.value+b.value));
    }
}

Ends distal(const vector<Kids>& rest,Kids anchors){
    Ends out;
    for(int i:anchors)for(auto r:rest){
        r.insert(r.begin(),i);
        keep(out,side(r));
    }
    return out;
}
Ends ends(const vector<Kids>& rest,const Ends& far){
    Ends out;
    for(auto& y:far){
        int i=save(y.up);
        for(auto r:rest){
            r.insert(r.begin(),i);
            auto a=side(r);
            if(r.size()==1)from_far(a,y);
            keep(out,a);
        }
    }
    return out;
}

// A mask is an upper bound on the plays in which the last path vertex
// belongs to the target. Bit 1 is for the first play, bit 0 for the second.
struct Path{
    array<array<int,4>,N> a;
    Path(){for(auto& v:a)v.fill(none);}
    explicit Path(const Table& t){
        for(int i=0;i<N;i++)a[i].fill(t.cells[i]);
    }
    bool above(const Path& v)const{
        for(int i=0;i<N;i++)for(int k=0;k<4;k++)if(a[i][k]<v.a[i][k])return false;
        return true;
    }
};

int mask(const Record& a,const Record& b){return 2*(a.value>0)+(b.value>0);}
// Read the records for role I. Keep an occupied vertex or a vacancy used
// in a pair. An unused vacancy need not be selected. The path pays -2 per
// vertex. The upper edge has no reservation after any positive number of steps.
Path extend(const Path& t){
    Path v;
    auto& r=scripts(1,Branch)[0];
    for(auto& a:r)if(a.top<W)for(auto& b:r)if(b.top<W){
        int m=mask(a,b);
        int w=t.a[a.child[0]*D+b.child[0]][3-m];
        if(w==none)continue;
        int& z=v.a[a.top*D+b.top][m];
        z=max(z,w+2*(a.value+b.value)-2);
    }
    for(auto& c:v.a)for(int k:{1,2})for(int i=0;i<4;i++)if(i&k)c[i]=max(c[i],c[i-k]);
    return v;
}
// Start with a vacancy between the two path sections.
int join(const Path& a,const Path& b){
    int z=none;
    auto& r=scripts(2,Root)[0];
    for(auto& p:r)for(auto& q:r){
        int k=3-mask(p,q);
        int x=a.a[p.child[0]*D+q.child[0]][k],y=b.a[p.child[1]*D+q.child[1]][k];
        if(x!=none&&y!=none)z=max(z,x+y+2*(p.value+q.value)-2);
    }
    return z;
}
// Start at x or y instead.
int close_at(const Table& endpoint,const Path& path){
    int z=none;
    for(int i=0;i<N;i++)if(endpoint.cells[i]!=none&&path.a[i][3]!=none)
        z=max(z,endpoint.cells[i]+path.a[i][3]);
    return z;
}

using Row=vector<Path>;
Row run(const Table& t,int n){
    Row v;v.reserve(n+1);
    v.emplace_back(t);
    for(int i=1;i<=n;i++)v.push_back(extend(v.back()));
    return v;
}

int short_score(const Virt& x,const Row& a,const Virt& u,const Row& b,int n,int goal){
    int best=max(close_at(x.down,b[n]),close_at(u.down,a[n]));
    for(int i=0;i<n&&best<goal;i++)best=max(best,join(a[i],b[n-i-1]));
    return best;
}

// The first ten steps have a common lower bound preserved by one step.
// For the one exceptional left endpoint test both parities separately.
void long_paths(const Ends& all,const vector<Row>& path){
    int m=int(all.size());
    int sample=-1;
    for(int i=0;i<m;i++){
        bool ok=true;
        for(auto& p:path)if(!p[10].above(path[i][10])){ok=false;break;}
        if(ok){sample=i;break;}
    }
    check(sample>=0);
    auto& w=path[sample][10];
    check(extend(w).above(w));
    Kids bad;
    for(int i=0;i<m;i++)
        if(max(join(path[i][0],w),close_at(all[i].down,w)) < -8)bad.push_back(i);
    check(bad.size()==1);
    int i=bad[0];auto& r=path[i];
    check(extend(r[11]).above(r[10]));
    for(int t:{0,1})
        check(max(join(r[0],r[11-t]),close_at(all[i].down,r[10+t]))>=-8);
    cout<<"common profile after 10, exceptional endpoints "<<bad.size()<<endl;
}

// Additional left-end choices against a fixed right endpoint.
// These are needed for lengths 5 and 7 only.
struct Rescue{
    const Virt& right;
    const Row& b;
    vector<int> lengths;
    map<Kids,bool> memo;
    Kids passed;
    bool can(const Table& t,const Table& d,bool extra=false)const{
        for(int k:lengths){
            int n=k+int(extra);
            auto p=run(t,n);
            // If x is now part of the path, the unnormalised charge has
            // not changed (k is odd). The new path test uses length n.
            int goal=-2*(n/2);
            int z=max(close_at(d,b[n]),close_at(right.down,p[n]));
            for(int i=0;i<n&&z<goal;i++)z=max(z,join(p[i],b[n-i-1]));
            if(z<goal)return false;
        }
        return true;
    }
    bool quick(const Kids& r){
        if(auto it=memo.find(r);it!=memo.end())return it->second;
        auto h=go(B,r,Branch,true);
        for(int i:passed)if(h.above(T[i]))return memo[r]=true;
        if(!can(h,Table(B)))return memo[r]=false;
        erase_if(passed,[&](int i){return T[i].above(h);});
        passed.push_back(save(h));
        return memo[r]=true;
    }
    void forced(const Kids& r){
        if(r.size()<=3){
            if(quick(r))return;
            auto v=side(r);
            check(can(v.up,v.down));
            return;
        }
        check(r.size()==4);
        Table total(B);
        for(int m=1;m<15;m++){
            Kids x,y;
            for(int i=0;i<4;i++)(m>>i&1?x:y).push_back(r[i]);
            int d=loop(x);if(d==none)continue;
            if(d>=0&&quick(y))return;
            plus_table(total,go(B,y,Branch,true),d);
        }
        check(can(total,Table(B)));
    }
    void verify(const vector<Kids>& rest,const Ends& far){
        // x has no neighbour on its own side except y.
        for(auto& y:far)check(can(y.up,y.down,true));
        // The two vertices have a common singleton neighbour.
        auto single=distal(rest,{save(go(A,{}))});
        for(auto& v:ends(rest,single))check(can(v.up,v.down));

        // Root a non-singleton component at a neighbour of x. Delete all
        // children with an empty-word entry first. Keep at least one child.
        Kids nonleaf;
        for(int i:collect({A,B})){
            bool empty=false;
            for(int t:{0,W})for(int j=0;j<D;j++)
                if(T[i].cells[t*D+j]!=none||T[i].cells[j*D+t]!=none)empty=true;
            if(empty)check(loop({i})>=0);
            else nonleaf.push_back(i);
        }
        vector<Kids> lists;
        for(int i:nonleaf){
            lists.push_back({i});
            if(loop({i})>=0)continue;
            for(int j:nonleaf)if(j>=i&&loop({j})<0){
                lists.push_back({i,j});
                if(loop({i,j})>=0)continue;
                for(int k:nonleaf)if(k>=j&&loop({k})<0&&loop({i,k})<0&&loop({j,k})<0){
                    check(loop({i,j,k})>=0);
                    lists.push_back({i,j,k});
                }
            }
        }
        Kids r;
        for(auto& s:rest){
            auto p=side(s).up;
            if(any_of(r.begin(),r.end(),[&](int i){return p.above(T[i]);}))continue;
            erase_if(r,[&](int i){return T[i].above(p);});
            r.push_back(save(p));
        }
        for(int y:r)for(auto x:lists){
            x.insert(x.begin(),y);
            forced(x);
        }
        cout<<"right exception, lengths";
        for(int n:lengths)cout<<" "<<n;
        cout<<", singleton sides "<<single.size()<<", forced contexts "
            <<lists.size()<<" x "<<r.size()<<endl;
    }
};

void test(){
    auto rest=extras(collect({A,B}));
    auto far=distal(rest,P[A]);
    auto all=ends(rest,far);
    cout<<"distal "<<far.size()<<" endpoints "<<all.size()<<endl;
    vector<Row> path;
    for(auto& v:all)path.push_back(run(v.up,11));
    long_paths(all,path);
    map<int,set<int>> todo;
    long long pairs=0,shortfall=0;
    for(int n=1;n<=10;n++)for(int i=0;i<int(all.size());i++)for(int j=i;j<int(all.size());j++){
        int goal=max(-8,-2*(n/2));
        int s=short_score(all[i],path[i],all[j],path[j],n,goal);
        ++pairs;
        if(s>=goal)continue;
        check((n==5||n==7)&&s>=goal-2);
        todo[j].insert(n);++shortfall;
    }
    cout<<"short cases "<<pairs<<" shortfall "<<shortfall<<endl;
    for(auto& [i,ns]:todo){
        Rescue r{all[i],path[i],Kids(ns.begin(),ns.end()),{},{}};
        r.verify(rest,far);
    }
}
}

int main(){
    induction();
    bridge::test();
}
