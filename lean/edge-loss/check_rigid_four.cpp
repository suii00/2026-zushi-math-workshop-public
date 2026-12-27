// RigidFour.md. A table vector has one entry per maximum
// independent set of a four-vertex component. Keep these entries
// together until the component meets an outside vertex.
#define CHECK_RIGID_EDGES
#include "check_rigid_edges.cpp"

namespace rigid_four {
using namespace rigid_edges;

struct Shape{
    Kids targets,blocks,ports;
    vector<Kids> assignments;
    explicit Shape(int type){
        // 0-1-2-3 is always the spanning tree.
        int g[4]={2,5,10,4};
        auto edge=[&](int i,int j){g[i]|=1<<j;g[j]|=1<<i;};
        if(type==1)edge(0,3);
        if(type>=2)edge(0,2);
        if(type==3)edge(1,3);
        if(type==4)edge(0,3);
        for(int s=0;s<16;s++)if(__builtin_popcount(s)==2){
            bool ok=true;
            for(int i=0;i<4;i++)if((s>>i&1)&&(g[i]&s))ok=false;
            if(ok)targets.push_back(s);
        }
        Kids minimal;
        for(int s=1;s<16;s++){
            if(any_of(targets.begin(),targets.end(),
                      [&](int i){return !(i&s);}))continue;
            if(any_of(minimal.begin(),minimal.end(),
                      [&](int i){return (i&s)==i;}))continue;
            minimal.push_back(s);
        }
        assignments.push_back({});
        for(int i:minimal)assignments.push_back({i});
        for(int i:minimal)for(int j:minimal)if(i<j&&!(i&j))
            assignments.push_back({i,j});
        ports=type==0?Kids{0,1}:type==2?Kids{1,2,3}:Kids{1};
    }
    Kids roles(int u)const{
        Kids out;
        for(int m:targets){
            int r=(m>>u)&1;
            for(int b:blocks)if(u==__builtin_ctz(m&b))r+=2;
            check(r==0||r==1||r==3);
            out.push_back(r);
        }
        return out;
    }
};

struct Four:Edges{
    Lists alone,extra;
    Kids below_entry,added;
    void prepare(){
        auto c=reduce(pool[entry]);
        alone=c.alone;
        extra=c.extra;
        // At the top edge the parent is outside. A type C child
        // cannot reserve a pair with this parent.
        for(int i:pool[entry]){
            auto t=T[i];
            t.flag=0;
            t.decomp.clear();
            t.tag=A;
            strip(t);
            below_entry.push_back(save(t));
        }
        below_entry=minimal(below_entry);
        cout<<"lists "<<extra.size()<<" "<<alone.size()
            <<" stripped C "<<below_entry.size()<<endl;
    }
    static void strip(Table& t){
        for(int j=0;j<N;j++)if(j/D>=W||j%D>=W)t.cells[j]=none;
    }
    int status(const Table& z){
        for(int i:{0,code("UD")})for(int j:{0,code("UD")})
            if(z.cells[i*D+j]>=0)return 0;
        for(int i:pool[Y])if(z.above(T[i]))return 1;
        for(int i:below_entry)if(z.above(T[i]))return 2;
        return 3;
    }
    using Joint=vector<Kids>;
    map<pair<Kids,vector<Joint>>,Joint> memo;
    static bool dominates(const Kids& a,const Kids& b){
        check(a.size()==b.size());
        for(size_t i=0;i<a.size();i++)
            if(!T[a[i]].above(T[b[i]]))return false;
        return true;
    }
    static void keep(Joint& p,const Kids& a){
        for(auto& b:p)if(dominates(a,b))return;
        erase_if(p,[&](const Kids& b){return dominates(b,a);});
        p.push_back(a);
    }

    array<int,4> count{};
    int roots=0,worst=100;
    Joint fold(const Shape& s,int u,int par,bool initial=false){
        auto role=s.roles(u);
        int n=role.size();
        vector<Joint> children;
        for(int v:{u-1,u+1})if(v>=0&&v<4&&v!=par)
            children.push_back(fold(s,v,u));
        bool compulsory=!children.empty()||
            all_of(role.begin(),role.end(),[](int r){return r==3;});
        auto key=make_pair(role,children);
        if(par>=0&&memo.count(key))return memo.at(key);

        Joint out;
        vector<Kids> cur(n);
        auto visit=[&](auto&& self,size_t j)->void{
            if(j<children.size()){
                for(auto& a:children[j]){
                    for(int i=0;i<n;i++)cur[i].push_back(a[i]);
                    self(self,j+1);
                    for(int i=0;i<n;i++)cur[i].pop_back();
                }
                return;
            }
            for(auto& t:compulsory?extra:alone){
                Kids item;
                Table z(A);
                int best=none;
                for(int i=0;i<n;i++){
                    auto g=append(cur[i],t);
                    if(role[i]==3)g=first(start[2],g);
                    int q=role[i]?A:B;
                    if(par>=0){
                        item.push_back(make(q,g));
                        continue;
                    }
                    if(initial&&best<0){
                        if(q==B)check(g.size()<=3);
                        int d=q==A?root_value(g):go(B,g,Root,true).gain();
                        best=max(best,d);
                    }
                    if(status(z)<3)continue;
                    auto b=lift(q,g);
                    if(q==B)strip(b);
                    plus_table(z,b,0);
                }
                if(par>=0){
                    keep(out,item);
                    continue;
                }
                if(initial){
                    check(best>=0);
                    ++roots;
                    worst=min(worst,best);
                }
                int d=status(z);
                count[d]++;
                if(d==3)common_target::retain(added,z);
            }
        };
        visit(visit,0);
        if(par>=0)memo[key]=out;
        return out;
    }

    void components(){
        for(int type=0;type<5;type++){
            Shape s(type);
            count={};
            roots=0;
            worst=100;
            for(int u:s.ports)for(auto& b:s.assignments){
                s.blocks=b;
                // With a marked diamond put the marked vertex at
                // vertex 0 by symmetry and use the first labelling.
                bool initial=u==1&&!b.empty()&&type!=4&&(type!=3||b[0]==1);
                fold(s,u,-1,initial);
            }
            cout<<"shape "<<type<<" assignments "<<s.assignments.size()
                <<" ports "<<s.ports.size()<<" outputs";
            for(int n:count)cout<<" "<<n;
            cout<<" roots "<<roots;
            if(roots)cout<<" min "<<worst;
            cout<<endl;
        }
        pool[Y]=minimal(append(pool[Y],added));
        cout<<"added "<<added.size()<<" final Y "<<pool[Y].size()<<endl;
    }

    void run(){
        saturate();
        branches();
        attach();
        prepare();
        components();
        expand();
        auto w=reduce(both()),c=reduce(others());
        cycles(w,c);
        starts(w,c);
    }
};
}

#ifndef CHECK_RIGID_FOUR
int main(){
    rigid_four::Four solver;
    solver.run();
}
#endif
