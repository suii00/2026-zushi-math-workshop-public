// Additional induction and root test in MatchingGap.md.
#define CHECK_GAP
#include "check_konig_half.cpp"

// The endpoint of the distinguished pair not starting empty
// must become vacant to accommodate removed child groups.
int side(const vector<int>& children){
    auto p=go(O,children,Branch,true);
    if(children.empty())for(int i=0;i<D;i++)for(int j=0;j<D;j++)
        if(i%W==0||j%W==0)p.cells[i*D+j]=none;
    return save(p);
}
int attempt(vector<int> x,int partner){
    x.insert(x.begin(),partner);
    return go(B,x,Root).gain();
}
int both(const vector<int>& x,int a,const vector<int>& y,int b){
    int v=attempt(y,a);
    if(x.size()<3)v=max(v,attempt(x,b));
    if(x.size()+y.size()==1){
        // Different initial holes in the two plays. S leaves a single
        // peg at an endpoint, UR leaves neither endpoint occupied.
        auto& t=T[(x.empty()?y:x)[0]];
        int z=t.cells[code("S")*D+code("UR")];
        if(z!=none)v=max(v,z-4+10);
    }
    return v;
}
void test_pair(){
    auto all=collect({A,B});
    vector<vector<int>> sets={{}};
    for(int i:all)if(loop({i})<0){
        sets.push_back({i});
        for(int j:all)if(i<=j&&loop({j})<0&&loop({i,j})<0)
            sets.push_back({i,j});
    }
    vector<int> ids;
    for(auto& x:sets)ids.push_back(side(x));
    int n=sets.size();
    map<int,int> count;
    for(int i=0;i<n;i++)for(int j=max(i,1);j<n;j++){
        int v=both(sets[i],ids[i],sets[j],ids[j]);
        check(v>=6);count[v]++;
    }
    cout<<"families "<<n<<endl;
    for(auto [v,c]:count)cout<<"gain "<<v<<" cases "<<c<<endl;

    // Both sides reduce to the empty family. Put back one
    // inclusion-minimal closed group containing a nonleaf.
    map<int,int> packs;
    int leaves=0;
    auto pack=[&](vector<int> x){
        int v=both(x,side(x),{},ids[0]);
        if(v<6){
            check(x.size()==1&&T[x[0]].tag==A&&T[x[0]].cells[0]!=none);
            ++leaves;
        }else ++packs[v];
    };
    for(int i:all){
        if(loop({i})>=0){pack({i});continue;}
        for(int j:all)if(i<=j&&loop({j})<0){
            if(loop({i,j})>=0){pack({i,j});continue;}
            for(int k:all)if(j<=k&&loop({k})<0&&loop({k,i})<0&&loop({k,j})<0){
                check(loop({i,j,k})>=0);
                pack({i,j,k});
            }
        }
    }
    cout<<"leaf exceptions "<<leaves<<endl;
    for(auto [v,c]:packs)cout<<"group "<<v<<" cases "<<c<<endl;
}
int main(){
    induction();
    test_pair();
}
