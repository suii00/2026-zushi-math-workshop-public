// Replay the remaining outside-root cases on the whole graph. Input is
// the list of rooted cores followed by the exceptions from all parts.
#include <unordered_map>
#define TWIN_LIBRARY
#include "check_twin_root.cpp"

namespace finish {
struct Template{
    int row,size,root,mark,flag;
    int edges[10];
};
long long tests,arms,forks,visits;
int largest;
unordered_map<Bits,int> seen;
bool reach(Bits s,int left){
    if(left<0)return false;
    auto z=seen.emplace(s,left);
    if(!z.second){
        if(z.first->second>=left)return false;
        z.first->second=left;
    }
    ++visits;
    if(s&bit(x)){
        for(int i=0;i<deg[x];i++){
            int y=adj[x][i];
            if((s&bit(y))&&reach(s^bit(x)^bit(y),left-1))return true;
        }
    }
    bool independent=true;
    for(int i=0;i<n;i++)if(s&bit(i)){
        for(int j=0;j<deg[i];j++){
            int y=adj[i][j];
            if(!(s&bit(y)))continue;
            independent=false;
            for(int k=0;k<deg[i];k++){
                int r=adj[i][k];
                if(!(s&bit(r))&&reach(s^bit(i)^bit(y)^bit(r),left-1))return true;
            }
        }
    }
    if(independent)return true;
    if(!(s&bit(x)))return reach(s|bit(x),left);
    if(reach(s^bit(x),left-1))return true;
    for(int i=0;i<deg[x];i++){
        int y=adj[x][i];
        if(!(s&bit(y))&&reach(s^bit(x)^bit(y),left-1))return true;
    }
    return false;
}

void full(int b,int i,int l,int j,int r,int stem){
    assert(l>0&&r>0&&l+r<=30&&b+l+r<=61);
    // The first arm endpoint becomes retained vertex v. Old interiors
    // shift by one. On a fork the branch after 'stem' steps is b+stem.
    u[m]=i+(i>=v);w[m]=v;h[m]=l-1;
    a=stem?b+stem:j+(j>=v);
    ++v;++m;armed=r;x=0;
    outside::prepare();
    assert(n==b+l+r&&a<n-r);
    int alpha=outside::exact(bit(n)-1);
    for(int y=stem?b:b+l;y<n;y++){
        // In the fork case y=b denotes the new retained vertex.
        x=y==b?v-1:y;
        outside::prepare();
        ++tests;
        bool ok=false;
        for(int k=0;k<8192;k++){
            outside::Proof z{};
            outside::play(k,0,alpha,z);
            if(n-5*(z.len+alpha-n)>=0){
                z.verify(alpha);ok=true;break;
            }
        }
        if(!ok){
            ++fullSearch;
            largest=max(largest,n);
            seen.clear();
            assert(reach(bit(n)-1,n+n/5-alpha));
        }
    }
    --v;--m;armed=0;
}

void run(){
    Template templates[67];
    for(int i=1;i<=66;i++){
        auto &z=templates[i];
        assert(cin>>z.row>>z.size>>z.root>>z.mark>>z.flag);
        assert(2<=z.size&&z.size<=7);
        for(int j=0;j<z.size+3;j++)assert(cin>>z.edges[j]);
    }
    char tag;
    int index,i,l,oldAlpha;
    while(cin>>tag){
        assert(cin>>index>>i>>l>>oldAlpha);
        assert(1<=index&&index<=66);
        auto &z=templates[index];
        v=z.size;m=v+3;
        int b=v;
        for(int j=0;j<m;j++){
            u[j]=z.edges[j]/10;w[j]=z.edges[j]%10;
            assert(cin>>h[j]);b+=h[j];
        }
        seed=31+index;x=z.root;
        if(tag=='A'){
            assert(i>=0&&i<b&&1<=l&&l<=14);
            ++arms;
            for(int r=1;r+l<=30;r++)full(b,i,l,z.root,r,0);
        }else{
            assert(tag=='Y'&&l==0&&i==z.root);
            ++forks;
            for(int k=3;k<=30;k++)for(int t=1;t<=k-2;t++)
                for(int p=1;2*p<=k-t;p++)full(b,i,t+p,0,k-t-p,t);
        }
    }
    assert(cin.eof());
    cout<<"arms "<<arms<<" forks "<<forks<<" tests "<<tests
        <<" all operations "<<fullSearch<<" peak "<<peak<<" visits "<<visits<<" largest "<<largest<<endl;
}
}
int main(){finish::run();}
