// CN(6,2): count the still open positions at the dyadic exceptional residues.
#define ZUSHI_LADDER_WORDS 7
#include "../../research-round-27/simplicial/layer_kernel.hpp"

namespace {
constexpr int small=512, span=2*T, start_row=H+T;
static_assert(top==416 && K*64==448 && D==131 && span==(1<<28));
int g[small][small];
bool possible[2][small];

void three(){
    // Direct mex on the 512-square. Values after taking the middle heap
    // are the XORs. The upper bound on each mex is the total heap size.
    for(int i=0;i<small;++i)for(int j=0;j<small;++j){
        bool bad[2*small]{};
        for(int x=0;x<i;++x)bad[g[x][j]]=bad[x^j]=true;
        for(int y=0;y<j;++y)bad[g[i][y]]=bad[i^y]=true;
        bad[i^j]=true;
        while(bad[g[i][j]])++g[i][j];
        assert(g[i][j]<=i+j+1);
    }
    for(int d:{109,131})for(int h=0;h<small;++h)
        possible[d==131][h]=h+d>=small || g[h][h+d]>K*64;
}

struct Count {
    int free=0, candidate=0;
    int residue[small]{};
};
Count counts[2];
int missed[D+1]{};
std::vector<std::pair<int,int>> events;
std::vector<int> critical;

void prepare(int d,int k,int label){
    const int m=1<<k;
    // A superset, not a list requiring any further Auxiliary Nim decisions.
    auto put=[=](int z){
        assert(-m<=z && z<0);
        for(int h=m+z;h<span;h+=m)
            events.emplace_back((h+span-start_row)%span,label);
    };
    for(int delta=1;delta<=d;++delta)put(-delta);
    for(int p=std::bit_floor(unsigned(d));p<m;p*=2)
        for(int a=d/2+(d%4==0);a<std::min(p,d);++a)
            put(-p+a-d);
}
} // namespace

int main(){
    three();
    for(int d=76;d<=D;++d)prepare(d,28,d);
    prepare(109,23,0);
    prepare(109,22,1);
    std::sort(events.begin(),events.end());
    assert(std::adjacent_find(events.begin(),events.end())==events.end());
    auto event=events.begin();

    initialize();
    std::array<int,top> expected{};
    for(int r=0;r<short_period;++r){
        expected.fill(-1);
        int count=difference_step(r,expected);
        scan<true>(r,expected,count,[](int,int){});
    }
    assert(compare()>=base && active==next_endpoints());
    Config initial{};
    for(int r=short_period;r<3*T;++r){
        if(r==T)initial=active;
        Future free=scan<false>(r,expected,0,[](int,int){});
        if(r<T)continue;
        for(int d:{109,131}){
            int z=path[r%block][d];
            assert(z==192 || z==K*64);
            if(z!=K*64 || !free.has(d))continue;
            auto& c=counts[d==131];
            ++c.free;
            if(possible[d==131][r%small]){
                ++c.candidate;
                ++c.residue[r%small];
            }
        }
        while(event!=events.end() && event->first==r-T){
            int label=event->second;
            int d=label<2?109:label;
            if(free.has(d) && path[r%block][d]==K*64){
                ++missed[label];
                if(label==131)critical.push_back(span-(H+r)%span);
            }
            ++event;
        }
    }
    assert(event==events.end() && common(initial,active)==top);
    std::printf("event checks %zu\n",events.size());
    for(int d:{109,131}){
        const auto& c=counts[d==131];
        std::printf("gap %d unresolved %d may be absent %d\n",d,c.free,c.candidate);
        for(int j=0;j<small;++j)
            if(c.residue[j])std::printf("  residue %d count %d\n",j,c.residue[j]);
    }
    std::printf("109, open events at 22 and 23 bits: %d %d\n",missed[1],missed[0]);
    assert(missed[0]==0 && missed[1]==2);
    std::printf("open events at 28 bits\n");
    for(int d=76;d<=D;++d)std::printf("%d:%d%c",d,missed[d],d%8==3?'\n':' ');
    std::sort(critical.begin(),critical.end());
    std::printf("131 unresolved centers, absolute values\n");
    for(int z:critical)std::printf("%d ",z);
    std::puts("");
}
