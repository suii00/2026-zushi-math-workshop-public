// Use a separate state for each phase, without the simultaneous panel update.
#define ZUSHI_UPPER 527
namespace {
constexpr int copies=16;
[[maybe_unused]] void solve();
[[maybe_unused]] void output();
}
#include "seeds.hpp"
#include "phase_kernel.hpp"

namespace {
constexpr int target=0xff00;
Faces::Bundle states{};
constexpr int final_offset=5122205;
struct Span{
    int pivot[copies]{};
    int rank=0;
    int reduce(int w) const{
        while(w){
            int v=pivot[std::countr_zero(unsigned(w))];
            if(!v)break;
            w^=v;
        }
        return w;
    }
    void add(int w){
        w=reduce(w);
        if(w){
            pivot[std::countr_zero(unsigned(w))]=w;
            ++rank;
        }
    }
};

void check_degree(int r,int expected,int relation){
    std::vector<int> cols;
    for(int b=cut;b<upper;++b)for(int i=0;i<b;++i){
        int v=0;
        for(int j=0;j<copies;++j)
            if(states[j][b-cut].has(i))v|=1<<j;
        if(v&1)v^=0xffff;
        if(v)cols.push_back(v);
    }
    std::sort(cols.begin(),cols.end());
    cols.erase(std::unique(cols.begin(),cols.end()),cols.end());
    std::printf("offset %d columns",r);
    for(int m:cols)std::printf(" %04x",m);
    std::puts("");

    if(expected>1){
        assert(std::popcount(unsigned(relation))%2==0);
        assert(std::popcount(unsigned(relation&target))%2==1);
        for(int m:cols){
            assert(std::popcount(unsigned(relation&m))%2==0);
            if(expected==3)for(int n:cols)
                assert(std::popcount(unsigned(relation&m&n))%2==0);
        }
    }
    Span combinations;
    int answer=0;
    std::printf("ranks");
    for(int d=1;d<=3;++d){
        if(d==1)for(int x:cols)combinations.add(x);
        if(d==2)for(int x:cols)for(int y:cols)combinations.add(x&y);
        if(d==3)for(int x:cols)for(int y:cols)for(int z:cols)combinations.add(x&y&z);
        std::printf(" %d",combinations.rank);
        if(!answer && !combinations.reduce(target))answer=d;
    }
    std::printf(" degree %d\n",answer);
    assert(answer==expected);
}

void advance(int r){
    auto a=initial_choices(r);
    low.step(r,a,[](int,int){});
    Future allowed;
    for(int k=0;k<K;++k)allowed.x[k]=a.get(r,k);
    for(auto& state:states){
        auto left=allowed;
        for(int b=cut;b<upper;++b){
            auto& x=state[b-cut];
            if(!x.has(0)){
                for(int k=0;k<K;++k){
                    Word w=left.x[k]&extra[r%block][b-top].x[k]&~x.x[k];
                    if(w){
                        Word bit=w&-w;
                        x.x[k]|=bit;
                        left.x[k]^=bit;
                        break;
                    }
                }
            }
            x.advance();
        }
    }
}
} // namespace

int main(){
    load_seeds(cut,upper,copies);
    std::string unused;
    assert(!(std::cin>>unused) && std::cin.eof());
    prepare();
    states.fill(high_ring.to_config());
    for(auto [j,b,i]:toggles)
        states[j][b-cut].x[i/64]^=Word(1)<<(i%64);
    check_degree(0,1,0);
    for(int r=0;r<final_offset;++r){
        advance(r);
        if(r+1==647)check_degree(r+1,2,0x9108);
    }
    check_degree(final_offset,3,0x9b64);
}
