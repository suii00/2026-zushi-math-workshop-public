// Gaps at the right end of a path of five heaps in CN(6,2).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string_view>

#ifdef NDEBUG
#error Assertions are required
#endif

namespace {
constexpr int size=1024, epoch=1<<20, period=6*size;
constexpr int first=epoch+period;
constexpr std::array<int,12> candidates{4,8,12,16,32,48,64,128,192,256,512,768};
constexpr int count=candidates.size();

// Retain g_i(x)-x for odd x only, after checking the return.
short delta[period/2][size]{};
using Word=std::uint64_t;
constexpr int words=2*size/64;
using Bits=std::array<Word,words>;
std::array<Bits,size> used{},before{};

void fill(){
    for(int c=0;c<epoch+period;c+=size){
        if(c==epoch)before=used;
        for(int t=0;t<size;++t){
            Bits column{};
            for(int i=0;i<size;++i){
                int n=i^t, k=n/64;
                Word mark=Word(1)<<(n%64);
                column[k]|=mark;
                used[i][k]|=mark;
                // By the XOR bound the mex cannot lie in a preceding word.
                Word free=~(column[k]|used[i][k]);
                while(!free){
                    ++k;
                    assert(k<words);
                    free=~(column[k]|used[i][k]);
                }
                int g=k*64+std::countr_zero(free);
                assert(n<g && g<=i+t+1);
                column[k]|=free&-free;
                used[i][k]|=free&-free;
                if(c>=epoch && (t&1))delta[(c+t-epoch)/2][i]=short(g-t);
            }
        }
        for(auto& bits:used)for(int k=0;k<words/2;++k){
            bits[k]=bits[k+words/2];
            bits[k+words/2]=0;
        }
    }
    assert(used==before);
}

int row(int s){
    assert(s>=epoch && s%2==1);
    return ((s-epoch)%period)/2;
}
int G(int s,int i){
    assert(0<=i && i<size);
    return s+delta[row(s)][i];
}

int R(int b,int t){
    int z=b+t+1;
    if((t&1)||!(b&t))return z;
    return z-2-(((b-2)&t)?0:(t&-t));
}

// Are all even left ends b in [s-a,s) ruled out by the two direct moves?
bool below(int s,int a){
    assert((s&1) && (a&1) && a<size);
    for(int b=s-a;b<s;b+=2){
        bool hit=false;
        for(int i=a;i>=0;--i)if(R(b,i)==s || G(s,i)==b){
            hit=true;
            break;
        }
        if(!hit)return false;
    }
    return true;
}

// If left end b=s+u+1 and right end C+s, then u < a < limit.
int limit[period/2][count]{};
bool possible(int s,int a,int k){
    return candidates[k]<a && a<limit[row(s)][k];
}
void bounds(){
    for(int s=first+1;s<first+period;s+=2)for(int k=0;k<count;++k){
        int u=candidates[k], b=s+u+1;
        int& n=limit[row(s)][k];
        n=u;
        while(n<size && G(s,n)!=b)++n;
        int a=u+1;
        if(n<=a+1 || !below(s,a))continue;
        bool clear=true;
        for(int j=0;j<k;++j)if(possible(s,a,j))clear=false;
        if(clear)n=a+1;
    }
}
bool exists(int d,int a){
    int s=d+a;
    if(!below(s,a))return false;
    for(int k=0;k<count;++k)if(possible(s,a,k))return false;
    return true;
}
bool direct(int d,int a){
    if(!(d&a))return false;
    for(int k=0;k<count;++k)if(possible(d-candidates[k]-1,a,k))return false;
    return true;
}
unsigned mask(int d,int a,bool second){
    unsigned answer=0;
    for(int k=0;k<count;++k){
        int s=d-candidates[k]-1;
        if(possible(s,a,k) && !(second && direct(s-a,a)))answer|=1u<<k;
    }
    return answer;
}

void verify(){
    int cases=0, extra=0, minimum=size, margin=size, maximum=0;
    std::array<int,10> by_power{};
    for(int d=first;d<first+period;d+=2){
        int residue=d%size;
        if(!residue)continue;
        int q=std::bit_floor(unsigned(residue));
        ++cases;
        ++by_power[std::countr_zero(unsigned(q))];
        unsigned initial=0, final=0, whole=0;
        int pairs=0, positive_bits=0;
        for(int a=1;a<size;a+=2)if(d&a){
            ++positive_bits;
            whole|=mask(d,a,true);
            int small=a%q;
            if((d&small)||!exists(d,small))continue;
            ++pairs;
            initial|=mask(d,a,false);
            final|=mask(d,a,true);
        }
        if(pairs<=std::popcount(initial))++extra;
        assert(pairs>std::popcount(final));
        minimum=std::min(minimum,positive_bits-std::popcount(whole));
        maximum=std::max(maximum,std::popcount(whole));
        margin=std::min(margin,pairs-std::popcount(final));
    }
    std::printf("cases %d second %d margin %d min classes %d max exceptions %d\n",
                cases,extra,margin,minimum,maximum);
    std::printf("by power");
    for(int k=1;k<10;++k)std::printf(" %d",by_power[k]);
    std::puts("");
}
} // namespace

int main(int argc,char** argv){
    fill();
    if(argc==2 && std::string_view(argv[1])=="--odd"){
        for(const auto& values:delta){
            for(short v:values)std::printf("%d ",int(v));
            std::puts("");
        }
        return 0;
    }
    assert(argc==1);
    bounds();
    verify();
}
