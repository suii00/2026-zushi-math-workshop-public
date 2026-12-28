// Exact membership tests in three-heap rows up to the next power of two.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

namespace {
using Word=std::uint64_t;
constexpr int n=1<<14;

template<int width>
struct Row {
    Word value[width/64]{};
    void add(int i){
        assert(0<=i && i<width);
        value[i/64]|=Word(1)<<(i%64);
    }
    bool has(int i)const{
        return (value[i/64]>>(i%64))&1;
    }
    int mex(const Row& other,int lower)const{
        for(int k=lower/64;k<width/64;++k){
            Word w=~(value[k]|other.value[k]);
            if(w)return 64*k+std::countr_zero(w);
        }
        return width;
    }
};

std::vector<Row<n>> image(n);

void table(){
    std::vector<Row<2*n>> forbidden(n);
    for(int i=0;i<n;++i){
        for(int x=0;x<=i;++x){
            int nim=i^x;
            forbidden[i].add(nim);
            forbidden[x].add(nim);
            int g=forbidden[i].mex(forbidden[x],nim);
            assert(nim<g && g<=i+x+1);
            forbidden[i].add(g);
            forbidden[x].add(g);
            if(g<n){
                assert(!image[i].has(g) && !image[x].has(g));
                image[i].add(g);
                image[x].add(g);
            }
            if(i==12 && x==6)assert(g==17);
            if(i==22 && x==6)assert(g==27);
            if(i==737 && x==608)assert(g==130);
        }
    }
}

void test(){
    assert(!image[130].has(608));
    int disjoint=0,reverse_missing=0,common=0,both=0;
    for(int a=1;a<n;++a)for(int b=1;b<n;++b){
        int w=a^b,t=a&b;
        // The least bit of w chooses the orientation.
        if(!w || !(a&(w&-w)) || t>=(w&-w) || t==b)continue;
        if(!t){
            assert(image[b].has(a));
            ++disjoint;
            if(!image[a].has(b))++reverse_missing;
        }else{
            ++common;
            if(!image[b].has(a) && !image[a].has(b)){
                std::printf("mutual %d %d AND %d XOR %d\n",a,b,t,w);
                assert(a==4864 && b==9472);
                ++both;
            }
        }
    }
    assert(disjoint==2375101 && reverse_missing==141);
    assert(common==2276796 && both==1);
    std::printf("disjoint %d reverse missing %d\n",disjoint,reverse_missing);
    std::printf("common below %d mutual %d\n",common,both);
}
} // namespace

int main(){
    table();
    test();
}
