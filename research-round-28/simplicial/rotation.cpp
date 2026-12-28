// Track one distinguished available value and a variable subset of the rest.
// The direct SG computation below follows strip.cpp with separate row counts.
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>

namespace {
using Word=std::uint64_t;
constexpr int width=2048, cap=2*width, begin=1<<22, span=3*width;

struct Bits {
    std::array<Word,cap/64> x{};
    bool has(int v) const {
        assert(0<=v && v<cap);
        return (x[v/64]>>(v%64))&1;
    }
    void set(int v) {
        assert(0<=v && v<cap);
        x[v/64]|=Word(1)<<(v%64);
    }
    int mex(const Bits& column,int lower) const {
        for(int j=lower/64;j<cap/64;++j){
            Word a=~(x[j]|column.x[j]);
            if(a)return 64*j+std::countr_zero(a);
        }
        return -1;
    }
    void trim(){
        for(int j=0;j<width/64;++j){
            x[j]=x[j+width/64];
            x[j+width/64]=0;
        }
    }
    bool operator==(const Bits&) const = default;
};
using Rows=std::array<Bits,width>;
Rows rows{}, saved{};
long long deficit[width]{};

struct Test {
    int l{}, b{}, m{}, pin{};
    int labels[width/4]{};
    int errors{}, first_row{}, first_value{};
    int exceptions{};
    int count{};
    void init(int x){
        l=x;
        b=3*l;
        m=l/2-1;
    }
    void check_lower(int t,const int* sg){
        int r=t%(4*l);
        // Odd rows are saturated. Only three even rows need separate tests.
        for(int i=1;i<b;i+=2)assert(sg[i]==t+i+1);
        if(r<l || r%2)return;
        int q=r<2*l?l:2*l;
        if(sg[q+2]==t+q+1)++exceptions;
        if(q==l){
            int i=3*l/2;
            if((r<=i && sg[i]!=t+i-1) || sg[i]==t+l+1)++exceptions;
        }
        for(int i=q+4;i<b;i+=2){
            if(i==3*l/2 || i==2*l || i==2*l+2)continue;
            if((i&r) && ((i-2)&r) && sg[i]!=t+i-1)++exceptions;
        }
    }
    void check_labels(int t,const Bits& column){
        int r=t%(4*l),base=t-r;
        if(!r){
            pin=b-1;
            for(int i=0;i<m;++i)labels[i]=2*l+1+2*i;
        }
        auto legal=[&](int x){
            int y=base+x;
            return (y^b)>t && !column.has(y);
        };
        bool on=r>=l && !(r%2);
        assert(legal(pin)==on);
        int target=r+(r<2*l?l:2*l)+1;
        int found=0;
        for(int i=0;i<m;++i){
            int x=labels[i];
            assert(x<pin);
            ++count;
            if(legal(x)!=(on && x==target)){
                if(!errors){first_row=r;first_value=x;}
                ++errors;
            }
            if(on && x==target){
                ++found;
                labels[i]=pin;
            }
        }
        assert(found==int(on));
        if(on)pin=r+b+1;
        if(r==4*l-1){
            for(int i=0;i<m;++i)
                assert(labels[i]==4*l+2*l+1+2*((i+m-3)%m));
            assert(pin==4*l+b-1);
        }
    }
    void show() const {
        bool works=l==32 || l==64 || l==256;
        assert((errors==0)==works && (exceptions==0)==works);
        std::printf("l %d m %d checks %d ",l,m,count);
        if(works)std::printf("rotation period %d\n",4*l*(m/std::gcd(m,3)));
        else std::printf("fails row %d value %d\n",first_row,first_value);
    }
};
Test checks[width]{};
void report(){
    int equal=0;
    for(int b=2;b<width;b+=2){
        int count=0;
        for(int j=1;j<=b;++j)count+=!saved[b].has(j);
        assert(count>=1 && deficit[b]==1LL*count*span);
        if(count==1){++equal;continue;}
        assert(std::popcount(unsigned(b))<=2);
        if(!std::has_single_bit(unsigned(b)))
            std::printf("row %d mobile %d\n",b,count);
        else assert(count==b-1);
    }
    std::printf("one moving value %d of %d\n",equal,width/2-1);
    for(int l=16;l<=512;l*=2)checks[3*l].show();
}
} // namespace

int main(){
    for(int l=16;l<=512;l*=2)checks[3*l].init(l);
    int current[width]{};
    for(int c=0;c<begin+span;c+=width){
        if(c==begin)saved=rows;
        for(int t=0;t<width;++t){
            Bits column{};
            for(int i=0;i<width;++i){
                int nim=i^t;
                column.set(nim);
                rows[i].set(nim);
                int g=rows[i].mex(column,nim);
                assert(nim<g && g<=i+t+1);
                if(c>=begin){
                    current[i]=g;
                    deficit[i]+=t+i+1-g;
                    if(checks[i].l){
                        checks[i].check_lower(t,current);
                        checks[i].check_labels(t,column);
                    }
                }
                column.set(g);
                rows[i].set(g);
            }
        }
        for(auto& row:rows)row.trim();
    }
    assert(saved==rows);
    report();
}
