// Enumerate periodic points with the actual input fixed at one CN(6,2) layer.
// Compile with C++20 assertions. Every orbit of the one-period map is covered.
#define ZUSHI_LADDER_WORDS 6
#include "../../research-round-27/simplicial/layer_kernel.hpp"
#include <map>
#include <set>

namespace {
constexpr int count_rows=1<<16, ceiling=260;
using Point=std::array<Word,5>;
using Points=std::set<Point>;
using Map=std::map<Point,Point>;
static_assert(ceiling<=64*int(Point{}.size()) && ceiling<base);
std::array<Point,count_rows> open, inputs;
short selected[count_rows][ceiling];
int distribution[6]{}, large{}, third{};

int advance(Point& x,const Point& good){
    int d=-1;
    if(!(x[0]&1)){
        for(int k=0;k<int(x.size());++k){
            Word w=good[k]&~x[k];
            if(!w)continue;
            d=64*k+std::countr_zero(w);
            x[k]|=w&-w;
            break;
        }
    }
    for(int k=0;k+1<int(x.size());++k)x[k]=(x[k]>>1)|(x[k+1]<<63);
    x.back()>>=1;
    return d;
}

void prepare(){
    initialize();
    for(int r=0;r<count_rows;++r){
        Line old=row;
        std::array<int,top> expected{};
        expected.fill(-1);
        int count=difference_step(r,expected);
        scan<true>(r,expected,count,[](int,int){});
        std::fill_n(selected[r],ceiling,short(-1));
        for(int d=0;d<ceiling;++d){
            for(int k=d/64;64*k<ceiling;++k){
                Word w=old[d+1].part[k]^row[d].part[k];
                if(!w)continue;
                int b=64*k+std::countr_zero(w);
                if(b<ceiling){
                    assert(b>=d && selected[r][b]==-1);
                    selected[r][b]=short(d);
                }
                break;
            }
        }
        assert(selected[r][0]==-1 && selected[r][1]==0);
        open[r].fill(~Word(0));
        open[r][0]^=1;
    }
    assert(compare()==ceiling && common(active,next_endpoints())==top);
}

Point actual(int b){
    Point x{};
    for(int j=0;j<b;++j)
        if(saved[j+1].part[b/64]>>(b%64)&1)x[j/64]|=Word(1)<<(j%64);
    return x;
}

int record(int b,Point x){
    // A difference can be removed from the remaining inputs only when
    // the original boundaries, not the hypothetical ones, are being used.
    std::array<Point,block> available{};
    for(int r=0;r<block;++r)
        for(int d=1;d<=b;++d)
            if(!(bans[r][d].part[b/64]>>(b%64)&1))
                available[r][d/64]|=Word(1)<<(d%64);
    for(int r=0;r<count_rows;++r){
        for(int k=0;k<int(x.size());++k)
            inputs[r][k]=open[r][k]&available[r%block][k];
        int d=advance(x,inputs[r]);
        assert(d==selected[r][b]);
        if(d>=0)open[r][d/64]^=Word(1)<<(d%64);
    }
    assert(x==actual(b));
    int p=count_rows;
    while(p>1 && std::equal(inputs.begin(),inputs.begin()+p/2,inputs.begin()+p/2))
        p/=2;
    return p;
}

void classify(int b){
    Point start=actual(b);
    int p=record(b,start);
    Map next;
    auto f=[&](Point z){
        auto [it,created]=next.try_emplace(z);
        if(created){
            for(int r=0;r<p;++r)advance(z,inputs[r]);
            it->second=z;
        }
        return it->second;
    };
    Points found;
    Point x=start;
    do{
        assert(found.insert(x).second);
        x=f(x);
    }while(x!=start);
    int original=int(found.size());
    assert(original<=2);
    int rounds=0;
    for(;;){
        Points edge;
        for(auto z:found)for(int j=0;j<b;++j){
            Word bit=Word(1)<<(j%64);
            z[j/64]^=bit;
            if(!found.contains(z))edge.insert(z);
            z[j/64]^=bit;
        }
        for(;;){
            Points keep;
            for(const auto& z:edge){
                Point y=f(z);
                if(!found.contains(y)){
                    assert(edge.contains(y));
                    keep.insert(y);
                }
            }
            if(keep.size()==edge.size())break;
            edge.swap(keep);
        }
        if(edge.empty())break;
        found.insert(edge.begin(),edge.end());
        ++rounds;
    }
    assert(found.size()<=5);
    ++distribution[found.size()];
    if(found.size()>=3)++large;
    Points seen;
    std::vector<int> lengths;
    for(const auto& z:found)if(!seen.contains(z)){
        int length=0;
        x=z;
        do{
            assert(found.contains(x) && seen.insert(x).second);
            ++length;
            x=f(x);
        }while(x!=z);
        lengths.push_back(length);
        if(length>2){assert(length==3 && b==42);++third;}
    }
    std::sort(lengths.begin(),lengths.end());
    std::printf("height %d input %d actual %d points %zu rounds %d cycles",
                b,p,original,found.size(),rounds);
    for(int n:lengths)std::printf(" %d",n);
    std::puts("");
}
} // namespace

int main(){
    prepare();
    for(int b=2;b<ceiling;++b)classify(b);
    std::printf("counts by size");
    for(int n=1;n<=5;++n)std::printf(" %d",distribution[n]);
    std::printf("\nat least three points %d, periods above two %d\n",large,third);
    assert(third==1);
}
