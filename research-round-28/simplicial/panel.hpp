#pragma once
// Compare several phases of the same lower period in one pass.
// In a bucket at (future vertex, height), bit j records use in phase j.
namespace {
template<int L,int U,int copies>
struct Panel {
    static_assert(0<copies && copies<=64 && std::has_single_bit(unsigned(copies)));
    static_assert(top<=L && L<U && U<=upper && U<=1024);
    static constexpr Word all=~Word(0)>>(64-copies);
    using Border=std::array<Future,U-L>;
    using Bundle=std::array<Border,copies>;
    std::array<std::array<Word,U-L>,1024> busy{};
    std::array<std::array<Future,U-L>,block> permitted{};
    Word seen[U]{};
    int stamp[U]{};

    void setup(const Bundle& seed){
        for(int j=0;j<copies;++j)for(int b=L;b<U;++b)for(int d=0;d<b;++d)
            if(seed[j][b-L].has(d))busy[d][b-L]|=Word(1)<<j;
        for(int r=0;r<block;++r)for(int b=L;b<U;++b)
            permitted[r][b-L]=extra[r][b-top];
    }
    void check(const Bundle& seed){
        for(int b=L;b<U;++b)for(int d=0;d<1024;++d)for(int j=0;j<copies;++j){
            bool bit=busy[d][b-L]>>j&1;
            assert(bit==(d<b && seed[(j+1)%copies][b-L].has(d)));
        }
    }

    template<class Report>
    Future select(int r,const Shifted& retained,Report report){
        Future left{};
        for(int k=0;k<K;++k)left.x[k]=retained.get(r,k);
        assert(!left.has(0));
        int first=0;
        while(first<K&&!left.x[first])++first;
        auto& now=busy[r&1023];
        const auto& choices=permitted[r%block];
        for(int b=L;b<U;++b){
            int i=b-L;
            Word remaining=all^now[i];
            now[i]=0;
            if(!remaining)continue;
            for(int k=first;k<K;++k){
                Word w=left.x[k]&choices[i].x[k];
                for(;w;w&=w-1){
                    int d=64*k+std::countr_zero(w);
                    Word& to=busy[(r+d)&1023][i];
                    Word on=remaining&~to;
                    if(!on)continue;
                    Word used=stamp[d]==r+1?seen[d]:0;
                    Word hit=on&~used;
                    if(!hit)continue;
                    to|=hit;
                    remaining^=hit;
                    seen[d]=used|hit;
                    stamp[d]=r+1;
                    if(seen[d]==all)left.x[k]^=w&-w;
                    report(d,b,hit);
                    if(!remaining)break;
                }
                if(!remaining)break;
            }
        }
        return left;
    }
    Word unfilled(int r,int d)const{
        return stamp[d]==r+1 ? all^seen[d] : all;
    }
};
} // namespace
