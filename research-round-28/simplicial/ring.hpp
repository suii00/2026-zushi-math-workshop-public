#pragma once
// Absolute occupancy slots, relative admissibility aligned to the first slot.
namespace {
struct Shifted {
    std::array<Word,K+1> x{};
    static Shifted shift(int r,const Future& a){
        Shifted z{};
        int s=r&63;
        if(s){
            z.x[0]=a.x[0]<<s;
            for(int k=1;k<K;++k)z.x[k]=(a.x[k]<<s)|(a.x[k-1]>>(64-s));
            z.x[K]=a.x[K-1]>>(64-s);
        }else for(int k=0;k<K;++k)z.x[k]=a.x[k];
        return z;
    }
    Word get(int r,int k) const {
        int s=r&63;
        return s ? (x[k]>>s)|(x[k+1]<<(64-s)) : x[k];
    }
};

template<int L,int U>
struct Ring{
    static constexpr int n=U-L, groups=(n+63)/64, marks=16;
    static_assert(L>=base && U<=upper && U<=(marks-1)*64 && block%1024==0);
    using Bucket=std::array<Word, groups>;
    using Permitted=std::array<Shifted,n>;
    std::array<Permitted,block> allow{};
    std::array<Bucket,block> eligible{};
    std::array<Bucket,1024> taken{};
    std::array<std::array<Word,n>,marks> busy{};
    void setup(){
        for(int r=0;r<block;++r)for(int b=L;b<U;++b){
            int i=b-L;
            const auto& a=(b<top ? legal[r][b-base] : extra[r][b-top]);
            allow[r][i]=Shifted::shift(r,a);
            for(Word w:a.x)if(w){eligible[r][i/64]|=Word(1)<<(i%64);break;}
        }
        for(int b=L;b<U;++b){
            int i=b-L; const auto& f=(b<top?active[b-base]:later[b-top]);
            for(int j=0;j<b;++j)if(f.has(j)){
                taken[j][i/64]|=Word(1)<<(i%64);
                busy[j/64][i]|=Word(1)<<(j%64);
            }
        }
    }
    std::array<Future,n> to_config(){
        std::array<Future,n> result{};
        for(int b=L;b<U;++b){
            int i=b-L;
            for(int d=0;d<b;++d)if(taken[d][i/64]>>(i%64)&1)result[i].put(d);
        }
        return result;
    }
    template<class Report>
    void step(int r,Shifted& a,Report report){
        int k0=(r&1023)/64;
        if(!(r&63))busy[(k0+15)&15].fill(0);
        auto& u=taken[r&1023];
        const auto& available=eligible[r%block];
        const auto& row_allow=allow[r%block];
        int start=0;
        while(start<K&&!a.x[start])++start;
        for(int g=0;g<groups;++g){
            Word free=available[g]&~u[g];
            u[g]=0;
            while(free){
                Word picked=free&-free;free-=picked;
                int i=64*g+std::countr_zero(picked);
                const auto& legal=row_allow[i].x;
                for(int k=start;k<=(U+62)/64;++k){
                    int slot=(k0+k)&15;
                    Word good=a.x[k]&legal[k]&~busy[slot][i];
                    if(!good)continue;
                    Word one=good&-good;
                    busy[slot][i]|=one;
                    a.x[k]^=one;
                    int j=std::countr_zero(one);
                    taken[64*slot+j][g]|=picked;
                    report(64*k+j-(r&63),L+i);
                    break;
                }
            }
        }
    }
};
} // namespace
