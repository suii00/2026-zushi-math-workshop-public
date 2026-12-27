// CN(6,2). Full existence test for gaps 76..131 and least periods at smaller gaps.
#define ZUSHI_LADDER_WORDS 8
#define ZUSHI_UPPER 512
#include "high.hpp"

namespace {
constexpr int first_gap=76, last_full=102, width=1024, length=4*T;
static_assert(width==block && K*64<width && upper==K*64);
int grundy[width][width];
Future need[block], no_path[block];

// A later path witness requires a three-heap value above the current cutoff.
void thresholds(){
    for(int x=0;x<width;++x)for(int y=0;y<width;++y){
        bool bad[2*width]{};
        for(int i=0;i<x;++i)bad[grundy[i][y]]=bad[i^y]=true;
        for(int i=0;i<y;++i)bad[grundy[x][i]]=bad[x^i]=true;
        bad[x^y]=true;
        int& v=grundy[x][y];
        while(bad[v])++v;
        assert(v<=x+y+1);
    }
    for(int r=0;r<block;++r)for(int d=first_gap;d<=D;++d){
        if(path[r][d]==64*K){
            no_path[r].put(d);
            if(r+d>=width || grundy[r][r+d]>64*K)need[r].put(d);
        }else assert(path[r][d]<=192);
    }
}

int expect_path(int d,int h){
    int r=h%256;
    if(d%2==0 && d!=128 && h%2 && (h&d))return d;
    if(d==109 && r%2==0 && ((148<=r&&r<=164)||(212<=r&&r<=230)))return 192;
    if(d==113 && r%2 && 211<=r && r<=225)return 192;
    if(d==128 && r==147)return 192;
    if(d==131 && r%4==3 && ((159<=r&&r<=191)||227<=r))return 192;
    return upper;
}

bool earlier(int d,int h){
    int r=h%256, k=h/256%128;
    constexpr int a[]={1,2,5,8,11,12,13,19,20,28,29,32,33,36,42,44,52,54,
                       55,59,60,65,72,76,77,84,86,87,92,97,100,101,108,109,
                       112,116,120,123};
    constexpr int b[]={6,15,16,31,35,38,40,53,110,117,118};
    if(d==113)return r==223;
    return d==131 && (r==191 || r==255 || (r==247 && k==91) ||
           (r==239 && std::binary_search(std::begin(a),std::end(a),k)) ||
           (r==251 && std::binary_search(std::begin(b),std::end(b),k)));
}

void lower(int r,const Line& old){
    for(int d=first_gap;d<=D;++d){
        int z=path[r%block][d];
        assert(z==expect_path(d,H+r));
        if(z==upper)continue;
        int b=upper;
        for(int k=0;k<K;++k){
            Word w=row[d].part[k]^old[d+1].part[k];
            if(w){b=k*64+std::countr_zero(w);break;}
        }
        assert(b==upper || b<z);
        assert((b<z)==earlier(d,H+r));
    }
}

using Times=std::array<std::vector<int>,upper>;
std::array<Times,last_full+1> positions;
int count488[2][2]{};
int unresolved[D+1]{};

int span_for(int b){
    if(b<350)return 1<<24;
    if(b<360)return 1<<25;
    if(b<362)return 1<<26;
    if(b<366)return T;
    if(b<488)return 2*T;
    return length;
}
int so_far(int period_length){
    for(int b=base;b<upper;++b)if(span_for(b)>period_length)return b;
    return upper;
}
} // namespace

int main(){
    begin_later(lower);
    thresholds();
    std::array<int,top> unused{};
    for(int r=short_period;r<3*T;++r){
        auto free=scan<false>(r,unused,0,[](int,int){});
        taller(r,free,[](int,int){});
    }
    const Config low=active;
    const Beyond high_start=later;
    for(int r=0;r<length;++r){
        auto observe_high=[&](int d,int b){
            if(first_gap<=d && d<=last_full && r<span_for(b))
                positions[d][b].push_back(r);
        };
        auto free=scan<false>(r,unused,0,observe_high);
        auto left=taller(r,free,[&](int d,int b){
            observe_high(d,b);
            if(b==488 && (d==109 || d==131))++count488[d==131][r/(2*T)];
        });
        for(int k=1;k<=2;++k){
            assert(!(left.x[k]&need[r%block].x[k]));
            Word a=left.x[k]&no_path[r%block].x[k];
            for(;a;a&=a-1){
                int d=64*k+std::countr_zero(a);
                ++unresolved[d];
                if(d==101)std::printf("gap 101 remaining h %d\n",H+3*T+r);
            }
        }
        if(r+1>=1<<24 && std::has_single_bit(unsigned(r+1))){
            int end=common(low,active);
            if(end==top)end=common_later(high_start);
            std::printf("length %d prefix %d\n",r+1,end);
            assert(end>=so_far(r+1));
        }
    }
    for(int d=first_gap;d<=last_full;++d){
        assert(unresolved[d]==(d==101));
        int maximum=0,p=1;
        for(int b=base;b<upper;++b)if(!positions[d][b].empty()){
            maximum=b;
            p=std::max(p,least_period(positions[d][b],span_for(b)));
        }
        assert(p>=short_period);
        std::printf("gap %d maximum %d period %d remaining %d\n",
                    d,maximum,p,unresolved[d]);
    }
    for(int d:{109,131}){
        const auto& w=count488[d==131];
        assert(w[0]!=w[1]);
        std::printf("gap %d height 488 halves %d %d remaining %d\n",
                    d,w[0],w[1],unresolved[d]);
    }
    std::puts("all existence tests passed");
}
