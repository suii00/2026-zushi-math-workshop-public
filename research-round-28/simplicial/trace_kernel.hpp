// Record the few large values separately from those with small periods.
#pragma once
#include "seeds.hpp"
// The original summary-only pass is replaced by the pass below.
namespace { [[maybe_unused]] void solve(); }
#include "phase_kernel.hpp"

namespace {
constexpr int last_cut=525, rare_cut=573;
struct Rare {
    int offset;
    int height;
    Word phases;
};
std::vector<Rare> rare107, rare109;
long long totals109[cycle]{};
Word residues109[4]{};
long long selected[D+1][upper-cut]{};
int partial109{}, positions109{};

void add109(int r,int b,Word mask){
    if(!mask)return;
    residues109[(r&255)/64]|=Word(1)<<(r&63);
    for(int j=0;j<cycle;++j)totals109[j]+=(mask>>j)&1;
    if(b>rare_cut)rare109.push_back({r,b,mask});
}

// Bit 0 starts at A. Bit cycle is the candidate at A+cycle*length.
constexpr int late=574, latest=582;
constexpr Word half=(Word(1)<<cycle)-1;
int phase_at(int b){return b<latest ? 0 : 8;}
Word diff(Word mask){return (mask^(mask>>cycle)) & half;}
static_assert(2*cycle==copies && upper>late);
bool changes(int b,Word mask){return (diff(mask)>>phase_at(b))&1;}
int moving[upper]{}, last_moving[upper]{}, initial_peak[D+1]{};
long long changed[D+1]{}, initial_missing[D+1]{};
static_assert(upper>latest && cycle>=16);
constexpr long long start_row=H+3*T;
void inspect(int r){
    for(int b=late;b<upper;++b){
        int dist=0;
        Word altered=0;
        for(auto& row:high_faces.busy){
            dist+=changes(b,row[b-cut]);
            altered|=diff(row[b-cut]);
        }
        if(r==0)assert(!(altered>>(1+phase_at(b))));
        assert(dist==moving[b]);
        std::printf("seam %d b %d differences %d phases %llx\n",r,b,dist,(unsigned long long)altered);
    }
}

void track(){
    auto lower=low.to_config();
    Faces::Bundle states{};
    states.fill(high_ring.to_config());
    for(auto [j,b,d]:toggles){
        assert(0<j && j<copies && cut<=b && b<upper && 0<=d && d<b);
        states[j][b-cut].x[d/64]^=Word(1)<<(d%64);
    }
    high_faces.setup(states);
    for(int b=late;b<upper;++b)
        for(auto& row:high_faces.busy)moving[b]+=changes(b,row[b-cut]);
    inspect(0);
    auto check=states;
    static Word selection[upper-cut][upper]{};
    for(int r=0;r<length;++r){
        auto a=initial_choices(r);
        low.step(r,a,[&](int d,int b){
            if(unsigned(d-first_d)<=unsigned(D-first_d) && b==height_for(d))
                ++ans[d].freq[r/(length/2)];
        });
        if(r<65536)for(auto& one:selection)std::fill_n(one,upper,Word(0));
        for(int b=late;b<upper;++b){
            if(moving[b])last_moving[b]=r+1;
            moving[b]-=changes(b,high_faces.busy[r&1023][b-cut]);
        }
        Word tall=0;
        auto left=high_faces.select(r,a,[&](int d,int b,Word raw){
            if(r<65536)selection[b-cut][d]=raw;
            if(b>=late && changes(b,raw)){
                Word after=high_faces.busy[(r+d)&1023][b-cut];
                moving[b]+=changes(b,after)?1:-1;
            }
            if(unsigned(d-first_d)<=unsigned(D-first_d)){
                if(raw&half)initial_peak[d]=std::max(initial_peak[d],b);
                if(Word m=diff(raw)){
                    int j=std::bit_width(m)-1;
                    changed[d]=std::max(changed[d],start_row+1LL*j*length+r+1);
                    if(d==109)std::printf("altered 109 offset %d b %d mask %llx\n",
                                        r,b,(unsigned long long)raw);
                }
            }
            Word mask=raw>>cycle;
            if(!mask)return;
            if(unsigned(d-first_d)<=unsigned(D-first_d)){
                ans[d].record(b,mask|(mask<<cycle));
                selected[d][b-cut]+=std::popcount(mask);
            }
            if(d==107 && b>last_cut)rare107.push_back({r,b,mask});
            if(d==109 && b>last_cut){
                add109(r,b,mask);
                tall|=mask;
            }
            if(d==109 && b==516){
                for(int j=0;j<cycle;++j)used516[j]+=(mask>>j)&1;
                if(first109<0 && (mask&1)!=((mask>>1)&1)){
                    first109=r;
                    marked109=mask;
                }
            }
        });
        if(tall){
            ++positions109;
            if(tall!=half)++partial109;
        }
        if(r<65536)compare_row(r,a,left,check,selection);
        assert(0<=moving[late] && moving[late]<=1);
        assert(0<=moving[latest] && moving[latest]<=1);
        if(r+1==length/2)inspect(r+1);
        for(int k=1;k<=2;++k){
            Word w=left.x[k]&require[r%block][k];
            for(;w;w&=w-1){
                int d=64*k+std::countr_zero(w);
                Word missing=high_faces.unfilled(r,d);
                initial_missing[d]+=std::popcount(missing&half);
                Word mask=missing>>cycle;
                ans[d].missing+=std::popcount(mask);
                if(d==109)add109(r,upper,mask);
            }
        }
    }
    assert(lower==low.to_config());
    // The final lane returns to lane cycle, using the second set of sixteen lanes for the cycle.
    states[0]=states[cycle];
    high_faces.check(states);
    inspect(length);
    long long end=start_row;
    for(int b=late;b<upper;++b){
        if(last_moving[b])
            end=std::max(end,start_row+1LL*phase_at(b)*length+last_moving[b]);
        std::printf("b %d final difference plus one %d prefix %lld\n",b,last_moving[b],end);
    }
    for(int d=first_d;d<=D;++d)
        std::printf("gap %d early peak %d missing %lld last change plus one %lld\n",
                    d,initial_peak[d],initial_missing[d],changed[d]);
}

void exceptions(){
    for(int d:{107,109,130,131}){
        int b=ans[d].peak;
        assert(b>=cut && b<upper);
        std::printf("gap %d peak count %lld\n",d,selected[d][b-cut]);
    }
    std::printf("gap 109 tall offsets %d partially tall %d\n",positions109,partial109);
    for(auto [r,b,w]:rare107)
        std::printf("exception 107 offset %d b %d mask %llx\n",r,b,(unsigned long long)w);
    std::printf("gap 109 residues modulo 256");
    for(int i=0;i<256;++i)
        if((residues109[i/64]>>(i%64))&1)std::printf(" %d",i);
    std::printf("\nlarge counts per phase");
    for(int j=0;j<cycle;++j)std::printf(" %lld",totals109[j]);
    std::puts("");
    for(auto [r,b,w]:rare109)
        std::printf("exception 109 offset %d b %d mask %llx\n",r,b,(unsigned long long)w);
}
} // namespace
