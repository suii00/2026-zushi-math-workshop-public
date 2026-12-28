// Start at phase 26. Pull each one-coordinate perturbation forward as a weight.
namespace {
[[maybe_unused]] void show();
}
#define ZUSHI_WIDE_EXTENSION
#include "fastgate.cpp"

namespace {
constexpr int layer=602, first_phase=26, second_phase=first_phase+cycle;
constexpr int idx=layer-cut;
Ring<cut,layer> middle;

int pivot(const Future& x,const Future& y){
    int loc=-1;
    for(int k=0;k<K;++k){
        Word w=x.x[k]^y.x[k];
        if(!w)continue;
        assert(loc<0 && !(w&(w-1)));
        loc=64*k+std::countr_zero(w);
    }
    assert(0<=loc && loc<layer);
    return loc;
}

Future plain(Future x,const Future& good){
    if(!x.has(0))for(int k=0;k<K;++k){
        Word w=good.x[k]&~x.x[k];
        if(w){
            x.x[k]|=w&-w;
            break;
        }
    }
    x.advance();
    return x;
}

struct Mass {
    Future x{};
    std::array<int,layer+1> weight{};
    int live=0;
    void reset(int j){
        weight.fill(1);
        weight[layer]=weight[j]=0;
        live=layer-1;
    }
    void update(const Future& good){
        bool carry=!x.has(0);
        int a=weight[0];
        for(int k=0;k<K && (a||carry);++k){
            for(Word z=good.x[k];z && (a||carry);z&=z-1){
                int i=64*k+std::countr_zero(z);
                bool v=x.has(i);
                if(carry==v){
                    if(carry){
                        a+=weight[i];
                        weight[i]=0;
                    }else{
                        weight[i]+=a;
                        a=0;
                    }
                }else if(carry){
                    x.put(i);
                    carry=false;
                    std::swap(a,weight[i]);
                }
            }
        }
        live-=a;
        x.advance();
        for(int k=0;k<layer;++k)weight[k]=weight[k+1];
        weight[layer]=0;
    }
    void remove(int j){
        live-=weight[j];
        weight[j]=0;
        assert(live>=0);
    }
    // A second implementation: apply the original greedy rule to each probe.
    void audit(const Mass& old,const Future& good,int j)const{
        assert(x==plain(old.x,good));
        std::array<int,layer+1> expected{};
        for(int i=0;i<layer;++i)if(old.weight[i]){
            Future f=old.x;
            f.x[i/64]^=Word(1)<<(i%64);
            Future end=plain(f,good);
            if(end==x)continue;
            int k=pivot(x,end);
            if(k!=j)expected[k]+=old.weight[i];
        }
        assert(expected==weight);
        int sum=0;
        for(int a:weight)sum+=a;
        assert(sum==live);
    }
};

struct Trial {
    Mass left{},right{};
    int bound=layer-1,start=0,maximum=0;
    void init(const Future& x,const Future& y){
        left.x=x;
        right.x=y;
        int j=pivot(x,y);
        assert(j==85);
        left.reset(j);
        right.reset(j);
    }
    bool step(int h,const Future& good){
        assert(!good.has(0));
        bool audit=h<1024 || h==start || !(h%32768);
        Mass a,b;
        if(audit){a=left;b=right;}
        left.update(good);
        right.update(good);
        int j=pivot(left.x,right.x);
        left.remove(j);
        right.remove(j);
        if(audit){
            left.audit(a,good,j);
            right.audit(b,good,j);
        }
        if(left.live<bound && right.live<bound){
            maximum=std::max(h+1-start,maximum);
            if(bound%100==1){
                std::printf("radius %d to %d after %d rows, longest %d\n",
                            bound,bound-1,h+1,maximum);
                std::fflush(stdout);
            }
            start=h+1;
            --bound;
            if(!bound)return true;
            left.reset(j);
            right.reset(j);
        }
        return false;
    }
};

void start_at(int phase){
    auto& seed=states[phase];
    middle.setup();
    middle.taken={};
    middle.busy={};
    for(int i=0;i<idx;++i){
        assert(states[first_phase][i]==states[second_phase][i]);
        for(int j=0;j<cut+i;++j)if(seed[i].has(j)){
            middle.taken[j][i/64]|=Word(1)<<(i%64);
            middle.busy[j/64][i]|=Word(1)<<(j%64);
        }
    }
    auto back=middle.to_config();
    for(int i=0;i<idx;++i)assert(back[i]==seed[i]);
}

void verify_radius(){
    start_at(first_phase);
    Trial run;
    run.init(states[first_phase][idx],states[second_phase][idx]);
    for(int r=0;r<length;++r){
        auto a=initial_choices(r);
        low.step(r,a,[](int,int){});
        middle.step(r,a,[](int,int){});
        Future good{};
        for(int k=0;k<K;++k)good.x[k]=a.get(r,k)&extra[r%block][layer-top].x[k];
        if(run.step(r,good))return;
    }
    assert(false);
}

// A second computation starts at the last phase of the discrepancy.
int select_gap(Future& x,const Future& good){
    int d=-1;
    if(!x.has(0))for(int k=0;k<K;++k){
        Word w=good.x[k]&~x.x[k];
        if(w){
            d=64*k+std::countr_zero(w);
            x.put(d);
            break;
        }
    }
    x.advance();
    return d;
}

void finish(){
    constexpr int phase=52,bit=45;
    constexpr long long origin=start+1LL*phase*length;
    start_at(phase);
    Future x=states[phase][idx],y=x;
    y.x[bit/64]^=Word(1)<<(bit%64);
    int last[D+1]{};
    long long variation=0;
    for(int r=0;r<length;++r){
        auto a=initial_choices(r);
        low.step(r,a,[](int,int){});
        middle.step(r,a,[](int,int){});
        Future good{};
        for(int k=0;k<K;++k)good.x[k]=a.get(r,k)&extra[r%block][layer-top].x[k];
        assert(!good.has(0));
        int u=select_gap(x,good),v=select_gap(y,good);
        if(u!=v){
            if(start_gap<=u && u<=D)last[u]=r+1;
            if(start_gap<=v && v<=D)last[v]=r+1;
        }
        int gap=std::max(u,v)-std::max(0,std::min(u,v));
        if(gap>0)variation+=gap;
        if(x==y){
            assert(variation==r+1-bit-1+2LL*std::max(0,std::max(u,v)));
            std::printf("merged after %d first %lld variation %lld\n",r+1,origin+r+1,variation);
            for(int d=start_gap;d<=D;++d)if(last[d])
                std::printf("gap %d start %lld\n",d,origin+last[d]);
            return;
        }
        if(!(r%65536)){
            int pos=pivot(x,y);
            assert(variation==r+1+pos-bit);
        }
    }
    assert(false);
}
} // namespace

int main(){
    prepare();
    std::puts("initial and lower states ready");
    std::fflush(stdout);
    load_seeds(cut,second,lower_repeats);
    load_seeds(second,third,2*lower_repeats);
    std::cin>>std::dec>>stop;
    assert(std::cin && stop==layer);
    load_seeds(third,layer+1,copies);
    stop=layer+1;
    std::string unused;
    assert(!(std::cin>>unused) && std::cin.eof());
    install();
    auto taken=low.taken;
    auto busy=low.busy;
    verify_radius();
    low.taken=taken;
    low.busy=busy;
    finish();
}
