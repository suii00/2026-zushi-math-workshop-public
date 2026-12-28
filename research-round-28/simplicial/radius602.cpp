// Continue the last known one-bit discrepancy through 32 lower periods.
#define ZUSHI_WIDE_EXTENSION
#include "fastgate.cpp"

namespace {
constexpr int layer=602, idx=layer-cut;
constexpr int after_phase=26, closing_phase=after_phase+cycle;
constexpr int burn=1<<19, target=33626241, col=42;
static_assert(after_phase<col && col<closing_phase && burn<target && closing_phase<copies);
constexpr Word span_mask=half<<after_phase, goal_bit=Word(1)<<col;
std::array<Word,1024> other{};

int difference(const Future& x,const Future& y){
    int out=-1;
    for(int k=0;k<K;++k){
        Word w=x.x[k]^y.x[k];
        if(w){
            assert(out==-1 && !(w&(w-1)));
            out=64*k+std::countr_zero(w);
            assert(out<layer);
        }
    }
    return out;
}

void next(Future& x,const Future& input){
    if(!x.has(0))for(int k=0;k<K;++k){
        Word a=input.x[k]&~x.x[k];
        if(a){
            x.x[k]|=a&-a;
            break;
        }
    }
    x.advance();
}

struct Cloud {
    Future base{};
    std::array<Future,layer> paths{};
    int n=layer;
    int link[layer]{};
    int reached=0;
    void reset(const Future& start_state){
        base=start_state;
        for(int i=0;i<layer;++i){
            paths[i]=base;
            paths[i].x[i/64]^=Word(1)<<(i%64);
            link[i]=i;
        }
    }
    void step(int r,const Future& input){
        next(base,input);
        for(int i=0;i<n;++i)next(paths[i],input);
        if((r+1)%1024)return;
        int seen[layer]{}, remap[layer]{};
        int count=0;
        for(int i=0;i<n;++i){
            int k=difference(base,paths[i]);
            if(k<0){remap[i]=-1;continue;}
            if(!seen[k]){
                paths[count]=paths[i];
                seen[k]=++count;
            }
            remap[i]=seen[k]-1;
        }
        for(auto& i:link)if(i>=0)i=remap[i];
        n=count;
        if(n<=1 && !reached)reached=r+1;
    }
    const Future& representative()const{
        assert(n<=1 && reached);
        return n ? paths[0] : base;
    }
};
Cloud box[copies];
int changed[copies][D+1]{};

Future frame(int r,int j,bool alt){
    Future out{};
    for(int d=0;d<1024;++d){
        int slot=(r+d)&1023;
        Word v=alt?other[slot]:high_faces.busy[slot][idx];
        if((v>>j)&1){assert(d<layer);out.put(d);}
    }
    return out;
}

void step_last(int r,const Future& left){
    auto& gates=high_faces;
    const auto& good=gates.permitted[r%block][idx];
    if(r<burn){
        for(int j=after_phase;j<closing_phase;++j){
            Future in{};
            for(int k=0;k<K;++k){
                Word w=left.x[k]&good.x[k];
                for(;w;w&=w-1){
                    int d=64*k+std::countr_zero(w);
                    if(!((gates.seen[d]>>j)&1))in.put(d);
                }
            }
            box[j].step(r,in);
            if(j==after_phase)box[closing_phase].step(r,in);
        }
    }
    int slot=r&1023;
    Word u=~gates.busy[slot][idx];
    gates.busy[slot][idx]=0;
    Word v=r<burn?0:span_mask&~other[slot];
    other[slot]=0;
    bool witness=false;
    for(int k=0;k<K && (u|v);++k){
        Word w=left.x[k]&good.x[k];
        for(;w && (u|v);w&=w-1){
            int d=64*k+std::countr_zero(w);
            Word permit=~gates.seen[d];
            int at=(r+d)&1023;
            auto& b=gates.busy[at][idx];
            Word x=u&permit&~b;
            Word y=v&permit&~other[at];
            u^=x; v^=y;
            b|=x; other[at]|=y;
            if(r>=burn && d<=D && d>=start_gap){
                for(Word z=(x^y)&span_mask;z;z&=z-1){
                    auto& f=changed[std::countr_zero(z)][d];
                    if(!f)f=r;
                }
                if(r==target && d==113 && (x&y&goal_bit))witness=true;
            }
        }
    }
    if(r==target){
        assert(witness && (require[r%block][1]>>(113-64)&1));
        std::puts("both extensions choose 113 at target");
    }
    if(r+1==burn){
        const auto& second_box=box[closing_phase];
        assert(second_box.n<=1 && second_box.reached);
        std::printf("next center reduced by %d\n",second_box.reached);
        int longest=0;
        for(int j=after_phase;j<closing_phase;++j){
            const auto& c=box[j];
            assert(frame(burn,j,false)==c.base);
            const auto& z=c.representative();
            for(int d=0;d<layer;++d)if(z.has(d))
                other[(burn+d)&1023]|=Word(1)<<j;
            longest=std::max(longest,c.reached);
        }
        std::printf("all clouds reduced by %d\n",longest);
        std::fflush(stdout);
    }
}

void radius(){
    auto low_start=low.to_config();
    stop=layer+1;
    install();
    stop=layer;
    for(int j=after_phase;j<closing_phase;++j)box[j].reset(states[j][idx]);
    for(int i=0;i<idx;++i)assert(states[after_phase][i]==states[closing_phase][i]);
    box[closing_phase].reset(states[closing_phase][idx]);
    int origin=difference(states[after_phase][idx],states[closing_phase][idx]);
    assert(origin>=0);
    std::printf("initial discrepancy %d\n",origin);
    for(int r=0;r<length;++r){
        if(!(r%(1<<26))){std::printf("offset %d\n",r);std::fflush(stdout);}
        auto a=initial_choices(r);
        low.step(r,a,[](int,int){});
        auto left=choose(r,a,[&](int d,int b,Word raw){
            if(unsigned(d-start_gap)<=unsigned(D-start_gap))results[d].see(r,b,raw);
        });
        step_last(r,left);
        for(int k=1;k<=2;++k){
            Word w=left.x[k]&require[r%block][k];
            for(;w;w&=w-1){
                int d=64*k+std::countr_zero(w);
                if(d>=start_gap)results[d].skip(Faces::all^high_faces.seen[d]);
            }
        }
    }
    assert(low_start==low.to_config());
    for(int j=0;j<closing_phase;++j)assert(frame(0,j,false)==states[j+1][idx]);
    int bit=origin;
    bool witness[D+1]{};
    for(int j=after_phase;j<closing_phase;++j){
        int image=difference(frame(0,j,true),states[j+1][idx]);
        if(bit>=0 && box[j].link[bit]>=0){
            for(int d=start_gap;d<=D;++d)if(changed[j][d])witness[d]=true;
            bit=image;
        }else bit=-1;
        std::printf("phase %d next difference %d\n",j,bit);
    }
    for(auto& state:states)state[idx]={};
    for(auto& row:high_faces.busy)row[idx]=0;
    states[0]=states[cycle];
    high_faces.check(states);
    std::puts("lower period verified and phases connected");
    std::printf("final discrepancy %d, observed differences:",bit);
    for(int d=start_gap;d<=D;++d)if(witness[d])std::printf(" %d",d);
    std::puts("");
    show();
}
} // namespace

int main(){
    prepare();
    std::puts("initial and lower states ready");
    std::fflush(stdout);
    load_seeds(cut,second,lower_repeats);
    load_seeds(second,third,2*lower_repeats);
    std::cin>>std::dec>>stop;
    assert(std::cin && layer<=stop && stop<=upper);
    load_seeds(third,stop,copies);
    std::erase_if(toggles,[](const Entry& x){return x.height>=layer;});
    load_seeds(layer,layer+1,copies);
    std::string unused;
    assert(!(std::cin>>unused) && std::cin.eof());
    radius();
}
