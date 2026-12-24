// Necessary half-plane constraints for one last point after fixing 23 positions.
#include "insertion_lines.hpp"

struct Constraint {int id,score;};
struct Axis {int p,q;};

bool interval(const Catalogue& cat,const Axis& axis,const std::vector<Constraint>& constraints) {
    std::optional<Endpoint> low,high;
    for(const auto& c:constraints) {
        const Line& l=cat.lines[c.id];
        int orientation=(c.score>0)?1:-1;
        Int z=orientation*l.value[axis.p]*cat.points[axis.q][2];
        Int w=orientation*l.value[axis.q]*cat.points[axis.p][2];
        Int slope=w-z;
        bool strict=std::abs(c.score)==1;
        // z + (w-z)t must be positive for an old margin 1, nonnegative for 2.
        if(!slope) {
            if(z<0 || (z==0 && strict)) return false;
            continue;
        }
        Endpoint bound{slope>0?-z:z,std::abs(slope),strict};
        auto& end=slope>0?low:high;
        int cmp=end?compare(bound,*end):0;
        if(!end || (slope>0?cmp>0:cmp<0)) end=bound;
        else if(!cmp) end->strict|=strict;
        if(low&&high) {
            int cmp=compare(*low,*high);
            if(cmp>0 || (cmp==0 && (low->strict||high->strict))) return false;
        }
    }
    return true;
}

int main(int argc,char** argv) {
    if(argc!=3) {std::cerr<<"usage: twenty_three_fixed POINTS SURVIVORS\n";return 2;}
    std::ifstream in(argv[1]);
    Catalogue cat(in);
    std::ofstream out(argv[2]);
    if(!out) throw std::runtime_error("cannot open survivor file");
    std::vector<int> stamps(cat.lines.size());
    int stamp=0;
    std::vector<Constraint> critical;
    std::vector<Axis> axes;
    for(int d:{0,1,2,3,4,5,7}) {
        std::array<int,23> base;
        int len=0;
        for(int j=0;j<21;++j) if(j!=d) base[len++]=j;
        int nozero=0,trials=0,survivors=0;
        for(int a=21;a<size;++a) for(int b=a+1;b<size;++b) for(int c=b+1;c<size;++c) {
            base[20]=a; base[21]=b; base[22]=c;
            ++stamp;
            critical.clear(); axes.clear();
            bool fail=false;
            for(int i=1;i<23&&!fail;++i) for(int j=0;j<i;++j) {
                int id=cat.id[base[i]][base[j]];
                if(stamps[id]==stamp) continue;
                stamps[id]=stamp;
                const Line& l=cat.lines[id];
                int score=l.old_score-l.sign[d]+l.sign[a]+l.sign[b]+l.sign[c];
                if(!score) {fail=true; break;}
                if(std::abs(score)<=2) critical.push_back({id,score});
                int on=l.old_on-(l.sign[d]==0)+(l.sign[a]==0)+(l.sign[b]==0)+(l.sign[c]==0);
                if(on>=3) axes.push_back({base[i],base[j]});
            }
            if(fail) continue;
            ++nozero;
            for(auto axis:axes) {
                ++trials;
                if(!interval(cat,axis,critical)) continue;
                ++survivors;
                out<<d<<" "<<a<<" "<<b<<" "<<c<<" "<<axis.p<<" "<<axis.q<<"\n";
            }
        }
        std::cout<<"deleted "<<d<<" no zero line "<<nozero<<" candidates on rich axes "<<trials
                 <<" surviving half-planes "<<survivors<<std::endl;
    }
}
