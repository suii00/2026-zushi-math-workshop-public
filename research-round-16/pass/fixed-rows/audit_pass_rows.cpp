// Check an infinite, periodically extended completion row directly against legal moves.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
struct Row {
    int start,period;
    std::vector<int16_t> delta;
    int value(int b) const {
        auto i=b<int(delta.size())?b:start+(b-start)%period;
        return b+delta[i];
    }
};
int read_uint(std::istream& in,int bytes) {
    unsigned value=0;
    for (int i=0;i<bytes;++i) {
        int x=in.get();if (x<0) throw std::runtime_error("truncated archive");
        value|=unsigned(x)<<(8*i);
    }
    if (value>100000000) throw std::runtime_error("unexpected archive size");
    return int(value);
}
void check(const std::vector<Row>& rows,int a) {
    const Row& row=rows[a];
    int p=row.period;
    for (int i=2;i<=p;++i) {
        if (p%i) continue;
        bool different=false;
        for (int j=0;j<row.period && !different;++j)
            different=row.delta[row.start+j]!=row.delta[row.start+(j+row.period/i)%row.period];
        if (!different) throw std::runtime_error("period has a proper divisor");
        while (p%i==0) p/=i;
    }
    if (row.start && row.value(row.start-1)+row.period==row.value(row.start-1+row.period))
        throw std::runtime_error("nonminimal start");
    const int radius=a+1;
    int phase=1, threshold=1+radius;
    while (phase<=a) phase*=2;
    for (int i=0;i<=a;++i) {
        int64_t joint=std::lcm<int64_t>(phase,rows[i].period);
        if (joint>100000000) throw std::runtime_error("period limit");
        phase=int(joint);
        threshold=std::max(threshold,rows[i].start+radius+1);
    }
    int end=threshold+phase;
    std::vector<int> forbidden(2*radius+1,-1);
    std::vector<int> cursor(a,0);
    for (int b=0;b<end;++b) {
        int d=row.value(b);
        if (d<0 || std::abs(d-b)>radius || row.value(d)!=b)
            throw std::runtime_error("invalid completion partner");
        if (a || b) forbidden[radius+((a^b)-b)]=b;
        for (int i=0;i<a;++i) {
            auto& pos=cursor[i];
            int off=rows[i].delta[pos];
            forbidden[radius+off]=b;
            if (++pos==int(rows[i].delta.size())) pos=rows[i].start;
        }
        if (forbidden[radius+d-b]==b) throw std::runtime_error("losing-to-losing move");
        for (int e=std::max(0,b-radius);e<d;++e)
            if (row.value(e)>b && forbidden[radius+e-b]!=b)
                throw std::runtime_error("missing winning move");
    }
    std::cout<<a<<" "<<row.start<<" "<<row.period<<" "<<end<<"\n"<<std::flush;
}
int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) return 2;
    int maximum=std::stoi(argv[2]);
    const int first = argc==4 ? std::stoi(argv[3]) : 0;
    if (first<0 || maximum<first || maximum>1000) return 2;
    std::ifstream input(argv[1],std::ios::binary);
    char magic[8];
    if (!input.read(magic,8) || std::string(magic,8)!="PASSRBIN") return 2;
    std::vector<Row> rows(maximum+1);
    std::cout<<"a least_start least_period checked_columns\n";
    for (int a=0;a<=maximum;++a) {
        if (read_uint(input,4)!=a) throw std::runtime_error("wrong row");
        auto& row=rows[a];row.start=read_uint(input,4);row.period=read_uint(input,4);
        if (!row.period || row.start+row.period>100000000) throw std::runtime_error("invalid period");
        row.delta.resize(row.start+row.period);
        for (auto& off:row.delta) {
            int n=read_uint(input,2);off=int16_t(n<32768?n:n-65536);
            if (std::abs(int(off))>a+1) throw std::runtime_error("offset outside band");
        }
        if (a>=first) check(rows,a);
    }
    if (input.peek()!=EOF) throw std::runtime_error("extra rows");
}
