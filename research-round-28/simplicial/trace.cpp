// CN(6,2) over sixteen lower periods. Early phases may be transient.
#define ZUSHI_UPPER 592
namespace {
constexpr int cycle=16, copies=2*cycle;
}
#include "trace_kernel.hpp"

int main(){
    load_seeds(cut,late,cycle);
    load_seeds(late,upper,copies);
    std::string unused;
    assert(!(std::cin>>unused) && std::cin.eof());
    prepare();
    track();
    output();
    exceptions();
}
