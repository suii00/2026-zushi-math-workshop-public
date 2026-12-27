// CN(6,2). Additional boundaries are hypotheses verified by a full cycle.
// Differences from the first phase, all verified by the transition.
#define ZUSHI_UPPER 524
namespace {
constexpr int copies=4;
struct Entry{int phase,height,index;};
constexpr Entry toggles[]={
    {1,516,104},
    {1,521,196},
    {1,521,198},
    {1,522,32},
    {1,522,100},
    {1,522,117},
    {1,523,148},
    {1,523,242},
    {2,518,101},
    {2,520,98},
    {2,521,196},
    {2,521,198},
    {2,522,98},
    {2,522,100},
    {3,516,104},
    {3,518,101},
    {3,521,196},
    {3,521,198},
    {3,522,100},
    {3,522,117},
    {3,523,148},
    {3,523,242},
};
} // namespace
#include "phase_kernel.hpp"

int main(){
    prepare();
    solve();
    output();
}
