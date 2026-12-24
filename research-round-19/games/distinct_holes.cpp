// Generate the greedy sequence, then count distinct holes covered by old pairs.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>

int main() {
    const int max_k = 8192;
    std::vector<int> a{0,4};
    std::vector<unsigned char> excluded(9);
    excluded[8] = 1;
    for (int x=5; a.size()<=2*max_k; ++x) {
        if (x<(int)excluded.size() && excluded[x]) continue;
        if (excluded.size()<=2u*x) excluded.resize(2*x+1);
        for (int v : a) excluded[2*x-v]=1;
        a.push_back(x);
    }
    std::cout << "k interval_holes pairs distinct collisions max_multiplicity energy\n";
    for (int k=16; k<=max_k; k*=2) {
        const int count=(k+4)/5, start=7*k/8;
        std::vector<unsigned short> mult(a[2*k]-a[k]);
        for (int i=0; i<count; ++i) for (int j=start; j<k; ++j) {
            int y=2*a[j]-a[i];
            assert(a[k]<=y && y<a[2*k]);
            ++mult[y-a[k]];
        }
        for (int i=k; i<2*k; ++i) assert(!mult[a[i]-a[k]]);
        long long pairs=(long long)count*(k-start), distinct=0, energy=0;
        for (long long m : mult) { distinct+=m>0; energy+=m*m; }
        int parities=1+std::any_of(a.begin(),a.begin()+count,[](int z){return z%2;});
        assert(distinct>=count+parities*(k-start-1));
        assert(distinct*energy>=pairs*pairs);
        std::cout<<k<<' '<<mult.size()-k<<' '<<pairs<<' '<<distinct<<' '
                 <<pairs-distinct<<' '<<*std::max_element(mult.begin(),mult.end())
                 <<' '<<energy<<'\n';
    }
}
