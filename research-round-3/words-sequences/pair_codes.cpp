// One ternary output symbol per ordered adjacent pair of Keränen source letters.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>

int main() {
    const std::string seed =
        "abcacdcbcdcadcdbdaba" "cabadbabcbdbcbacbcdcacbabd"
        "abacadcbcdcac" "dbcbacbcdcacdcbdcdadbdcbca";
    assert(seed.size() == 85);
    int idx[4][4] = {};
    int num = 0;
    for (int a=0; a<4; ++a)
        for (int b=0; b<4; ++b)
            if (a != b) idx[a][b] = num++;
    std::vector<int> pairs;
    for (size_t i=1; i<seed.size(); ++i) {
        assert(seed[i-1] != seed[i]);
        pairs.push_back(idx[seed[i-1]-'a'][seed[i]-'a']);
    }
    std::array<int,12> code{}, worst{};
    std::array<int,85> count_a{}, count_b{};
    std::string witness;
    int maximum=0, escaped=0, tested=0, latest_half=0;
    do {
        ++tested;
        std::string output;
        bool found=false;
        for (int id : pairs) {
            int symbol=code[id];
            output.push_back('a'+symbol);
            int end=static_cast<int>(output.size());
            count_a[end]=count_a[end-1]+(symbol == 0);
            count_b[end]=count_b[end-1]+(symbol == 1);
            for (int half=2; 2*half<=end; ++half) {
                if (count_a[end]+count_a[end-2*half] != 2*count_a[end-half] ||
                    count_b[end]+count_b[end-2*half] != 2*count_b[end-half]) continue;
                auto x=output.substr(end-2*half,half), y=output.substr(end-half,half);
                std::sort(x.begin(),x.end());
                std::sort(y.begin(),y.end());
                assert(x==y);
                if (end>maximum) {
                    maximum=end;
                    latest_half=half;
                    witness=output;
                    worst=code;
                }
                found=true;
                break;
            }
            if (found) break;
        }
        escaped+=!found;
        int digit=0;
        while (digit<12 && code[digit]==2) code[digit++]=0;
        if (digit==12) break;
        ++code[digit];
    } while (true);
    std::cout << "tested=" << tested << " escaped=" << escaped << " latest=" << maximum
              << " half=" << latest_half << " output=" << witness << " code=";
    for (int v:worst) std::cout << char('a'+v);
    std::cout << '\n';
    assert(tested==531441 && !escaped);
}
