// Test every non-erasing ternary code with each of its four image lengths at most three.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

using Code = std::array<std::string,4>;
const std::string first =
    "abcacdcbcdcadcdbdaba"
    "cabadbabcbdbcbacbcdcacbabd"
    "abacadcbcdcac"
    "dbcbacbcdcacdcbdcdadbdcbca";

struct Hit { int end, half; std::string factor; };

Hit first_square(const Code& code) {
    std::array<int,256> a{},b{};
    std::string prefix;
    for (char input : first) {
        for (char ch : code[input-'a']) {
            prefix.push_back(ch);
            int end = prefix.size();
            a[end]=a[end-1]+(ch=='a');
            b[end]=b[end-1]+(ch=='b');
            for (int k=2; 2*k<=end; ++k) {
                if (a[end]+a[end-2*k]==2*a[end-k] &&
                    b[end]+b[end-2*k]==2*b[end-k]) {
                    return {end,k,prefix.substr(end-2*k)};
                }
            }
        }
    }
    return {-1,0,{}};
}

int main() {
    if (first.size()!=85) return 1;
    std::vector<std::string> choices, layer{""};
    for (int n=1; n<=3; ++n) {
        std::vector<std::string> next;
        for (const auto& s : layer)
            for (char c : std::string("abc")) next.push_back(s+c);
        choices.insert(choices.end(),next.begin(),next.end());
        layer.swap(next);
    }
    int tested=0, escaped=0, latest=0;
    Hit example{};
    Code worst;
    for (const auto& a : choices) for (const auto& b : choices)
    for (const auto& c : choices) for (const auto& d : choices) {
        Code code{a,b,c,d};
        auto hit=first_square(code);
        ++tested;
        if (hit.end<0) { ++escaped; continue; }
        // Directly sort the two literal blocks for every witness.
        auto x=hit.factor.substr(0,hit.half), y=hit.factor.substr(hit.half);
        std::sort(x.begin(),x.end()); std::sort(y.begin(),y.end());
        if (x!=y || hit.half<2) return 2;
        if (hit.end>latest) { latest=hit.end; example=hit; worst=code; }
    }
    std::cout << "codings " << tested << " escaped " << escaped
              << " latest first end " << latest << " half " << example.half
              << " factor " << example.factor << " code";
    for (const auto& image : worst) std::cout << ' ' << image;
    std::cout << '\n';
    return escaped!=0;
}
