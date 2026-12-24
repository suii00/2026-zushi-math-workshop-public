// Join two previously square-free pieces at distinct cuts and test all new factors.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

#include "join06.hpp"

int main(int argc,char**argv) {
    if(argc!=4) throw std::runtime_error("join06 input.txt trials survivor.txt");
    std::ifstream in(argv[1]);std::string original;in>>original;
    if(original.size()!=25379 || original.find_first_not_of("abc")!=std::string::npos)
        throw std::runtime_error("expected ternary reference word of length 25379");
    int trials=std::stoi(argv[2]); Piece left(original);
    std::vector<Piece> variants;
    std::string perm="abc";
    do {
        std::string w=original;
        for(char &c:w)c=perm[c-'a'];
        variants.emplace_back(w);
        std::reverse(w.begin(),w.end());variants.emplace_back(w);
    } while(std::next_permutation(perm.begin(),perm.end()));
    std::mt19937 rng(20261126);const int n=original.size();
    int longest=0, best_i=0,best_j=0,best_variant=0;
    std::array<int,6> cleared{};const std::array<int,6> thresholds{4,8,16,32,64,128};
    for(int k=0;k<trials;++k) {
        int i,j;
        do {i=1+rng()%n;j=rng()%n;} while(i<=j);
        const int v=rng()%variants.size(); const Piece &right=variants[v];
        Witness bad=first_bad(left,right,i,j);
        if(!bad.half) {
            std::ofstream out(argv[3]);out<<original.substr(0,i)+right.word.substr(j)<<'\n';
            std::cout<<"survivor length="<<i+n-j<<" cuts="<<i<<','<<j<<" variant="<<v<<" trial="<<k<<'\n';
            return 0;
        }
        int left_size=i-bad.start;
        std::string a=original.substr(bad.start,left_size)+right.word.substr(j,2*bad.half-left_size);
        for(char c:std::string("abc")) {
            if(std::count(a.begin(),a.begin()+bad.half,c)!=std::count(a.begin()+bad.half,a.end(),c))
                throw std::logic_error("incorrect rejection");
        }
        for(std::size_t t=0;t<thresholds.size();++t)cleared[t]+=bad.half>thresholds[t];
        if(bad.half>longest) {longest=bad.half;best_i=i;best_j=j;best_variant=v;}
    }
    std::cout<<"tested "<<trials<<" joins; all lengths > "<<n<<"; no survivor\n";
    for(std::size_t t=0;t<thresholds.size();++t)std::cout<<"clear through half "<<thresholds[t]<<": "<<cleared[t]<<'\n';
    std::cout<<"largest first obstruction: half="<<longest<<" i="<<best_i<<" j="<<best_j<<" variant="<<best_variant<<'\n';
}
