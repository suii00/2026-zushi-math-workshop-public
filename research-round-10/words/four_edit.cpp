// Change at most k entries of the round-nine code. For each consistent
// assignment, stop exactly at its first prohibited abelian square.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

const std::string seed = "abcacdcbcdcadcdbdabacabadbabcbdbcbacbcdcacbabd"
                         "abacadcbcdcacdbcbacbcdcacdcbdcdadbdcbca";
const std::array<std::string,12> base = {"a","cb","ccc","b","a","aa","bb","c","a","aca","b","a"};
struct Search {
    std::array<std::string,12> code = {}, best_code = {};
    std::vector<std::string> words;
    std::array<int,350> zeros = {}, ones = {};
    int n = 0, best = 0;
    std::uint64_t nodes = 0;

    Search() {
        std::vector<std::string> frontier{""};
        for (int length=1; length<=4; ++length) {
            std::vector<std::string> next;
            for (const auto& prefix:frontier)
                for (char c:std::string("abc")) next.push_back(prefix+c);
            words.insert(words.end(),next.begin(),next.end());
            frontier.swap(next);
        }
    }
    bool append(const std::string& word) {
        for (char c:word) {
            ++n;
            zeros[n]=zeros[n-1]+(c=='a'); ones[n]=ones[n-1]+(c=='b');
            for (int h=2; 2*h<=n; ++h)
                if (zeros[n]+zeros[n-2*h]==2*zeros[n-h] &&
                    ones[n]+ones[n-2*h]==2*ones[n-h]) return false;
        }
        return true;
    }
    void visit(int i,int budget) {
        ++nodes;
        if (i>best) { best=i; best_code=code; }
        if (i+1==int(seed.size())) return;
        int a=seed[i]-'a', b=seed[i+1]-'a', p=3*a+b-(b>a);
        int prev=n;
        if (!code[p].empty()) {
            if (append(code[p])) visit(i+1,budget);
            n=prev;
            return;
        }
        for (const auto& image:words) {
            int cost=(image!=base[p]);
            if (cost>budget) continue;
            code[p]=image;
            if (append(image)) visit(i+1,budget-cost);
            n=prev;
        }
        code[p].clear();
    }
};
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int budget=std::stoi(argv[1]);
    if (budget<0 || budget>12) return 2;
    Search search;
    search.visit(0,budget);
    std::cout<<"edits "<<budget<<" longest_edges "<<search.best<<" nodes "<<search.nodes<<" code";
    for (int p=0;p<12;++p)
        std::cout<<' '<<(search.best_code[p].empty()?base[p]:search.best_code[p]);
    std::cout<<'\n';
}
