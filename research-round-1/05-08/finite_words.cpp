// Search consecutive factors. For a binary block equal length and equal 1-count
// determine its Parikh vector; for ternary blocks two counts suffice.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

struct Prefix {
    std::string word;
    std::vector<std::array<int,2>> totals{{0,0}};
    void push(char c) {
        auto next=totals.back();
        next[0]+=(c=='a');
        next[1]+=(c=='b');
        totals.push_back(next);
        word.push_back(c);
    }
    void pop() {word.pop_back();totals.pop_back();}
    bool valid_end(int problem) const {
        int n=static_cast<int>(word.size());
        if(problem==6) {
            for(int k=2;k<=n/2;++k) {
                if(totals[n][0]+totals[n-2*k][0]==2*totals[n-k][0] &&
                   totals[n][1]+totals[n-2*k][1]==2*totals[n-k][1]) return false;
            }
        } else {
            for(int k=3;k<=n/3;++k) {
                int block=totals[n][0]-totals[n-k][0];
                if(totals[n-k][0]-totals[n-2*k][0]==block &&
                   totals[n-2*k][0]-totals[n-3*k][0]==block) return false;
            }
        }
        return true;
    }
};

// Independent verifier scans by period and slides the actual block counts one
// character at a time, with no access to prefix counts or the search predicate.
bool verify(const std::string& s, int problem) {
    const int blocks=problem==6 ? 2 : 3;
    for(int k=problem==6 ? 2 : 3; blocks*k<=static_cast<int>(s.size());++k) {
        std::array<std::array<int,3>,3> hist{};
        for(int j=0;j<blocks;++j)
            for(int i=0;i<k;++i) ++hist[j][s[j*k+i]-'a'];
        for(int start=0;;++start) {
            if(hist[0]==hist[1] && (blocks==2 || hist[1]==hist[2])) return false;
            if(start+blocks*k==static_cast<int>(s.size())) break;
            for(int j=0;j<blocks;++j) {
                --hist[j][s[start+j*k]-'a'];
                ++hist[j][s[start+(j+1)*k]-'a'];
            }
        }
    }
    return true;
}

struct Search {
    int problem, target;
    uint64_t count=0, budget;
    std::mt19937 random;
    std::string best;
    bool search(Prefix& p) {
        if(p.word.size()>best.size()) best=p.word;
        if(p.word.size()>=static_cast<size_t>(target)) return true;
        if(count>=budget) return false;
        ++count;
        const int alphabet=problem==6?3:2;
        std::array<char,3> order{'a','b','c'};
        for(int i=alphabet-1;i>0;--i) std::swap(order[i],order[random()%(i+1)]);
        for(int i=0;i<alphabet;++i) {
            p.push(order[i]);
            bool found=p.valid_end(problem) && search(p);
            p.pop();
            if(found) return true;
            if(count>=budget) return false;
        }
        return false;
    }
};

int main(int argc,char** argv) {
    if(argc!=8) {
        std::cerr<<"usage: finite_words 6|8 seed-file-or-- trim-from-right target budget rng-seed output-word\n"; return 2;
    }
    int problem=std::stoi(argv[1]), trim=std::stoi(argv[3]), target=std::stoi(argv[4]);
    if(problem!=6 && problem!=8) throw std::runtime_error("bad problem");
    std::string s;
    if(std::string(argv[2])!="-") {
        std::ifstream in(argv[2]); if(!(in>>s)) throw std::runtime_error("missing seed");
    }
    if(s.find_first_not_of(problem==6?"abc":"ab")!=std::string::npos) throw std::runtime_error("invalid alphabet");
    if(trim<0 || static_cast<size_t>(trim)>s.size()) throw std::runtime_error("bad trim");
    s.resize(s.size()-trim);
    Prefix p;
    for(char c:s)p.push(c);
    Search run{problem,target,0,std::stoull(argv[5]),std::mt19937(static_cast<unsigned int>(std::stoul(argv[6]))),s};
    bool reached=run.search(p);
    bool valid=verify(run.best,problem);
    if(!valid) throw std::runtime_error("independent verification rejected word");
    std::ofstream out(argv[7]); out<<run.best<<'\n'; if(!out) throw std::runtime_error("cannot write witness");
    std::cout<<"problem "<<problem<<" seed "<<s.size()<<" visited "<<run.count<<" budget "<<run.budget<<" target "<<target<<" reached "<<reached<<" best "<<run.best.size()<<" independently_valid "<<valid<<"\n";
}
