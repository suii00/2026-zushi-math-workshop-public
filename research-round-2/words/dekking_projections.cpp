// Cubes aligned to source-letter boundaries in binary uniform images of Dekking's word.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using Direction=std::pair<int,int>;
using Witness=std::pair<int,int>; // start, source block length

Direction primitive(int a,int b) {
    if (a==0 && b==0) return {0,0};
    int g=std::gcd(a,b);
    if (a<0 || (a==0 && b<0)) g=-g;
    return {a/g,b/g};
}

int main(int argc,char** argv) {
    if (argc>2) return 3;
    const std::array<std::string,3> subst{"0012","112","022"};
    std::string word="0";
    for (int it=0;it<9;++it) {
        std::string next;
        for (char c:word) next+=subst[c-'0'];
        word.swap(next);
    }
    int size=word.size();
    std::vector<int> a(size+1),b(size+1);
    for (int i=0;i<size;++i) {
        a[i+1]=a[i]+(word[i]=='0'); b[i+1]=b[i]+(word[i]=='1');
    }
    std::map<Direction, std::array<int,3>> representatives;
    for (int x=0;x<=8;++x) for (int y=0;y<=8;++y) for (int z=0;z<=8;++z)
        representatives.emplace(primitive(x-z,y-z),std::array<int,3>{x,y,z});
    std::cout << "source length " << size << " weight directions " << representatives.size() << '\n';
    for (int low : {64,256,1024,4096}) {
        std::map<Direction,Witness> found;
        found[{0,0}]={0,low};
        for (int p=low;p<2*low && found.size()!=representatives.size();++p) {
            for (int i=0;i+3*p<=size;++i) {
                // Excesses of source letters 0 and 1 in successive block pairs.
                int d0=a[i]-2*a[i+p]+a[i+2*p], d1=b[i]-2*b[i+p]+b[i+2*p];
                int e0=a[i+p]-2*a[i+2*p]+a[i+3*p], e1=b[i+p]-2*b[i+2*p]+b[i+3*p];
                if (d0*e1!=d1*e0) continue;
                if (d0==0 && d1==0) {d0=e0;d1=e1;}
                if (d0==0 && d1==0) return 1; // The source itself would have an abelian cube.
                Direction dir=primitive(-d1,d0);
                if (representatives.count(dir)) found.emplace(dir,Witness{i,p});
            }
        }
        int largest=0;
        for (const auto& item : found) {
            auto [i,p]=item.second;
            const auto& weight=representatives.at(item.first);
            std::array<int,3> sums{};
            for (int pos=0;pos<3*p;++pos) sums[pos/p]+=weight[word[i+pos]-'0'];
            if (sums[0]!=sums[1] || sums[1]!=sums[2]) return 2;
            largest=std::max(largest,p);
        }
        std::cout << "source period band " << low << ".." << 2*low-1
                  << " covered " << found.size() << " max first period " << largest;
        for (const auto& item:representatives) if (!found.count(item.first))
            std::cout << " missing(" << item.first.first << "," << item.first.second << ")";
        std::cout << '\n';
        if (low==4096 && argc==2) {
            std::ofstream out(argv[1]);
            out << "w0-w2\tw1-w2\tstart\tsource_period\n";
            for (const auto& item:found)
                out << item.first.first << '\t' << item.first.second << '\t'
                    << item.second.first << '\t' << item.second.second << '\n';
            if (!out) return 4;
        }
        if (low==4096) {
            for (Direction dir: {Direction{1,0},Direction{0,1},Direction{1,1},Direction{7,-1}}) {
                auto it=found.find(dir);
                if (it!=found.end()) std::cout << "dir(" << dir.first << "," << dir.second
                    << ") start " << it->second.first << " period " << it->second.second << '\n';
            }
        }
    }
}
