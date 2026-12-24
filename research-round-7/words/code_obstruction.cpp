// Search all pair-image codes over a prescribed finite Keränen factor.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Count=__uint128_t;
std::string decimal(Count n){
    std::string s; do{s+=char('0'+n%10);n/=10;}while(n);
    std::reverse(s.begin(),s.end());return s;
}
const std::string seed="abcacdcbcdcadcdbdaba" "cabadbabcbdbcbacbcdcacbabd"
                       "abacadcbcdcac" "dbcbacbcdcacdcbdcdadbdcbca";
struct Search {
    std::vector<int> input;
    std::array<std::vector<std::string>,12> options;
    std::array<int,12> chosen;
    std::vector<int> az{0}, bz{0}; std::string built,winner;
    Count lost=0,live=0,space=1;int latest=0;bool stop;
    Search(const std::array<int,12>& domain,int start,int edges,bool first):stop(first){
        chosen.fill(-1);
        for(int p=0;p<12;++p) {
            int choices=1;
            for(int len=1;len<=3;++len){
                choices*=3;if(!(domain[p]&(1<<len)))continue;
                for(int x=0;x<choices;++x){int value=x;std::string word(len,'a');
                    for(int j=len-1;j>=0;--j){word[j]+=value%3;value/=3;}
                    options[p].push_back(word);
                }
            }
            space*=options[p].size();
        }
        for(int j=start;j<start+edges;++j){int a=seed.at(j)-'a',b=seed.at(j+1)-'a';input.push_back(3*a+b-(b>a));}
    }
    bool letter(char c){
        built.push_back(c);
        az.push_back(az.back()+(c=='a'));bz.push_back(bz.back()+(c=='b'));
        int n=built.size();
        for(int j=n-2;j*2>=n;--j)if(az[n]+az[2*j-n]==2*az[j]&&bz[n]+bz[2*j-n]==2*bz[j]){
            latest=std::max(n,latest);return false;
        }
        return true;
    }
    bool search(size_t i,Count weight) {
        if(i==input.size()){live+=weight;winner=built;return stop;}
        int p=input[i],q=chosen[p];
        const auto& opt=options[p]; if(q<0)weight/=opt.size();
        for(int j=q<0?0:q;j<(q<0?int(opt.size()):q+1);++j){
            Count multiplicity=1;
            if(i==0){
                // Only the first output block is quotiented by colour permutations.
                std::array<int,3> ren{-1,-1,-1};int used=0;bool canonical=true;
                for(char c:opt[j]){int a=c-'a';if(ren[a]<0)ren[a]=used++;if(ren[a]!=a)canonical=false;}
                if(!canonical)continue;
                multiplicity=(used==1?3:6);
            }
            size_t previous=built.size();chosen[p]=j;bool safe=true;
            for(char c:opt[j])if(!letter(c)){safe=false;break;}
            if(safe){if(search(i+1,weight*multiplicity))return true;}
            else lost+=weight*multiplicity;
            built.resize(previous);az.resize(previous+1);bz.resize(previous+1);
        }
        chosen[p]=q;return false;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    std::string mode=argv[1]; int start=std::stoi(argv[2]),edges=std::stoi(argv[3]);bool first=std::stoi(argv[4])!=0;
    if(start<0||edges<1||start+edges>=int(seed.size()))return 2;
    std::array<int,12> domain;int profiles=0,latest=0;Count excluded=0,surviving=0;
    for(int mask=0;mask<4096;++mask){
        if(mode=="two" ? __builtin_popcount(unsigned(mask))!=2 : mask!=0)continue;
        for(int p=0;p<12;++p)domain[p]=mode=="two"?1<<((mask&(1<<p))?3:2):mode=="mixed"?12:mode=="all"?14:0;
        if(!domain[0])return 2;
        Search search(domain,start,edges,first);bool found=search.search(0,search.space);
        if(found){std::cout<<"survivor "<<search.winner<<'\n';return 0;}
        assert(search.lost+search.live==search.space);++profiles;
        excluded+=search.lost;surviving+=search.live;latest=std::max(latest,search.latest);
    }
    std::cout<<mode<<" start "<<start<<" input_edges "<<edges<<" profiles "<<profiles
             <<" excluded "<<decimal(excluded)<<" survivors "<<decimal(surviving)<<" latest "<<latest<<'\n';
}
