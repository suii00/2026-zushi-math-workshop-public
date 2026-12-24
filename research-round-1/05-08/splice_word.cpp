// Insert a short block into Keränen's word, optionally replacing one letter.
// Only factors touching the edit can be new. Verify a survivor independently
// over ALL factors with finite_words.cpp before using it as a witness.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Counts=std::array<int,2>;

int main(int argc,char** argv){
    if(argc!=5)throw std::runtime_error("seed inserted_length removed_length output");
    std::string seed;std::ifstream in(argv[1]);in>>seed;
    if(seed.empty()||seed.find_first_not_of("abc")!=std::string::npos)throw std::runtime_error("invalid seed");
    int insert=std::stoi(argv[2]),removed=std::stoi(argv[3]),n=seed.size();
    if(insert<=removed||insert>6||removed<0)throw std::runtime_error("unsupported edit");
    int goal=n+insert-removed;
    std::vector<Counts> counts(n+1);
    for(int i=0;i<n;++i){counts[i+1]=counts[i];if(seed[i]!='c')++counts[i+1][seed[i]-'a'];}
    std::vector<Counts> block_counts(insert+1);
    int edits=0,choices=1;
    for(int i=0;i<insert;++i)choices*=3;
    for(int pos=0;pos+removed<=n;++pos){
        for(int code=0;code<choices;++code){
            int index=code;std::string block(insert,'a');
            for(int i=0;i<insert;++i){
                block[i]=char('a'+index%3);index/=3;block_counts[i+1]=block_counts[i];
                if(block[i]!='c')++block_counts[i+1][block[i]-'a'];
            }
            ++edits;
            Counts shift;
            for(int d=0;d<2;++d)shift[d]=block_counts.back()[d]+counts[pos][d]-counts[pos+removed][d];
            auto prefix=[&](int i,int d){
                if(i<=pos)return counts[i][d];
                if(i>=pos+insert)return counts[i-insert+removed][d]+shift[d];
                return counts[pos][d]+block_counts[i-pos][d];
            };
            bool valid=true;
            for(int k=2;valid&&2*k<=goal;++k){
                int right=std::min(pos+insert-1,goal-2*k);
                for(int a=std::max(0,pos-2*k+1);a<=right;++a){
                    if(prefix(a,0)+prefix(a+2*k,0)==2*prefix(a+k,0)&&
                       prefix(a,1)+prefix(a+2*k,1)==2*prefix(a+k,1)){valid=false;break;}
                }
            }
            if(valid){
                std::ofstream out(argv[4]);out<<seed.substr(0,pos)<<block<<seed.substr(pos+removed)<<'\n';
                std::cout<<"survivor pos0="<<pos<<" inserted="<<block<<" removed="<<removed<<" tested="<<edits<<" length="<<goal<<"\n";return 0;
            }
        }
    }
    std::cout<<"no survivor inserted="<<insert<<" removed="<<removed<<" edits="<<edits<<"\n";
}
