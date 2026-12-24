// Assign a ternary word of length two to each distinct ordered source pair.
// A square in a prefix excludes all assignments of the as-yet-unseen pairs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Search {
    std::vector<int> pairs;
    std::array<int,12> code;
    std::array<uint64_t,13> powers;
    std::vector<int> as{0},bs{0};
    std::string output, latest_example;
    uint64_t rejected=0, leaves=0, escapes=0;
    int latest=0;
    Search() {
        const std::string seed=
            "abcacdcbcdcadcdbdaba" "cabadbabcbdbcbacbcdcacbabd"
            "abacadcbcdcac" "dbcbacbcdcacdcbdcdadbdcbca";
        assert(seed.size()==85);
        int id[4][4]={}, next=0;
        for(int a=0;a<4;++a) for(int b=0;b<4;++b) if(a!=b) id[a][b]=next++;
        for(size_t i=1;i<seed.size();++i) {
            assert(seed[i-1]!=seed[i]);
            pairs.push_back(id[seed[i-1]-'a'][seed[i]-'a']);
        }
        code.fill(-1);
        powers[0]=1;
        for(int i=1;i<=12;++i) powers[i]=9*powers[i-1];
    }
    bool append(int value) {
        output.push_back('a'+value);
        as.push_back(as.back()+(value==0));
        bs.push_back(bs.back()+(value==1));
        const int end=output.size();
        for(int h=2;2*h<=end;++h) {
            if(as[end]+as[end-2*h]!=2*as[end-h] || bs[end]+bs[end-2*h]!=2*bs[end-h]) continue;
            std::string l=output.substr(end-2*h,h),r=output.substr(end-h,h);
            std::sort(l.begin(),l.end());std::sort(r.begin(),r.end());
            assert(l==r);
            if(end>latest) {latest=end;latest_example=output;}
            return false;
        }
        return true;
    }
    void visit(size_t pos,int assigned) {
        if(pos==pairs.size()) {escapes+=powers[12-assigned];return;}
        int id=pairs[pos], old=code[id];
        for(int choice=0;choice<9;++choice) {
            if(old>=0 && choice!=old) continue;
            code[id]=choice;
            int size=output.size(),used=assigned+(old<0);
            if(append(choice/3) && append(choice%3)) visit(pos+1,used);
            else {rejected+=powers[12-used];++leaves;}
            output.resize(size);
            as.resize(size+1);bs.resize(size+1);
        }
        code[id]=old;
    }
};
int main(){
    Search s;
    s.visit(0,0);
    assert(s.rejected+s.escapes==s.powers[12]);
    std::cout<<"assignments="<<s.powers[12]<<" rejected="<<s.rejected<<" escaped="<<s.escapes
             <<" prefix_leaves="<<s.leaves<<" latest="<<s.latest<<" latest_example="<<s.latest_example<<'\n';
}
