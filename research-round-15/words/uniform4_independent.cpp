// Literal Parikh sorting, and all 81 choices for each source letter.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>
bool good(const std::string& w) {
    for(int end=4;end<=int(w.size());++end)
        for(int h=2;2*h<=end;++h) {
            auto a=w.substr(end-2*h,h), b=w.substr(end-h,h);
            std::sort(a.begin(),a.end()); std::sort(b.begin(),b.end());
            if(a==b)return false;
        }
    return true;
}
int main() {
    std::vector<std::string> words;
    for(int code=0;code<81;++code) {
        std::string w(4,'a');int val=code;
        for(char& c:w){c+=val%3; val/=3;}
        words.push_back(w);
    }
    long long eight=0, nine=0, covered=0;
    for(const auto& a:words)for(const auto& b:words)for(const auto& c:words){
        auto prefix=a+b+c+a+c;
        if(!good(prefix)){covered+=81;continue;}
        for(const auto& d:words) {
            ++covered;
            const auto w=prefix+d+c+b;
            if(good(w)) {++eight;if(good(w+c))++nine;}
        }
    }
    std::cout<<"all four-letter images checked "<<covered<<" surviving on abcacdcb "<<eight
             <<" surviving on abcacdcbc "<<nine<<'\n';
    return covered==43046721 && eight>0 && nine==0 ? 0 : 1;
}
