// The last witness of an already verified route is held fixed.
#define main round_seven_main
#include "../../research-round-7/words/radius.cpp"
#undef main

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    int d=stoi(argv[1]), e=stoi(argv[2]), s=stoi(argv[3]), h=stoi(argv[4]), cap=stoi(argv[5]);
    string w="0";
    for (int generation=0;generation<12;++generation) w=expand(w);
    Layer parent(w,d,e), child(expand(w),d,e);
    if (s<0 || h<=0 || s+3*h>int(w.size()) || !parent.good(s,h) || cap<1) return 2;
    Cut found{};
    auto has_child=[&](int r) {
        return lifts(parent,child,{s,h},r,[&](Cut candidate){found=candidate;return true;});
    };
    if (!has_child(cap)) {
        cout<<"fixed parent "<<s<<' '<<h<<" no child at radius "<<cap<<'\n';
        return 0;
    }
    int lower=-1, upper=cap;
    while (lower+1<upper) {
        int mid=(lower+upper)/2;
        if (has_child(mid)) upper=mid;
        else lower=mid;
    }
    if (!has_child(upper)) return 2;
    cout<<"direction "<<d<<' '<<e<<" fixed parent "<<s<<' '<<h
        <<" minimum child radius "<<upper<<" child "<<found.s<<' '<<found.h<<'\n';
}
