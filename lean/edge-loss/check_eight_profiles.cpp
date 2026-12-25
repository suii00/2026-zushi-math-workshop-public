// C++17. Check every sequence of actual child profiles without upper bounds.
// One input line per distinct six-tuple: size, six costs, all, root absent.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

namespace {
using Count=long long;
struct Profile {
    // cost[h][o] allows h holes and o omissions.
    int cost[2][3];
    Count all, off;
};
vector<Profile> bySize[15];
Count sequences[25], tooHigh[25], risk[25], both[25], cases[25], roots[25];
int cap[25];
void require(bool ok) { if(!ok) throw logic_error("profile disagreement"); }

Profile join(const Profile& f,const Profile& g) {
    Profile a{};
    a.all=f.all*g.all;
    a.off=f.off*g.off;
    for(int h=0;h<=1;h++) for(int o=0;o<=2;o++) {
        int& best=a.cost[h][o];
        best=10000000;
        for(int k=0;k<=o;k++) {
            // Put the initial-hole allowance on either side.
            best=min(best, f.cost[0][k]+g.cost[h][o-k]);
            best=min(best, f.cost[h][k]+g.cost[0][o-k]);
        }
    }
    return a;
}

void visit(int first, int order, const Profile& f) {
    if(order>=18) {
        ++sequences[order];
        const int price=f.cost[1][2];
        const bool high=price>cap[order];
        const bool badR=price%144==0 &&
            ((order==18 && price>=4*144) || (order==19 && price>=7*144));
        if(high) tooHigh[order]+=f.all;
        if(badR) risk[order]+=f.all;
        if(high && badR) both[order]+=f.all;
        if(high || badR) {
            cases[order]+=f.all;
            roots[order]+=f.all+f.off;
        }
    }
    for(int k=first;k<=14 && order+k<=24;k++)
        for(const Profile& g:bySize[k]) visit(k,order+k,join(f,g));
}
}

int main() {
    int k;
    Count all=0;
    while(cin>>k) {
        Profile p{};
        require(1<=k && k<=14);
        for(int o=0;o<=2;o++) for(int h=0;h<=1;h++)
            cin>>p.cost[h][o];
        cin>>p.all>>p.off;
        require(cin.good() && p.all>=p.off && p.off>=0);
        bySize[k].push_back(p);
        all+=p.all;
    }
    require(cin.eof() && all==504060);
    int a=144,b=233;
    for(int i=15;i<=24;i++) {
        cap[i]=a+144;
        int next=a+b; a=b;b=next;
    }
    Profile empty{};
    empty.all=empty.off=1;
    visit(1,1,empty);
    cout<<"order profiles high R_only both cases targets\n";
    const Count want[7]={375377,23845,57,0,0,0,0};
    const Count goals[7]={481944,30406,84,0,0,0,0};
    for(int i=18;i<=24;i++) {
        cout<<i<<" "<<sequences[i]<<" "<<tooHigh[i]<<" "<<risk[i]<<" "
            <<both[i]<<" "<<cases[i]<<" "<<roots[i]<<"\n";
        require(cases[i]==want[i-18] && roots[i]==goals[i-18]);
    }
}
