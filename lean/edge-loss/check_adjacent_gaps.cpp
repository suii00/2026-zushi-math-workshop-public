// Additional test for AdjacentGaps.md. Run OneGap's ordinary induction first.
#define CHECK_ADJACENT_GAPS
#include "check_one_gap.cpp"

// Preserve weaker tables, including all additional guarantees.
void retain(Kids& reps,const Table& z){
    for(int i:reps)if(z.above(T[i]))return;
    erase_if(reps,[&](int i){return T[i].above(z);});
    reps.push_back(save(z));
}

// OneGap's D guarantee also works if a C child supports (UR,UR).
int accepts_D(const Kids& r){
    if(extension(B,r))return 1;
    int w=code("UR");
    for(int i=0;i<int(r.size());i++){
        if(T[r[i]].cells[w*D+w]<0)continue;
        auto t=r;t.erase(t.begin()+i);
        if(t.empty()||loop(t)>=0)return 1;
    }
    return 0;
}

struct Mark{
    int id,v;
    bool alone;
};
vector<Mark> branches(const vector<Kids>& rest){
    Kids ends;
    for(auto& r:rest){
        auto z=side(r).up;
        z.flag=accepts_D(r);
        // Flag 2 includes the guarantee of flag 1.
        if(z.flag&&r.size()==1&&T[r[0]].cells[code("S")*D+code("URUR")]>=2)
            z.flag=2;
        retain(ends,z);
    }
    vector<Mark> marks;
    int ordinary=0,closed=0;
    for(int v:ends)for(auto r:rest){
        r.insert(r.begin(),v);
        auto z=side(r).up;
        z.flag=accepts_D(r);
        if(any_of(P[B].begin(),P[B].end(),[&](int i){return z.above(T[i]);})){
            ++ordinary;continue;
        }
        int i=save(z);
        if(loop({i})>=0){++closed;continue;}
        marks.push_back({i,v,r.size()==1});
    }
    cout<<"extras "<<rest.size()<<" distal "<<ends.size()<<" ordinary "<<ordinary
        <<" closed "<<closed<<" marked "<<marks.size()<<endl;
    return marks;
}

array<int,3> used{};
// Change the root from x to u. The full y side is now one of x's children.
// The old X-Y edge and the X-U edge both have two endpoints outside I.
bool reroot(const Mark& mark,Kids r,const Virt& y){
    if(!mark.alone||r.size()>2)return false;
    check(!r.empty()&&r.back()==mark.id);
    r.pop_back();r.push_back(save(y.up));
    auto t=go(B,r,Branch,true);
    check(t.cells==direct(B,r).cells);
    auto can=[&](const Table& d){
        for(int j=0;j<N;j++)if(t.cells[j]+d.cells[j]>=0)return true;
        return false;
    };
    // u starts empty, with v still full.
    if(can(rootproj({mark.v}))){++used[0];return true;}
    // D at v leaves u empty, gaining at least zero.
    if(T[mark.v].flag>=1&&can(rootproj({}))){++used[1];return true;}
    // Start at v. Its child has (S,URUR) with gain at least two.
    if(T[mark.v].flag==2){
        int a=code("U"),b=code("SD");
        if(max(t.cells[D*a+b],t.cells[D*b+a])>=-2){++used[2];return true;}
    }
    return false;
}

bool close_mark(const Mark& mark,const Kids& rest){
    for(int m=0;m<(1<<rest.size());m++){
        Kids t={mark.id};
        for(int i=0;i<int(rest.size());i++)if(m>>i&1)t.push_back(rest[i]);
        if(loop(t)>=0)return true;
    }
    return false;
}

void test(){
    const auto rest=extras(collect({A,B}));
    const auto marks=branches(rest);

    // The ordinary A or the cut P suffices as an anchor in the two-contact case.
    Kids anchors=P[A];
    for(auto r:extras(P[B]))for(int c:P[L]){
        auto s=r;s.insert(s.begin(),c);
        retain(anchors,go(A,s,Branch,true));
    }
    vector<Virt> rights;
    for(int i:anchors)for(auto s:rest){
        s.insert(s.begin(),i);
        keep(rights,side(s));
    }
    // A common anchor a may be used at either x or y.
    struct Choice{int a;Virt with,without;};
    vector<Choice> common;
    for(int a:P[A])for(auto s:rest){
        auto y=side(s);
        s.insert(s.begin(),a);
        common.push_back({a,side(s),y});
    }
    cout<<"anchors "<<anchors.size()<<" rights "<<rights.size()
        <<" common "<<common.size()<<endl;

    long long contexts[2]{},pairs=0,tri=0,flips=0,hard=0;
    vector<Virt> passed;
    for(auto mark:marks)for(auto r:rest){
        if(close_mark(mark,r))continue;
        check(r.size()<=1);
        ++contexts[r.size()];
        r.push_back(mark.id);
        for(int a:anchors){
            ++pairs;
            auto x=r;x.insert(x.begin(),a);
            auto h=side(x);
            // Store only sides already proved by plain() alone.
            if(any_of(passed.begin(),passed.end(),[&](auto& p){return h.above(p);}))
                continue;
            bool all=true;
            for(auto& y:rights)if(!plain(h,y)){
                all=false;
                check(reroot(mark,x,y));
            }
            if(all)keep(passed,h);
        }

        auto h=side(r);
        tri+=common.size();
        if(all_of(rights.begin(),rights.end(),[&](auto& y){return plain(h,y);}))
            continue;
        ++hard;
        for(auto& [a,y,z]:common){
            if(plain(h,y)||reroot(mark,r,y))continue;
            ++flips;
            auto x=r;x.insert(x.begin(),a);
            check(plain(side(x),z)||reroot(mark,x,z));
        }
    }
    cout<<"contexts "<<contexts[0]<<" + "<<contexts[1]
        <<" two-contact sides "<<pairs<<" triangles "<<tri
        <<" expanded "<<hard<<" flipped "<<flips<<endl;
    cout<<"reroot at u "<<used[0]<<" D "<<used[1]<<" mixed "<<used[2]<<endl;
}

#ifndef CHECK_CONNECTED_PAIRS
int main(){
    induction();
    test();
}
#endif
