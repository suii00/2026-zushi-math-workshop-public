#pragma once

namespace {
// A bare path of length n-1, with an incoming profile at vertex 2
// (bit 4). Both endpoints are on the output boundary.
struct Strip {
    int n;
    int tab[S][S];

    explicit Strip(int length):n(length) {
        for (auto &row:tab) for (auto &x:row) x=missing;
        for (int i=0;i<W;i++) for (auto &word:expand(words[i],8))
            for (int j=0;j<W;j++) record(i,word,j);
    }

    void record(int i,const string &word,int j) {
        int full=(1<<n)-1,end=1<<(n-1),v=4;
        bool seen[9][5][32]={};
        vector<array<int,3>> todo{{0,0,full}};
        while (!todo.empty()) {
            auto [p,q,s]=todo.back();
            todo.pop_back();
            if (seen[p][q][s]) continue;
            seen[p][q][s]=true;
            char a=word[p],b=words[j][q];
            if (!a&&!b&&!(s&(s>>1)))
                for (int f=!!(s&v);f<2;f++) for (int l=0;l<=!(s&(end|1));l++) {
                    auto &t=tab[2*j+l][2*i+f];
                    t=max(t,5*__builtin_popcount(s));
                }
            for (int t=1;t*4<=end;t*=2)
                if (((s/t)&7)==3||((s/t)&7)==6) todo.push_back({p,q,s^(7*t)});
            if (((s&v)&&a=='L')||(!(s&v)&&a=='U')) todo.push_back({p+1,q,s^v});
            for (int t:{2,8}) if (t<=end&&(s&v)&&(((s&t)&&a=='C')||(!(s&t)&&a=='D')))
                todo.push_back({p+1,q,s^v^t});
            for (int e:{1,end}) {
                if (((s&e)&&b=='D')||(!(s&e)&&b=='C')) todo.push_back({p,q+1,s^e});
                int g=e==1?2:e/2;
                if ((s&e)&&(((s&g)&&b=='U')||(!(s&g)&&b=='L'))) todo.push_back({p,q+1,s^e^g});
                if (e==v&&(s&e)&&((a=='D'&&b=='U')||(a=='C'&&b=='L')))
                    todo.push_back({p+1,q+1,s^e});
            }
        }
    }

    Profile operator()(const Profile &p) const {
        Profile t;
        t.t=n==4;
        int bonus=n-5*(n/2);
        for (int i=0;i<S;i++) for (int j=0;j<S;j++)
            if (p.v[j]!=missing&&tab[i][j]!=missing)
                t.v[i]=max(t.v[i],p.v[j]+bonus+tab[i][j]);
        for (int i=0;i<N;i++) for (int j=S;j<N;j++) if (p.v[j]!=missing) {
            auto [x,y]=i<S?pair{i,i}:slots[i-S];
            auto [a,b]=slots[j-S];
            for (int k=0;k<2;k++) {
                if (tab[x][a]!=missing&&tab[y][b]!=missing) {
                    int z=p.v[j]+2*bonus+tab[x][a]+tab[y][b];
                    if (i<S) z=(z+(z>0))/2;
                    t.v[i]=max(t.v[i],z);
                }
                swap(a,b);
            }
        }
        t.normalize();
        return t;
    }
};
} // namespace
