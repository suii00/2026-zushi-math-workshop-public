#pragma once
namespace {
// Bits 1,2 are the output points, adjacent to the input root and to
// the bare apex (bit 4). Reserve two moves if the apex is occupied.
struct Ring {
    int tab[S][S];
    Ring() {
        for (auto &row:tab) for (auto &v:row) v=missing;
        for (int i=0;i<W;++i) for (const auto &w:expand(words[i],8))
            for (int j=0;j<W;++j) record(i,w,j);
    }
    void record(int i,const string &w,int j) {
       vector<array<int,3>> todo{{0,0,7}};bool seen[9][5][8]={};
       while (!todo.empty()) {
          auto [a,b,s]=todo.back();todo.pop_back();
          if (seen[a][b][s]) continue;
          seen[a][b][s]=true;
          char x=w[a],y=words[j][b];
          if (!x&&!y&&(!(s&4)||!(s&3))) {
             int gain=5*(__builtin_popcount(s)-2*!!(s&4));
             for (int t=0;t<=!(s&3);t++) for (int k=!!(s&3);k<2;k++)
                tab[2*j+t][2*i+k]=max(tab[2*j+t][2*i+k],gain);
          }
          if (s==5||s==6) todo.push_back({a,b,s^7});
          if (x=='D'&&((s&3)==1||(s&3)==2))todo.push_back({a+1,b,s^3});
          for (int h:{1,2}) {
             if ((s&h)?x=='L':x=='U') todo.push_back({a+1,b,s^h});
             if ((s&h)?y=='D':y=='C') todo.push_back({a,b+1,s^h});
             if (!(s&h))continue;
             if ((s&4)?x=='C':x=='D') todo.push_back({a+1,b,s^h^4});
             if ((s&4)?y=='U':y=='L') todo.push_back({a,b+1,s^h^4});
             if ((y=='U'&&x=='D')||(y=='L'&&x=='C'))todo.push_back({a+1,b+1,s^h});
          }
       }
    }
    Profile operator()(const Profile &p) const {
        Profile q;
        q.t = 1;
        int shift = 3 + 5 * (p.t - 2);
        for (int a = 0; a < S; ++a)
            for (int i = 0; i < S; ++i)
                if (p.v[i] != missing && tab[a][i] != missing)
                    q.v[a] = max(q.v[a],p.v[i] + shift + tab[a][i]);
        for (int a = 0; a < N; ++a)
            for (int i = S; i < N; ++i) if (p.v[i] != missing) {
                auto [j,k] = slots[i-S];
                auto [b,c] = a < S ? pair(a,a) : slots[a-S];
                for (int pass = 0; pass < 2; ++pass) {
                    if (tab[b][j] != missing && tab[c][k] != missing) {
                        int v = p.v[i] + 2*shift + tab[b][j] + tab[c][k];
                        if (a < S) v = (v + (v > 0)) / 2;
                        q.v[a] = max(q.v[a],v);
                    }
                    swap(j,k);
                }
            }
        q.normalize();
        return q;
    }
};
} // namespace
namespace {
// v,w,a,p,t correspond to bits 1,2,4,8,16. The exposed points v,a
// will meet the parent. Only p is omitted from the benchmark.
Profile five_marks() {
    const int adj[5]={2|8,1|4|16,2,1|16,2|8};
    Profile z;
    z.t=1;
    for (int i=0;i<W;++i) {
        bool seen[5][32]={};
        vector<pair<int,int>> todo{{0,31}};
        while (!todo.empty()) {
            auto [k,s]=todo.back();
            todo.pop_back();
            if (seen[k][s]) continue;
            seen[k][s]=true;
            char x=words[i][k];
            bool stable=true;
            for (int b=1;b<=16;b*=2) {
                int q=adj[__builtin_ctz(b)];
                if ((s&b)&&(s&q)) stable=false;
                if (b&5) {
                    if ((s&b)?x=='D':x=='C') todo.emplace_back(k+1,s^b);
                    if (s&b) for (int a=1;a<=16;a*=2) if (q&a)
                        if ((s&a)?x=='U':x=='L') todo.emplace_back(k+1,s^a^b);
                }
                if (s&b) for (int a=1;a<=16;a*=2) if (a&s&q)
                    for (int c=1;c<=16;c*=2) if (c&q&~s)
                        todo.emplace_back(k,s^a^b^c);
            }
            if (!x&&stable) {
                int g=__builtin_popcount(s)-2*!!(s&8);
                for (int l=0;l<=!(s&5);++l)
                    z.v[2*i+l]=max(z.v[2*i+l],5+5*(g-3));
            }
        }
    }
    z.normalize();
    return z;
}
}
