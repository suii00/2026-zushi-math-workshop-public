#pragma once

namespace {
// A path of 4--6 vertices. Two or three vertices are roots of
// independent one-root inputs. All other vertices are singletons.
// The two ends, taken together, are the output boundary.
struct Panel {
    int n,arity,ends;
    array<int,3> pos;
    array<int,6> owner;
    using Key=array<int,4>;
    vector<pair<Key,int>> rules;

    Panel(int length,int a,int b,int c=-1)
        :n(length),arity(c<0?2:3),ends(1|(1<<(length-1))),pos{a,b,c} {
        assert(4<=n&&n<=6);
        owner.fill(-1);
        for (int i=0;i<arity;i++) {
            assert(0<=pos[i]&&pos[i]<n&&owner[pos[i]]<0);
            owner[pos[i]]=i;
        }
        // Only one shape needs the D,C or C,D insertions. The same
        // expansion as for an ordinary bridge suffices up to length 4.
        bool loops=n==5&&a==1&&b==3&&c<0;
        array<set<string>,W> lang;
        for (int i=0;i<W;i++) lang[i]=loops?expand(words[i],4):set<string>{words[i]};
        map<Key,int> best;
        vector<int> seen(625*64);
        int stamp=0;
        for (int i=0;i<W;i++) for (int j=0;j<W;j++)
            for (int h=0;h<(arity==2?1:W);h++) for (int k=0;k<W;k++)
                for (auto &x:lang[i]) for (auto &y:lang[j])
                    record({i,j,h,k},{x,y,words[h],words[k]},best,seen,++stamp);
        rules.assign(best.begin(),best.end());
    }

    void record(Key index,const array<string,4> &w,map<Key,int> &best,
                vector<int> &seen,int stamp) const {
        // State = three input positions, output position, occupancy
        // of the singleton vertices. In arity two input 2 is empty.
        using State=array<int,5>;
        int full=(1<<n)-1;
        for (int i=0;i<arity;i++) full^=1<<pos[i];
        vector<State> work{{0,0,0,0,full}};
        while (!work.empty()) {
            auto z=work.back();
            work.pop_back();
            int s=z[4],id=0;
            array<char,4> next;
            for (int i=0;i<4;i++) {
                id=5*id+z[i];
                next[i]=w[i][z[i]];
            }
            auto &hit=seen[64*id+s];
            if (hit==stamp) continue;
            hit=stamp;
            char out=next[3];
            if (!next[0]&&!next[1]&&!next[2]&&!out) for (int m=0;m<(1<<arity);m++) {
                int t=s;
                Key key{};
                for (int i=0;i<arity;i++) {
                    int empty=m>>i&1;
                    key[i]=2*index[i]+empty;
                    if (!empty) t|=1<<pos[i];
                }
                if (t&(t>>1)) continue;
                for (int e=0;e<=!(t&ends);e++) {
                    key[3]=2*index[3]+e;
                    auto &v=best[key];
                    v=max(v,5*__builtin_popcount(s));
                }
            }
            // A jump along the path, or an outside letter. At each
            // input root use D for removing a peg and C for filling.
            auto move=[&](int fill,int clear,int external) {
                State v=z;
                for (int i=0;i<arity;i++) {
                    int bit=1<<pos[i];
                    if (!((fill|clear)&bit)) continue;
                    if (next[i]!=(fill&bit?'C':'D')) return;
                    ++v[i];
                    fill&=~bit;
                    clear&=~bit;
                }
                if ((s&fill)||(s&clear)!=clear) return;
                v[3]+=external;
                v[4]^=fill|clear;
                work.push_back(v);
            };
            for (int h=0;h+2<n;h++) {
                move(1<<h,6<<h,0);
                move(4<<h,3<<h,0);
            }
            // Cross from a root's internal neighbor to the path or back.
            for (int i=0;i<arity;i++) {
                if (next[i]!='L'&&next[i]!='U') continue;
                for (int d:{pos[i]-1,pos[i]+1}) if (0<=d&&d<n) {
                    State v=z;
                    ++v[i];
                    int j=owner[d];
                    if (j>=0) {
                        if (next[j]!=(next[i]=='L'?'D':'C')) continue;
                        ++v[j];
                    } else {
                        if (bool(s&(1<<d))!=(next[i]=='L')) continue;
                        v[4]^=1<<d;
                    }
                    work.push_back(v);
                }
            }
            for (int h:{0,n-1}) {
                int i=owner[h],d=h? n-2:1;
                if (i>=0&&out&&next[i]==out) {
                    State v=z;
                    ++v[i];
                    ++v[3];
                    work.push_back(v);
                }
                if (out=='C') move(1<<h,0,1);
                if (out=='D') move(0,1<<h,1);
                if (out=='U') move(0,(1<<h)|(1<<d),1);
                if (out=='L') move(1<<d,1<<h,1);
            }
        }
    }

    Profile use(const Profile &a,const Profile &b,const Profile *c=nullptr) const {
        assert((arity==3)==(c!=nullptr));
        array<const Profile *,3> q{&a,&b,c};
        int val=0,low=0;
        for (int t=0;t<(1<<n);t++) if (!(t&(t>>1))) {
            int score=__builtin_popcount(t);
            for (int i=0;i<arity;i++) if (t&(1<<pos[i])) score-=1-q[i]->t;
            val=max(val,score);
            if (!(t&ends)) low=max(low,score);
        }
        for (int i=0;i<arity;i++) val-=q[i]->t,low-=q[i]->t;
        int shift=n-arity-5*val;
        Profile r;
        r.t=val>low;
        for (auto &[key,bonus]:rules) {
            int x=shift+bonus;
            bool ok=true;
            for (int i=0;i<arity;i++) {
                int v=q[i]->v[key[i]];
                if (v==missing) ok=false;
                x+=v;
            }
            if (ok) r.v[key[3]]=max(r.v[key[3]],x);
        }
        r.normalize();
        return r;
    }
};
}
