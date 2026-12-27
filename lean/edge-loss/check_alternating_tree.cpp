// AlternatingTree.md. Unboundedly many branching levels, with arbitrary
// ordinary branches on the matched edges between consecutive levels.
#define CHECK_SEPARATED_SPOKES
#include "check_separated_spokes.cpp"

namespace alternating_tree {
using namespace separated_spokes;

struct Tree:Hub{
    // On an internal attachment we require just the full table.
    // If at least one child stays, the parent and that child permit
    // the temporary use of an occupied neighbour at the first vacancy.
    map<Kids,Table> cache[2];
    Table raw(int q,const Kids& g){
        if(g.size()==3)return go(q,g,Branch,true);
        auto& c=cache[q];
        if(!c.count(g))c.emplace(g,go(q,g,Branch,true));
        return c.at(g);
    }
    Table lift(int q,const Kids& g){
        int n=g.size();
        check(1<=n&&n<=3);
        auto out=raw(q,g);
        for(int mask=1;mask<(1<<n);mask++){
            Kids p,t;
            for(int i=0;i<n;i++)(mask>>i&1?p:t).push_back(g[i]);
            int d=loop(p);
            if(!t.empty())d=max(d,loop(cat(p,{spare})));
            if(d!=none)plus_table(out,raw(q,t),d);
        }
        for(int i:{0,W})for(int j=0;j<D;j++)
            out.cells[D*i+j]=out.cells[D*j+i]=none;
        for(int& x:out.cells)x=x<-cutoff?none:min(x,cap);
        return out;
    }

    // Pool the B children only for the purpose of closing extras.
    Kids together(const Kids& arms){
        Kids z;
        for(int i:cat(P[B],arms)){
            if(any_of(z.begin(),z.end(),[&](int j){return T[i].above(T[j]);}))
                continue;
            erase_if(z,[&](int j){return T[j].above(T[i]);});
            z.push_back(i);
        }
        return z;
    }
    set<Kids> seen[2];
    void step(int q,Kids& output,const Kids& required,const Lists& rest){
        for(int i:required)for(auto& t:rest){
            auto g=prepend(i,t);
            if(seen[q].insert(g).second)retain(output,lift(q,g));
        }
    }
    void run(){
        auto base=seeds();
        auto arms=full(base);
        Kids half;
        Lists loose;
        for(int round=1;;round++){
            auto old=arms;
            loose=residual(together(arms));
            step(A,half,arms,loose);
            step(B,arms,half,ordinary[B]);
            cout<<"round "<<round<<" arms "<<arms.size()<<" half "<<half.size()
                <<" inputs "<<seen[A].size()<<" "<<seen[B].size()<<endl;
            if(arms==old)break;
        }

        // The cut arm also needs its opening. Recompute the last two
        // vertices from the full representatives. Use the original joint
        // tables for an exceptional edge attached directly to the centre.
        Ends last;
        for(int i:arms)for(auto& t:loose)
            keep(last,endpoint(A,prepend(i,t)));
        auto first=unite(B,base,extend(B,last));
        auto blank=full(extend(B,bare));
        cout<<"last "<<last.size()<<" first "<<first.size()
            <<" blank "<<blank.size()<<endl;
        match(A,first,arms,arms,loose);
        match(A,first,arms,blank,loose);
        match(A,first,arms,{},loose);
        match(A,first,blank,{},loose);
    }
};
}

int main(){
    induction();
    alternating_tree::Tree t;
    t.run();
}
