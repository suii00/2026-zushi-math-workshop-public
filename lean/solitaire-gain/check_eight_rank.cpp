// Reuse the seven-hole rank computation and search through order 17.
#define SQUARE_BOUND_LIBRARY
#include "check_seven_eight.cpp"
#include "check_seven_rank.cpp"

int main(){
    Complete c(8);
    Bound<8> b;
    b.run([&c](const Graph& g,int n){
        ++c.seeds[n];
        c.g=g;
        c.close(n,Graph{});
    });
    cout<<"checks "<<c.checks<<" shortcuts "<<c.shortcuts<<" hits "<<c.hits<<endl;
    for(int i=12;i<=17;i++)
        cout<<"order "<<i<<" seeds "<<c.seeds[i]<<" open "<<c.open[i]<<endl;
}
