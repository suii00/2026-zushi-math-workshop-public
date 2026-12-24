#include <iostream>
#include <utility>
#include <vector>
using namespace std;

// All labeled simple graphs of order at most 7. A matching cut is checked
// without a planarity assumption, making this a stronger finite test of 14C.
int main() {
  for (int n = 2; n <= 7; ++n) {
    vector<pair<int, int>> edges;
    for (int u = 0; u < n; ++u)
      for (int v = u + 1; v < n; ++v) edges.push_back({u, v});
    long long eligible = 0, failures = 0;
    for (unsigned long long graph = 1; graph < (1ULL << edges.size()); ++graph) {
      int adj[7] = {}, degree[7] = {};
      for (int k = 0; k < (int)edges.size(); ++k) if ((graph >> k) & 1) {
        auto [u, v] = edges[k];
        adj[u] |= 1 << v; adj[v] |= 1 << u;
        ++degree[u]; ++degree[v];
      }
      bool short_cycle = false;
      for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
        int common = __builtin_popcount((unsigned)(adj[u] & adj[v]));
        if ((adj[u] & (1 << v)) ? common > 0 : common >= 2)
          short_cycle = true;
      }
      if (short_cycle) continue;
      int reached = 1;
      for (int step = 0; step < n; ++step)
        for (int v = 0; v < n; ++v) if ((reached >> v) & 1) reached |= adj[v];
      if (reached != (1 << n) - 1) continue;
      bool adjacent_high = false;
      for (int k = 0; k < (int)edges.size(); ++k) if ((graph >> k) & 1) {
        auto [u, v] = edges[k];
        if (degree[u] >= 4 && degree[v] >= 4) adjacent_high = true;
      }
      if (adjacent_high) continue;
      ++eligible;
      bool matching_cut = false;
      // Fix vertex n-1 on the complement side to count each cut once.
      for (int side = 1; side < (1 << (n - 1)); ++side) {
        int crossing[7] = {}, count = 0;
        bool matching = true;
        for (int k = 0; k < (int)edges.size(); ++k) if ((graph >> k) & 1) {
          auto [u, v] = edges[k];
          if (((side >> u) & 1) != ((side >> v) & 1)) {
            ++count;
            if (++crossing[u] > 1 || ++crossing[v] > 1) {
              matching = false; break;
            }
          }
        }
        if (matching && count) { matching_cut = true; break; }
      }
      if (!matching_cut) {
        ++failures;
        cout << "counterexample n=" << n << " mask=" << graph << '\n';
      }
    }
    cout << "n=" << n << " eligible=" << eligible
         << " failures=" << failures << '\n';
  }
}
