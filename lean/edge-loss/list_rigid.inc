#ifdef LIST_EXCHANGES
    auto emit = [&](auto&& self, int v) -> void {
        cerr << '(';
        for (int u = v+1; u < n; ++u)
            if (d.g[v] & bit(u)) self(self,u);
        cerr << ')';
    };
    emit(emit,0);
    cerr << ' ';
    for (int u = 0; u < n; ++u) cerr << ((m>>u)&1);
    cerr << ' ' << pc(d.g[0]) << '\n';
#endif
