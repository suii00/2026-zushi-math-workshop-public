        // Only trees that need an exchange or an exceptional argument.
        cerr << k << ' ' << code << ' ';
        for (int v=0; v<d.n; ++v) cerr << bool(m & bit(v));
        cerr << '\n';
