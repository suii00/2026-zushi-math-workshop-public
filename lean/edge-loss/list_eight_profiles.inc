            for (int n=1; n<=14; ++n) for (auto& [price,list]:groups[n]) {
                int off=0;
                for (auto& e:list) if (!(e.target & 1)) ++off;
                cout << n;
                for (int c:price) cout << ' ' << c;
                cout << ' ' << list.size() << ' ' << off << '\n';
            }
