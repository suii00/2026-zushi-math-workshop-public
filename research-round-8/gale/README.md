# 問題02　第8巡　元表を使ったタイル (0,15) の証明

広義昇順の四山 `(0,15,c,d)`、`15 ≤ c ≤ d ≤ 31` の153局面で、元の行表の判定値は合法手の再帰式を満たす。各非終局で「必敗」の印があることと、そのすべての合法手の行先が必勝の印を持つことが同値になる。元のゲーム定義では、正の山が一つ以下になると終局となる。[元の定義と証書](../../research-round-4/gale/os-round4.md)

`Gale.original_tile_0_15` は、第7巡の全添字の比較 `flags_match` と、第6巡の153局面に対する `tile_with_flag_ok` をつなぐ。これによって `validRowTile rowData31 31 0 15 = true` が元表のままで成立する。依存公理は `propext`、`Classical.choice`、`Quot.sound`。別の合法手DPで、このタイルの必敗は7局面だった。[Lean証明](OriginalTile.lean)・[公理出力](build.log)・[独立照合](../../research-round-9/gale/independent.log)

リポジトリ直下で、Lean 4.35.0とビルド済みのmathlib v4.35.0を使う。

```sh
lake --dir /path/to/mathlib4-v4.35.0 env python3 -B "$PWD/research-round-9/gale/verify.py" --through 8
```

このタイルは第1山が0なので、全行に対して「値が1か」を読めば足りた。正の四山に移るには、2以上の行値が指定する第4山の高さも読み出す必要がある。
