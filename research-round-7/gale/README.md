# 問題02　第7巡　5,456行の三山判定をLeanで照合する

最大山31の表 `rowData31` で値が1の行は、その正の三山が必敗という印を持つ。第6巡では元表とビット列をPythonで全件照合した。Leanで5,456個の真偽値を添字順に組み直して配列を比較した試行は1,218秒で打ち切った。[第6巡の試行記録](../../research-round-6/gale/row-identity.log)・[原表の来歴](../../research-round-4/gale/os-round4.md)

今回はリストの先頭から「値が1」を1ビットずつ積み、整数にまとめる。`packed_lookup` はリスト長に関する帰納法で、元の添字の真偽が整数の該当ビットと一致することを示す。具体的な整数と保存済みビット列の一致をカーネルで一度計算し、`Gale.flags_match` を得た。結論はすべての自然数添字に及び、5,456以上では両方が偽になる。依存公理は `propext` と `Quot.sound`。[証明](PackedFlags.lean)・[公理出力](build.log)

リポジトリ直下で、Lean 4.35.0とビルド済みのmathlib v4.35.0を使う。第6巡の独立照合は正の整列三山5,456局面のうち必敗が171局面であることも確かめる。

```sh
python3 -B research-round-6/gale/check_flags.py
lake --dir /path/to/mathlib4-v4.35.0 env python3 -B "$PWD/research-round-9/gale/verify.py" --through 7
```

次はこの全添字の一致を、第6巡でビット列を使って検査したタイルに適用する。
