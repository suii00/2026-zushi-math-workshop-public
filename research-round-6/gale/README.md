# 問題02　最大山31のタイル (0,15)

対象は広義昇順の4山 `(0,15,c,d)` で、`15 ≤ c ≤ d ≤ 31` を満たす153局面。第4巡のOpen Math OS証書にある合法手 `sortedMoves` と行番号 `tripleRank` を用いた。[第4巡の証書と検証範囲](../../research-round-4/gale/os-round4.md)

## 計算で確認した範囲

`python3 research-round-6/gale/check_flags.py` は第4巡の公開用ZIPのSHA-256と、全5,456行で「行の値が1」となるビットを確認する。各正の三山を独立の再帰で解き、必敗は171局面だった。全件で `(x-1) XOR (y-1) XOR (z-1) = 0` とも一致した。指定タイルの153局面のうち必敗は7局面。この計算の範囲は最大山31まで。[検査コード](check_flags.py)・[出力](flags-check.log)

## Leanで確認した範囲

- 元の `RowClassifier rowData31` を使い、最初の局面 `(0,15,15,15)` の勝敗と後続局面の再帰が一致することをカーネルで検査した。[Cell31.lean](Cell31.lean)
- `tile_of_flag` は、各行の「値が1」の判定が一致すれば、ビットによる検査と元のタイル検査の結果が一致することを示す。[FastTile.lean](FastTile.lean)
- `tile_with_flag_ok` は保存したビットを使い、153局面すべての合法手再帰をカーネルで検査した。最終宣言の依存公理は `propext`、`Classical.choice`、`Quot.sound`。[ビット表示](Flags31.lean)・[定理](FastTileCheck.lean)

Lean 4.35.0と同版のmathlibをビルドした環境で、リポジトリ直下から `lake --dir /path/to/mathlib4 env python3 "$PWD/research-round-6/gale/verify_lean.py"` を実行する。スクリプトが保存ZIPから元の定義を展開し、作業用ディレクトリでコンパイルする。[再現スクリプト](verify_lean.py)・[ビルドログ](lean-check.log)

元の表とビットの全要素の一致をLeanだけで確かめる追加試行は、実測1,218.19秒で時間枠に達し、終了した。元表に関するタイル全体の結論は、この一段にPythonの全件照合を使っている。次に形式化する際は、5,456行を分割して一致を証明する。同じコマンドに `--try-row-identity` を付けると今回の一括試行を再現できる。[追加検査の文](RowFlags31.lean)・[実測記録](row-identity.log)
