# 問題02　第9巡　正の四山で元表の合法手再帰を検証する

第4巡の最大山31の行表は、正の三山を固定したとき、0が箱内の必敗高なし、1が三山だけで必敗、`d+2` が第4山の高さ `d` で必敗を表す。`Gale.lookup_code` は5,456行すべてを6ビットずつ詰めた整数から、任意の自然数添字について元の行値を正確に取り出せることを証明する。範囲外の添字では0を返す。各桁が64未満であることと、生成した整数が元表と等しいことをLeanカーネルで検査した。[桁の読出し補題](PackedRows.lean)・[具体的な照合](PositiveTile.lean)・[元表](../../research-round-4/gale/os-round4.md)

この読み出しを元の合法手再帰に適用し、以下の二つのタイルをLeanで証明した。`(a,b)` は第1・第2山を表し、残りは `b ≤ c ≤ d ≤ 31` を満たす。表中の必敗数は、行表を使わずに全合法手から求めた独立計算の値である。

| 固定した山 | 局面数 | 必敗数 | 証明 |
|---|---:|---:|---|
| (15,15) | 153 | 17 | [Gale.positive_tile_15](InteriorTile.lean) |
| (30,30) | 3 | 2 | [Gale.positive_tile_30](PositiveTile.lean) |

両定理の結論は、それぞれのタイル上で元表が終局・合法手の局所再帰を満たすという等式である。依存公理は `propext`、`Classical.choice`、`Quot.sound`。最大山31の箱全体について元表と必敗性の同値をLeanで得るには、残るタイルに対する再帰検証と、その合成が必要になる。今回の二つのタイルでは先頭の二山が等しい。相異なる四山がすべて3以上の場合の一般分類は引き続き公開問題である。[公理出力](build.log)・[公開問題 A8](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=9)

## 独立計算と再現

Pythonの別実装は、各山を一つ選んで小さくし、再び昇順にした局面に移る。遷移先は辞書式順序で必ず小さいため、昇順で一度ずつ勝敗を計算できる。最大山31の52,360局面すべてで、その結果と5,456行を復号した値が一致した。先頭三山の順位には二項係数を使い、6ビット整数を経由せずに元のZIPから各行を読み取った。[照合コード](check_rows.py)・[照合結果](independent.log)

リポジトリ直下で、Lean 4.35.0とビルド済みのmathlib v4.35.0を使う。最後のコマンドは第4巡の公開用ZIPのSHA-256を検査し、空の一時ディレクトリでゲーム規則・元表から第9巡の最終定理まで全15モジュールを再構築する。[検証スクリプト](verify.py)・[新規作業先からの全15モジュール再ビルド](clean-build.log)

ログ先頭の SHA-256 は当時の原本の値。公開用 ZIP では出典の PDF・コードを除き、作業環境の識別子を伏せた。検証に使う Lean ソースと行データは同一である。[公開用 ZIP の変更点](../../research-round-4/gale/os-round4.md)

```sh
python3 -B research-round-9/gale/make_codes.py | cmp - research-round-9/gale/Codes31.lean
python3 -B research-round-9/gale/check_rows.py
lake --dir /path/to/mathlib4-v4.35.0 env python3 -B "$PWD/research-round-9/gale/verify.py"
```
