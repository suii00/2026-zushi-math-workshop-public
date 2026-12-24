# 第11巡の Open Math OS 検算記録

各分野の `questions.md` に出典と問い、`ledger.md` に判定の経過、`proof.md` に論証を収録した。判定は当時の記録で、後の撤回を含む。たとえばグラフ・幾何の項目15は[引用条件の読み違いで撤回](side-questions-graphs-geometry/checks/dct-retraction.md)された。

## 同梱した検算

リポジトリのルートから Python 3 と Bash で実行できる。外部サービスへの接続は不要。

```sh
python3 -E -B research-round-11/os-results/side-questions-number-theory/checks/2-recompute.py
bash research-round-11/os-results/side-questions-graphs-geometry/checks/reproduce.sh
```

- **数論**　11元体で強制される4閉路と、全頂点を通る閉路がないことを検算する。[保存した出力](side-questions-number-theory/checks/2-recompute.out)
- **グラフ・幾何**　10頂点16辺のグラフで85個の単純閉路と86本の非減少単純道を検算する。[保存した出力](side-questions-graphs-geometry/checks/verify_density_f10.log)

## クラウド上の記録

[当時の実行ログ](side-questions-graphs-geometry/checks/reproduction.log)には、同梱したグラフの検算に加えて、クラウドで実行した9本のスクリプトの結果がある。`reproduce.sh` は引数なしではこの9本をスキップする。当時のスクリプトを別途保管している場合のみ、`m1/` などを含む実行フォルダを第1引数に指定すると9本も実行できる。

当時のパスのうち、`.ultramath/` 以下の実行IDは、グラフ・幾何の調査を `graphs-geometry`、独立査読を `independent-review` と表記した。`m1` などは各実行内の担当番号を表す。`.ultramath/`、`work/`、`research/` はクラウド上のパスで、このディレクトリには含まれない。[ゲーム・語の報告](side-questions-games-words/proof.md)に登場する検算コードや Lean の再現用 ZIP も未収録。
