# 問題02の5状態下界をOpen Math OSで再ビルド

## 公開短報の定理2との照合

2026年11月26日、下記の問題02の既存チャットで、公式カタログの `lean-statement-audit` を選んだ。依頼の先頭行に `/skill lean-statement-audit` を置くと、入力欄に「Lean Statement and Proof Review」、送信後の履歴に「Load skill lean-statement-audit」が表示された。今回は原典との対応を調べ、証明の状態は前回のビルドログを参照した。

短報p.2の定理2と分割版の `Gale.five_states`（128–129行）はともに、正の広義昇順の四山を下位桁から同時に読み、最高列に少なくとも一つの1がある入力を扱う。`Correct M` はすべての正規入力での正答を要求し、結論の `Fintype.card M.State` は機械の全状態を数える。短報pp.2–3の公表下界は **1,048,576**。今回照合した形式定理が証明している下界は **5**。[原典の定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf#page=2)・[正規入力と正答の定義](../../../research-round-1/02-audit/open-math-os/GaleLowerBound.lean)・[定理の型と公理を出力したログ](kernel-build.log)

## ビルドの記録

2026年11月26日、Open Math OS の問題02のチャットに分割証明を渡した。

Open Math OSのLinux・Lean 4.35.0・Mathlib環境で、元の一般理論 `GaleLowerBound.lean`、続いて `GaleFiveKernel.lean` を新しい出力先 `.build-kernel` にビルドした。ともに終了コード0。既存チャットのCloudから、コマンド・入力ソースのハッシュ・定理の型・依存公理を含むログを回収した。[実行ログ](kernel-build.log)

| 検証した定理 | 主張 | ビルドで確認した依存公理 |
|---|---|---|
| `Gale.certificate_valid` | 0〜11の全四山20,736局面について証書が勝敗再帰に従う | `propext` |
| `Gale.five_states` | 正の広義昇順四山の全正規入力で正しい任意の有限状態機械に、5状態以上が必要 | `propext, Classical.choice, Quot.sound` |

分割版は元の `GaleFive.lean` の表検証1か所を、第一山を固定した12個のカーネル証明とその結合に置き換えたもの。元のソース2本とローカルで合成した分割版のSHA-256を、ログの3件とそれぞれ照合した。分割版は `139961eaffc6e8b4585a01133f4dc5a4b9354f53d835080e42f3ce5a48716de0` で一致した。前回 `native_decide` が導入していたネイティブ計算を信頼する公理は、今回の最終定理の依存公理から消えた。[元の5状態定理](../../../research-round-1/02-audit/open-math-os/GaleFive.lean)・[分割証明](../FiveRows.lean.inc)・[元のビルドログ](../../../research-round-1/02-audit/open-math-os/build.log)

Open Math OSは、ビルドと公理出力の確認に `lean-workflow`、対象・仮定・量化の照合に `lean-statement-audit` を使用した。大規模な1,535,997状態の候補には別の証書が必要になる。[lean-workflow](https://skills.openmathmodel.org/_versions/lean-workflow/3e8c48908208af56662820435b9bde26237c5bcf6ffa2f6566093adeb42b5ae0/SKILL.md)・[lean-statement-audit](https://skills.openmathmodel.org/_versions/lean-statement-audit/de2a8d37a057207d90d3cf0a0b7b70084a802c8e3e166c2d3539dcd773a62b33/SKILL.md)・[ローカルでの再現スクリプト](../verify_five.py)
