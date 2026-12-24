# 問題02　Open Math OSの第4巡とMacでの照合

## 公開用ZIPと原本の記録

[公開用ZIP](gale-round4.zip) は404ファイル、3,814,439バイト。SHA-256 は `e1d31333139aa9191cf2519b8207895196b802a2624ca357889d233197f45675`。目録を除く403件のハッシュを `--audit-only` で検査できる。Lean ソース、行データ、証書、数値検算用の C++ は原本と同じ。ログの作業先は相対パスに省略し、展開後の配置とモジュールの依存順に合わせてビルド用スクリプトを調整した。

`external/m6/REPORT.md` のログ5件は ZIP に含まれないため、元のファイル名だけを記した。手元での検算は[数値検証の手順と結果](numerical-replay.md)を参照。

[原典PDF](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf)と[公開検算器](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/verify_gale_residuals.cpp)は同梱していない。出典サイトから取得した2点を展開先の `lean/problem02-gale-lower-bound/round4/source/` に保存すると、`round4/` で `shasum -a 256 -c source/SHA256SUMS` を実行して当時の版と照合できる。以下の検査と再ビルドには不要。

[原本の整合性検査](os-round4-audit.log)と当時のビルド・数値検算ログに記録したのは Open Math OS から回収した原本。405ファイル、3,962,816バイト、SHA-256 は `4eb53ba428a1c0333051c33d2d80627b038a6ad9103476b7e169a5d6e3f7357a`。当時、全405件の CRC、目録の404件のハッシュ、原典2点のハッシュを照合した。

## Leanの範囲

ZIP内の証明入口は `lean/problem02-gale-lower-bound/round4/RowAssembled15.lean`、OS側の解説と実測値は同じディレクトリの `REPORT.md` と `RowTiles15-build.log` にある。

**MacのLean 4.35.0と同版のMathlibで、原版のB=15最終定理まで再ビルドが完了した。** ZIP内の変更していないソースを空の作業先でビルドし、ゲーム規則、整列保存、行検査、256タイル、16行の再構成、最終定理の計279モジュールがすべて終了コード0だった。最終定理の依存公理は `propext, Classical.choice, Quot.sound` の3個。[279モジュールのローカル実行ログ](os-round4-build.log)・[再現スクリプト](rebuild_os_round4.py)

OSの最終定理 `Gale.rowData15_correct` は、各山が0〜15の**広義昇順四山3,876局面すべて**で、疎な行データが示す勝敗とゲームの合法手で定義した必敗性が一致することを証明する。正の三山を固定した680行の各データは、第四山の必敗高または三山だけの必敗を表す。OSでは上限7と11の全域、上限15の全256タイル、上限31のタイル $(0,0)$ を検証した。上限31の $(0,15)$ はメモリ不足で止まった。上限1023の証書をLeanの勝敗に結ぶ義務は残る。各タイルは勝敗表の一部であり、タイル数や局面数をDFAの状態数としては使っていない。[原典の下界・定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf#page=2)

Macでは行データ680個をZIPから直接読み取り、別実装で全合法手を調べた3,876局面と全件一致した。さらに、ローカルの最大山23のビットマスク証書を使って、同じ全3,876局面についてOSの行データをLeanで独立に証明した。定理 `Gale.OSComparison.independent_row15` はOSのB=15のタイル定理を一つも仮定せず、依存公理は `propext, Classical.choice, Quot.sound`。このローカル証書は75接頭辞の全2,775対を区別して75状態を証明するためにも使った。[行データの独立検査](check_os_small_rows.py)・[独立Lean証明](OSRowCrosscheck.lean)・[公理出力](os-round4-crosscheck.log)・[75状態の証明](clique/README.md)

## 最大山1023での数値検算

OSの独立した整列DPをMacで再コンパイルし、勝敗表を再生成した。行圧縮表を逆変換すると、元の614 MBのチェックポイントとバイト単位で一致した。178,956,800行を検査し、四つの正の山を持つ必敗局面は38,236,185個。圧縮表を直接読んで残余を厳密比較すると、幅1〜5の旧群1,118,480個に対し、指定した幅6の417,517個は旧群とも互いにも衝突しない。合計は **1,535,997**。幅6を1,599,992個に広げた計算は **2,718,472**。Macで出た各項目の整数値はOSの保存JSONと一致した。これらは外部計算であり、1,048,576を上回るLeanの状態数定理はまだない。[Macでの再実行ログ](os-round4-numerical.log)・[再現コード](replay_numerical.py)

## 再現

リポジトリ直下で実行する。最初の3コマンドで公開用ZIPと行データを確認できる。最後のコマンドでは Lean 4.35.0の `lean` と `lake` をPATHに置き、同版のMathlibの環境を指定する。ビルド用スクリプトはZIP内のB=15最終定理に必要なソースを一時ディレクトリに取り出し、公式依存以外の生成済みモジュールを使わずにビルドする。OSが上限31で失敗したタイルや上限1023の巨大なLean計算はこのコマンドの対象に含まない。

```sh
unzip -tq research-round-4/gale/gale-round4.zip
python3 -B research-round-4/gale/rebuild_os_round4.py --audit-only
python3 -B research-round-4/gale/check_os_small_rows.py
lake --dir /path/to/mathlib4-v4.35.0 env python3 -B research-round-4/gale/rebuild_os_round4.py --jobs 2
```

最後のコマンドに `--crosscheck-local` を加えると、ローカルのビットマスク証書とOSの表の独立照合も同じソースから再現する。
