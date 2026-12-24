# 問題04　パス付き三山Nimの判定に137,116状態以上が必要

公開短報付録A定理2の **14,172 → 137,116（+122,944）**。リポジトリ第2巡の **107,644 → 137,116（+29,472）**。固定順の三山を上位桁から同期して読む任意の有限DFAへの下界を、ゲームの合法手からLeanで証明した。[原文との1ページ照合](large-handoff.pdf)・[本文と証拠へのリンク](large-handoff.md)・[最終定理](LargeBound.lean)・[公開定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)

第2巡の73語による署名を基準にし、3列の共通語でも区別できる部分を数えた。全部で137,116代表、そのうち33,833代表については長さ3の512語も使う。検証はローカルのmacOS arm64、Lean 4.35.0とMathlib v4.35.0（`56a005855ea17e0b0958f73ec801ae140b0a1679`）、公式カタログの `lean-workflow` で実施した。2山の表は1024×1024、パスの有無で計2,097,152セル。勝敗の全256モジュール・署名の全536モジュール・最終定理がすべて終了0。初めの表の生成から最終監査までの実測は75分44秒で、途中の分割方法の変更と並列ジョブの待機時間を含む。[全件のビルドログ](large-kernel-build.log)

整列三山の別計算と27,331,964判定が一致した。別セッションのSolは第三の合法手DPで署名の分割を独立再現し、以前の結果から3行で出せる範囲も点検した。最小状態数と、有限DFAの存在は残る。[全代表の独立検算](large-independent.log)・[Solの最終定理の再検査](sol-final.md)・[Solの3行査読](sol-refinement.md)・[検索語、原典、後続文献](large-sources.md)

## 証書と再現コマンド

実際に使用した894個の生成Leanソース、一般証明、最終定理、決定的な生成器、全実行ログを一つのZIPに収めた。SHA-256は `174586139067c186c2de6ee55dedc63ec2d38baf25fd608102a474330ad27f48`。アーカイブ内の `SOURCE-SHA256.txt` は各ファイルのハッシュを含む。[証書ZIP](pass-nim-137116-certificate.zip)・[ZIPの完全性検査](large-archive-check.log)

公開版では ZIP 内の解説4件にあるリンク18か所を公開リポジトリの初版に向け直し、目録を更新した。証明と計算データは同一。ログ中の ZIP のハッシュは修正前のもの。展開後の `pass-nim-137116/` で `shasum -a 256 -c SOURCE-SHA256.txt` を実行すると、目録以外の916ファイルを照合できる。

ビルド済みのMathlib v4.35.0のチェックアウトで、`CERT` を解凍した `pass-nim-137116` フォルダの絶対パスにして実行する。

```sh
lake env python3 -B "$CERT/verify_large.py" /tmp/pass-proof-137116 --jobs 3 --certificate-directory "$CERT/generated"
```

リポジトリからは、`WORKSHOP` をリポジトリの絶対パスにして実行する。勝敗表と代表を再生成する版は、全モジュールで小区間に分けて同じ命題を検査する。中断後は同じ作業ディレクトリを渡し、入力と出力のハッシュが一致する完了済みモジュールを再利用できる。

```sh
lake env python3 -B "$WORKSHOP/research-round-4/pass/verify_large.py" /tmp/pass-proof-137116 --jobs 3
python3 -B "$WORKSHOP/research-round-4/pass/verify_large_profiles.py"
```

## 先に検証した14,286状態

公開短報の付録A定理2と同じゲーム・入力言語について、必敗性の判定に14,286状態以上が必要なことを、ローカルのLean 4.35.0とMathlib v4.35.0で証明した。公式カタログの `lean-workflow` を使用した。[1ページの照合表](handoff.pdf)・[本文とリンク](handoff.md)・[公開定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)

### 14,286状態の証明と再現

1. `Losing` は通常手とパスをそのまま再帰に書いた述語。2山の行・列に記録された必敗補完の集合に、パス先の必敗も加える。その集合の最小欠番が唯一の必敗補完であることを、合法手に関する整礎帰納で示した。原点ではパスが禁止される。通常Nimの表に使うXOR値もカーネルが同じ局所再帰で検証する。[ゲームと健全性](PassGame.lean)・[行への分割](PassCertificate.lean)
2. 実入力を各桁3ビットのリストで表し、上位桁から復号する。任意の正の幅で先頭の零列を許す。7桁の代表に0・1・2列をつなぐと両方の先頭の山の値は332未満。署名が異なれば同じDFA状態に到達できない。[実入力と署名](PassWords.lean)
3. 代表の各署名が実際の勝敗に一致することと、署名を整数として並べた列が隣同士で厳密に増えることを検査する。不等式を推移させた単射から状態数を得る。[順位の検査](PassRanking.lean)・[最終定理](PassBound.lean)

ビルド済みのMathlib v4.35.0の環境で次を実行する。 `WORKSHOP` はこのリポジトリの絶対パス。 `verify.py` は一時ディレクトリを作り、証書を決定的に生成して、すべてのLeanモジュールを最初からコンパイルする。証書生成器は定理の仮定に含まれない。公理・コンパイル実績は[保存ログ](kernel-build.log)にある。

```sh
lake env python3 -B "$WORKSHOP/research-round-4/pass/verify.py" --jobs 3
python3 -B "$WORKSHOP/research-round-4/pass/verify_profiles.py"
python3 -B "$WORKSHOP/research-round-4/pass/refine_profiles.py"
```

独立検算は座標を整列して勝敗を計算する前巡の実装を用いた。14,286本の証書で使う全1,042,878判定が一致し、3バイトの接頭辞番号・10バイトの署名のリトルエンディアン連結列のSHA-256は `a1f5c93d2c9e4b2eb2abc26c71d7243849d66582e751a8486401ac6aaa57dd34`。[検算コード](verify_profiles.py)・[ログ](independent-check.log)

## 137,116を見つけた計算

第2巡に得た107,644種類は、上位8桁で各山0〜255を使い、空語・1列・2列の73通りの続きで区別した。今回はそのうち各山が128未満の接頭辞について、3列の続き512通りも追加した。大きいほうの接頭辞に3列をつなぐ必要はない。旧署名が異なれば元の73語で区別できる。同じ旧署名の中から小さい接頭辞だけを選び、新しい512ビットが異なる代表をすべて残す。この小さい群が空なら、旧群の代表を一つ残す。

4,361個の旧署名が分割され、29,472個を追加できた。**107,644 + 29,472 = 137,116**。全零の署名は上位8桁 $(0,0,127)$ に対して両実装で確認した。二変数mexと整列三山からの独立列挙で、個数と各群の署名集合が完全に一致した。この数値探索の後に、上記の137,116の最終定理を検証した。[計算コード](refine_profiles.py)・[実行結果](refinements.log)
