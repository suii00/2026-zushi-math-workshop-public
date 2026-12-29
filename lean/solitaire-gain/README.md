# 問題13　辺を一本消して増えるのは高々二駒

**[駒を動かして証明をたどる（日本語の HTML 教材）](../../output/html/solitaire-gain-ja.html)**　ファイルを保存し、JavaScript の動くブラウザで開く。最初は「1手目を動かす」から進み、次に「自由に試す」で初期穴を変えられる。第4章では実際に一駒に戻せる例と、どの手順でも戻せない例を比べる。第6章の選択問題と記述練習は自己確認用。記述内容は外部に送らず、ページを閉じたり再読み込みしたりすると消える。

[REGS 2013 の Question 3](https://dwest.web.illinois.edu/regs/foolsol.html) は Fool’s Solitaire の最大終局駒数が辺の削除でどれだけ変わるかを問う。ここでは削除の前後で連結な有限単純無向グラフに限り、**増える向き**を扱う。[問題13](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)の半分予想は同じリストの Problem 2 に当たる。

## 一辺の削除

頂点数 $n\ge 2$、$e\in E(G)$、$H=G-e$ が連結なら
$$
F(H)\le F(G)+2.
$$
[規則](SolitaireGain/Rules.lean)では初期穴を一つ選び、ほかの全頂点に駒を置く。連続する二辺 $ab,bc$ で $a,b$ に駒があり $c$ が空なら、二駒を取り $c$ に一駒を置く。$ac$ が辺でもよい。初めから手がなければ零手で終わる。$F$ は初期穴と手順を通じた**合法手が尽きたとき**の最大駒数で、両盤で独立に最大化する。

1. [終局の独立性](SolitaireGain/Game.lean)　連結な盤で隣り合う二駒があれば、そこから空点への道に沿って最初の空点へ跳べる。
2. [修復補題](SolitaireGain/Repair.lean)　各駒に空いた隣点があり、駒どうしを結ぶ辺が全て集合 $Z$ に触れるとする。$Z$ 上の一駒から跳び、着地点にまだ隣駒があればその駒から跳び返す。この一手か二手で $Z$ から一点を外しても二条件を保てる。従って終局までに失うのは高々 $2|Z|$ 駒である。
3. [比較と一辺の場合](SolitaireGain/Gain.lean)　連結全域部分グラフ $H$ での手順を $G$ で再生する。終局の各駒には $H$ で空いた隣点があり、残った駒どうしを結ぶ辺は全て追加辺である。追加辺を覆う任意の $Z$ で修復できる。一辺なら片端だけで足りる。

## 取り出しを任意の順に行う

[第31巡の二流入定理](../../research-round-31/exchange/Entries.md)では、任意の有限容量と始点・終点で、全ての手を指定回数ちょうど使える条件を得た。[予備の一枠](../../research-round-31/exchange/Shared.md)と[複数の末尾指定](../../research-round-31/cycles/Last.md)にも拡張。[移し替え](../../research-round-31/extreme/Lean.md)と[二流入判定の一部](../../research-round-31/exchange/Necessity.md)はこのプロジェクトのツールチェーンで個別に検証している。

[取り出し順の定理](RemovalSwap.md)の[Lean 証明](SolitaireGain/RemovalSwap.lean)では、任意の一出力の手に対して二回の取り出しを交換し、手の多重集合も終点も変えずに指定した順へ移す。既存の `Jump` への対応と `DU` と `UD` の同値までを含む。[四角形への適用](SharedSquare.md#5四角形の上界の形式化)も[Lean で検証](SolitaireGain/Square.lean)した。四辺の削除で四頂点が分かれるときは同じ初期穴で終局の駒を高々一つ除けばよい。特に連結で辺数と点数が等しければ、四角形上の一辺の削除による増加は高々一駒。

[一周する手順の必要十分条件](Balanced.md)は入力と出力が各点で釣り合うことから始めます。容量一で開始点を選べる場合は[Lean でも検証](SolitaireGain/Balanced.lean)しました。任意の有限容量で、指定した開始配置からの可否と全ての点での最小変動幅が分かります。

[通常手に必要な条件](ExchangeCriterion.md)も分かりました。出力が一つ以上のラベルでは、取り出し二回の間に通常手を一回だけ行って空になる場合を全て調べれば、任意長の交換性が決まります。出力のない条件付きの手を併用できる範囲と、途中で同時に空になった集合を順に保つ方法も示しました。

## 九点で四駒から六駒へ

[等号例](SolitaireGain/Nine.lean)では道 $0,1,2,3,4$ の 0 に葉 $5,6,7$ を、1 に葉 8 を付けて木 $H$ とし、辺 $e=56$ を足して $G$ とする。

* **削除後**　4 を空け、$(2,3,4)$、$(0,1,2)$ と跳ぶ。残る $\{2,4,5,6,7,8\}$ は独立なので $6\le F(H)$。
* **削除前**　独立な配置なら互いに素な四辺 $07,18,23,56$ のそれぞれに少なくとも一つ穴が要る。五駒以上を残すには各辺にちょうど一つずつで、候補は $2^4=16$ 通り。独立なものは $\{2,4,5,7,8\}$ と $\{2,4,6,7,8\}$ だけである。

これら二局面から合法手を逆向きにたどる。五駒が二局面、六駒が十局面、七駒が五局面の計十七局面を `excluded` に列挙した。Lean で上の候補の検査と、列挙した各局面に跳んでくる全ての直前の局面も表にあることを検証した。もし五駒以上の終局に到達できたら、手順の長さに関する帰納法で初期配置も表に入る。しかしどの初期穴でも八駒から始まる。従って $F(G)\le4$。

一般上界を挟むと

$$
6\le F(H)\le F(G)+2\le 6.
$$

これで二駒の上界が最良と分かる。[九点以上の各点数での達成と八点以下の検査](../edge-loss/Reverse.md)はそれぞれ手証明と C++ による。ここでの Lean 証明は点数ごとの分類や、九点が最小であることを含まない。

## 先行研究と公開データ

[12月28日の再調査](literature/recheck/report.md)に、公開補題から上界を導く方法、九点への縮約、[独立数と最大残数の差の検算](check_gain_gap.py)を記した。短報と同じ一般定理の初出は未確定である。

[調査報告](literature/report.md)と[図の番号を切り替えられる HTML](literature/report.html)で、既知の二手、削除後の木の公式、九〜十四点での Harish の数値を照合した。報告の付録 B に [Python の照合](check_atlas.py)と [C++ の独立計算](replay_atlas.cpp)の入力、実行手順、集計を記す。単閉路グラフ上の検査は一般上界の証明とは別である。

## 追試

### HTML の盤と手順

教材に埋め込んだモデルを[検査する](check_lesson.mjs)。教材の画面で選べる九〜十三点に十四点と十五点を加え、初期穴ごとの探索、到達局面数と終局数、四駒からの逆向きの全分岐、図の手順を確認する。Node.js 22 と Python 3.12 の標準機能だけを使う。リポジトリ直下で次を実行する。

~~~sh
node lean/solitaire-gain/check_lesson.mjs
python3.12 -B lean/solitaire-gain/check_example.py
~~~

両方で[同じ七行](hexagon/README.md#数学的な点検と追試)が出る。九点で全初期穴の到達局面を合わせて重複を除くと、辺ありで260局面、辺なしで182局面。四駒開始の初手は7通り、直後の異なる配置は6通り。有限検査が扱うのは掲載した盤だけで、全ての点数に対する証明は[英語の短報](../../output/pdf/solitaire-gain.pdf)の第2節にある。

### Lean の証明

[元の証明](../edge-loss/Reverse.md)の第1節に対応する。Lean 4.37.0-rc1 の [Game](../edge-loss/EdgeLoss/Game.lean)、[Terminal](../edge-loss/EdgeLoss/Terminal.lean)、[Ready](../edge-loss/EdgeLoss/Ready.lean)、[TargetRepair](../edge-loss/EdgeLoss/TargetRepair.lean) から必要な宣言を移し、一辺削除を `SimpleGraph.deleteEdges` で明示した。非同型数や密度の定義は使わない。

[Prove2Me の環境](https://github.com/prove2me/prove2me_workspace/blob/main/references/prove.md)に合わせて Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`、`autoImplicit = false` を指定した。リポジトリ直下から次を実行する。初回は依存物の取得が必要になる。

~~~sh
cd lean/solitaire-gain
lake exe cache get
lake --fail-level=warning build
lake env lean SolitaireGain.lean
lake env leanchecker --verbose SolitaireGain
~~~

[入口](SolitaireGain.lean)で表示する十六定理の依存公理は各々 `[propext, Classical.choice, Quot.sound]`。最後の再生では入口を含む十モジュールが表示され、終了コードは 0 となる。これはローカルでの検証である。AI を使って移植・証明・検算した。人による専門査読と新規性の確認は残っている。

## Prove2Me 形式での追試

[英語の説明と証明](Mission.md)では、規則・修復条件・九点の例を定義三組に分けた。終局の独立性と修復補題が別々に証明でき、両者を連結全域部分グラフの比較に使う。その先の二つの目標は一辺の上界と九点での達成である。

上のビルド後に、このディレクトリで [Prove2Me の抽出用スクリプト](https://github.com/prove2me/prove2me_workspace/tree/af64a40be3f3c4a7437e512028e4b1b14be7b5eb/scripts)を使うと、命題と解答を分けた場合の型を再検査できる。Python 3.12 の標準ライブラリを使う。次の例では一時ディレクトリに指定版を取得する。既に同じ版があれば最終行にそのディレクトリを指定すればよい。

~~~sh
workspace=$(mktemp -d)
git clone https://github.com/prove2me/prove2me_workspace.git "$workspace"
git -C "$workspace" checkout --detach af64a40be3f3c4a7437e512028e4b1b14be7b5eb
lake env python3.12 -B prepare.py "$workspace"
~~~

[生成器](prepare.py)は宣言の依存先と構文位置を Lean から取得し、最初に表示する `.lake/prove2me-…` 内に次の三組を生成する。認証も外部への送信も行わない。

| ディレクトリ | 内容 |
|---|---|
| `Definitions` | 定義三組。ゲームの規則を各定理で共有する。 |
| `Theorems` | 課題用の命題五件。[提出形式](https://github.com/prove2me/prove2me_workspace/blob/af64a40be3f3c4a7437e512028e4b1b14be7b5eb/references/contribute.md)に従い、ここだけ証明欄を `by sorry` にするため警告が五件出る。 |
| `Solutions` | 五件の解答。各解答は自分の課題を読み込まず、先にある必要な補題だけを参照する。 |

別のモジュールから各組を読み込み、命題と `solution` の型が定義的に等しければ一件ごとに `OK` が出る。この検査で参照する先行補題は課題用の命題である。補題まで含む証明全体の検証には、上のビルド、公理の確認、再生を使う。
