# 問題13　黄金比と一辺の削除

[第21巡の原稿](../../research-round-21/solitaire/README.md)の検証。Lean 4.37.0-rc1 と Mathlib の版を固定した。初回は依存物の取得が必要になる。このディレクトリから次を実行する。

~~~sh
lake exe cache get
lake --fail-level=warning build
lake env lean -DwarningAsError=true EdgeLoss.lean | diff -u axioms.log -
~~~

最後の差分が空なら、[6件の依存公理の記録](axioms.log)と一致する。使うのは `propext`、`Classical.choice`、`Quot.sound` のみ。Lean の実数対数は 0 にも値を持つため、分子と分母の正値性を `ed_bits`、`class_bits`、`connected_bits` で別に確認する。

カーネルで再検査するには次を実行する。対象は `EdgeLoss` 以下の33モジュール。各モジュールが読み込んだ環境に対して、そのモジュールの宣言を再生する。Mathlib 自体を一から再検査する操作は含まない。

~~~sh
LEAN_NUM_THREADS=2 lake env lean -s65536 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" --verbose EdgeLoss
~~~

## 主定理

[Game](EdgeLoss/Game.lean) で、二つの隣り合う駒の一方が他方を飛び越えて穴に入る操作を定義した。最初の穴の位置と手順は自由で、跳べなくなった時点の駒数の最大値を使う。手前と着地点が隣り合っていてもよい。

[Main](EdgeLoss/Main.lean) の `EdgeLoss.main` は全単純グラフの同型類、`connected_main` は連結な同型類を分母に使う。いずれも削除前後が連結で、残せる最大駒数が少なくとも固定した正整数 k だけ減る辺が存在する同型類を分子にする。

$$
\log_2 \frac{\mathrm{ED}_k(n)}{i(n)} + n\log_\varphi n = O_k(n).
$$

`ed_bits` は十分大きい n で分子が正であることも証明する。[Maximum](EdgeLoss/Maximum.lean) の `maximum_theta` は同じ構成で k を ⌊n/100⌋ に増やし、可能な最大損失が Θ(n) となることを示す。原稿の定理1の三つの結論を含む。

## 典型的な形

[Shape](EdgeLoss/Shape.lean) の `shape` が原稿の定理2。`ED` に数えた同型類のうち、十分大きい n で例外の割合は $2^{-n}$ 以下となる。残りの各同型類の**全ての代表、連結性を保ち一駒でも損失を生む全ての辺**について、次が成り立つ。k 駒以上を失う辺とは別の辺でもよい。

元の盤で次数が ⌊n/100⌋ を超える点を中心とする。辺を消した盤で中心から最も遠い点を選び、そこから中心までの最短路を一本取れる。[PathShape](EdgeLoss/ShapePath.lean) には、その道と次の三つの評価が入っている。B は k だけで決められる。

- 道の長さと $\log_\varphi n$ の差の絶対値は B 以下。
- 中心の外にあって道に入らない点は B 個以下。
- 道の内点のうち、**削除前**の次数が 2 と異なる点は $3B+3$ 個以下。

さらに `shape_rate` では任意の $c>0$ を先に指定し、B を k と c に応じて取り直せば例外の割合を $2^{-cn}$ 以下にできる。これは [ED の下界](EdgeLoss/Main.lean) と [外側を持つ盤の上界](EdgeLoss/Probability.lean) の指数の差から出る。c によらず同じ B が使えるとは主張していない。

## 証明をたどる

- [Game](EdgeLoss/Game.lean) は初期穴、合法手、終局、最大残存数、連結性を保つ辺削除、非同型数を定義する。[Terminal](EdgeLoss/Terminal.lean) が終局の独立性と、損失があれば削除後の値が独立数未満になることを示す。
- [Cost](EdgeLoss/Cost.lean) は再帰の費用を黄金比のべきで抑え、予算を超えたときの深い点の個数を評価する。[Path](EdgeLoss/Path.lean) は逆向きに黄金比の負べきを使う。枝ごとに穴の個数を持つ圧縮表現で、重みの単調性と損失を示す。[Branch](EdgeLoss/Branch.lean) は[第21巡の Lean 4.36 用ソース](../../research-round-21/solitaire/Branch.lean)の局所不等式を 4.37 のモジュールとして取り込んだ。
- [Counting](EdgeLoss/Counting.lean) は同型類の数を上下から挟む。上界では、固定した頂点への近傍で残る頂点を整列する。近傍の多重集合を数えることで、原稿の Burnside による漸近同値を使わずに主項に必要な精度を確保する。[Entropy](EdgeLoss/Entropy.lean) と [Probability](EdgeLoss/Probability.lean) は疎な外部を持つ盤の数を評価する。空のカットを持つ例外も含む。
- [Gadget](EdgeLoss/Gadget.lean) は道と二組の枝の付いた盤を定義する。[Before](EdgeLoss/Before.lean) で削除前の手順を実行し、[After](EdgeLoss/After.lean) で削除後の全合法手を重みの計算に結び付ける。[Construction](EdgeLoss/Construction.lean) はこの差から、独立数を実現する連結な盤を遠端に付けると指定の損失が生じることを導く。`bridge` は削除する辺の変数名であり、グラフ論でいう橋ではない。
- [Clearance](EdgeLoss/Clearance.lean) の `reach_maximal` は密な中心、集合間の辺、外側の費用の条件から、指定した極大独立集合を終局として実現する。[Prepare](EdgeLoss/Prepare.lean) で中心の穴を先に用意し、[Play](EdgeLoss/Play.lean) で深い頂点から順に空ける。[Hamiltonian](EdgeLoss/Hamiltonian.lean) では最長閉路を延ばす議論から必要な閉路を作り、[Endgame](EdgeLoss/Endgame.lean) で駒を一つにする。最後に駒と穴を交換して逆順にたどる。
- [Dense](EdgeLoss/Dense.lean) の `loss_thin` は、損失があれば辺のないカットか疎な外部があることを示す。原稿とは定数や途中の仮定が異なる。特に集合間の辺を保証するため、互いに素な各 ⌊n/50000⌋ 点間に辺がない盤を先に例外に入れて数えている。

## 検証の範囲

原稿の定理1・2の結論を、途中の補題や定数に変更を加えて独立に形式化した。非連結の場合を扱う第6節、問題13の原問である一般の連結盤の半分下界、線形の誤差を n で割った量の収束は対象外。AI による形式化であり、人による専門査読と新規性の確認は残っている。
