# 問題13　一穴・二穴の対不等式から指定根の費用と双対価格を抑える

2026年12月28日。[REGS 2013 Problem 2](https://dwest.web.illinois.edu/regs/foolsol.html) と[ずしフェスの原問](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)には **外部での解決** があった。[avigshragai, A paired inequality for Fool’s Solitaire, v1.0.0](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/README.md) を使う。[別途行われた再検証](../../lean/solitaire-half-audit/README.md)も参照。第29巡でここに加えるのは、そこから根操作と変分式について引き出せる定理である。

## 1　下界の更新

$G$ は有限単純無向連結グラフ。点数 $n\ge2$、独立数 $\alpha$、被覆数 $\tau=n-\alpha$、最大マッチング数 $\nu$ とする。通常手 O は相異なる三点の道で駒・駒・穴を穴・穴・駒にする。初めの穴が集合 $H$ であるとき通常手だけを使い、終局の最大駒数を $f_H$ とする。最初から動けなければ零手でよい。連結で穴があれば終局は独立である。

指定根 $x$ で満杯から始め、O のほか、C（根を埋める）、D（根を空ける）、U（根と隣点をともに空ける）、L（根の駒を隣の穴に移す）を使う。独立な配置までの C 以外の最少手数を $m$、$d=m-\tau$ とする。

**定理。** 全ての根で
$$
 \boxed{2d+1\le\alpha},\qquad
 \boxed{4218d+1602\le1205n},\qquad
 \boxed{\frac72+\frac1{2410}\le\gamma\le5}.                         \tag{1}
$$
最初は Lean による一般証明。後二つには第28巡の計算機援用証明も使う。旧下界は $3+1/2410$ だった。一点なら $d=0$。従って $5\alpha\le2n+5$ の全ての盤で $5d\le n$ となる。

**証明。** 隣点 $y$ を任意に固定し、$X=f_{\{x\}},\ Y=f_{\{x,y\}},\ Z=f_{\{y\}}$ とする。外部定理 [paired_scores](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Results/Main.lean) を順序を替えて用いると
$$
                         X+Y\ge\alpha,\qquad Z+Y\ge\alpha.          \tag{2}
$$
外部定理そのものには隣接の仮定はない。こちらでは U を使うため隣接を課す。D、U、UC のいずれかで始め、残りを普通に跳べば
$$
                      m\le n-\max(X,Y+1,Z).                        \tag{3}
$$
U が二駒を一手で減らし、UC では一駒が戻る。$n=2$ では $Y=0$。最初の二項の和で (1) の第一式を得る。より正確には
$$
   g=X+Y-\alpha,\quad h=|X-Y-1|,\quad u=n-m-\max(X,Y+1)
$$
が全て非負で、$\alpha-1-2d=g+h+2u$。従って等号なら **どの** 隣点に対しても $X=Z=Y+1$、$X+Y=\alpha$ である。$Z$ は (2) の後半と (3) から決まる。

$a=2\nu-\tau$ とし、[近傍による評価](../../lean/edge-loss/NeighbourLoss.md) $d\le\nu$ と[同時に付く枝の評価](../../lean/edge-loss/ChargeSides.md) $j=1204\tau-1806d-a-397\ge0$ を使う。代入だけで
$$
      1205n-4218d-1602=1205(g+h+2u)+2(\nu-d)+j                       \tag{4}
$$
となる。$a\le12$ なら 397 を 590 に、1602 を 1795 にできる。$1/\gamma=\sup d/n$ と[五点の等号例](../../lean/edge-loss/UnicyclicSharp.md)を使えば最後の式も従う。$\square$

極限で下界に達するには、全ての辺 $xy$（$x$ は指定根）で $g,h,u=o(n)$ が一様に必要である。また $\alpha=2d+o(n),\ \nu=d+o(n),\ \tau=1808d/1205+o(n)$ が同時に必要になる。このような列の存在は示していない。

## 2　最適化する前に価格を制限する

[反復腕の変分式](../../lean/edge-loss/PriceTransfer.md)で
$$
 c=n-\text{終点の駒数},\quad p=C-D,\quad q=C+D+2L-2U,\quad
 z=\min_{\text{全手順}}(c+\eta p+\theta q)-\tau
$$
と書く。文字は回数を兼ねる。$\eta,\theta\ge0$ を任意に固定したときの下側の値が $z$ で、$\delta=\lambda-\tau=\max z$ である。主問題は $\bar p,\bar q\le0$ のもとで $\bar c$ を最小にする。最適な混合の台は三以下だが、下の三手順に固定できるとは仮定しない。

**定理。** $r=\eta-\theta,\ b=2\theta+|r|$ とすると
$$
 \boxed{2z+b\le\alpha},\qquad
 \boxed{\delta\le\lfloor\alpha/2\rfloor,\qquad 2\delta<\alpha}.      \tag{5}
$$
従って $5\delta>n$ の双対証明書を探すときは
$$
          0\le\eta,\theta,\qquad
          \max(\eta+\theta,3\theta-\eta)<\alpha-2n/5                \tag{6}
$$
に絞れる。$n$ によらない価格の上限にはならない。[両価格が発散する例](../dual/NoMove.md)がある。

**証明。** (3) の三手順に価格を付けると
$$
                  z\le\alpha-\max(X+r,Y+2\theta,Z-r).
$$
第二項と第一項または第三項を足し、(2) を用いる。切り捨てについては $Y\ge\lceil\alpha/2\rceil$ なら U だけでよい。それ以外は $X,Z\ge\lceil\alpha/2\rceil$ だから D と UC を半々に使い、両方の収支が零になる。もし $2\delta=\alpha$ なら (5) の第一式から最適価格は原点に限る。このとき [深い点からの消去](../../lean/edge-loss/ColorCost.md#2一般の上界)で最大独立集合に到達でき、$z=0$ なので矛盾する。ここでの最適価格の存在は有限線形計画の双対性による。$\square$

**奇数での等号の制限。** $\alpha=2k+1,\ k\ge1,\ \delta=k$ とする。任意の最適価格で次の二形のどちらか一方が全隣点に共通する。

* $Y\ge k+1$ となる隣点があれば $\theta=0,\ 0<\eta\le1$。すると $X\le k$ なので (2) と全ての $Y\le k+1$ から、$X=k$、全隣点で $Y=k+1$。
* 全隣点で $Y\le k$ なら $X,Z\ge k+1$。従って $X=Z=k+1$、$\eta=\theta\in(0,1/2]$、$Y=k$。

いずれも上の三手順の不等式から従う。(5) の価格付き評価は $\eta=\theta=1/2$ で (1) の第一式を含む。

**原点近くも切る。** 一つの手順の $c=\tau+i$ に対し $K=\max(0,p,(p+q)/2,q/3)$ と置く。$b\le1$ の価格多角形の頂点は $(0,0),(1,0),(1/2,1/2),(0,1/3)$ なので、任意の価格で $z\le i+Kb$。$\delta>i$ のとき最適価格で $K>0$、$b\ge(\delta-i)/K$。従って
$$
                      (2K+1)\delta\le K\alpha+i.                     \tag{7}
$$
$\delta\le i$ でも $2\delta\le\alpha$ より成立する。$i,p,q$ は任意の混合の平均に替えてもよい。最大独立集合に達する一手順で $i=0$ とできるが、必要な $K$ が大きければ改善は小さい。この証明は初手以外の任意の手順を追加して価格に制約を課す方法にもなる。

## 3　形式化と独立した有限検査

[Transfer.lean](Transfer.lean) は公開版の `LeanPractice` を直接取り込む。手元の `EdgeLoss` は異なる Lean の版なので、[Game](../../lean/edge-loss/EdgeLoss/Game.lean) の `Jump, Finish, F, le_F`、[StrictThird](../../lean/edge-loss/EdgeLoss/StrictThird.lean) の `Play, Stable, Minimal` の原文を同じ名前で使い、[検査器](verify_transfer.py)で両断片の一致を確認する。`Minimal` は独立な終点までの全費用の下界という意味なので最小費用に適用できる。`Connected` は外部証明の有限盤内の非自明な切断を辺が横切る条件である。

* `rooted` は (1) の第一式、`rigidity` はその等号での $X,Y,Z$ を示す。穴表示の一手は駒表示の `Jump` に移し、終局までの通常手数を両表示で数えた。
* `charge` は上記二つの既報の不等式を仮定して (1) の第二式を導く。組合せ的な費用の推定や変分式はこの形式化に含まない。
* `free` は外部の `solitaire_witness` を、ここで使ってきた `EdgeLoss.F` と任意の独立集合 $I$ について $|I|\le2F$ に移す。これには連結性も不要。指定穴での切り上げは主張しない。
* `bundle` は外部証明の同時帰納の五項をそのまま取り出す。[葉の一穴と二穴の等号](../half/PairedContact.md)で枝の条件にも使用する。

[公開ソースの固定版](https://github.com/avigshragai/fools-solitaire-lean/tree/944a5b489ec923bffc78b57ec8b39298c44d12b5) を別の作業ディレクトリに展開し、[再ビルド手順](../../lean/solitaire-half-audit/README.md)で `lake build LeanPractice` まで行う。Lean と Mathlib は v4.38.0-rc2。下記の `release` はそのビルド先。外部のコードや生成物は本稿に同梱しない。

~~~sh
set -e
python3.12 -B research-round-29/paired/verify_transfer.py "$release"
d=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic \
    research-round-29/paired/check_direct.cpp -o "$d/direct"
"$d/direct"
~~~

この巡の環境で別途ソースからビルドした。公開入力 140 ファイルのハッシュと `Final.lean` の出力が一致。上流ビルドには警告七件がある。抽出した定義の長さは 714 と 1,211、追加五定理は警告をエラーとした検査を通り、依存公理は全て `propext, Classical.choice, Quot.sound`。五定理を根に依存先を含めて書き出し、`leanchecker` と `leanchecker-paranoid` がともに受理した。これは外部の対不等式と独立な数学的証明を意味しない。

[原規則からの検算](check_direct.cpp)は二〜六点の全ラベル付き連結盤を生成する。通常手は占有数順、根操作は非負の二費用を使った反復緩和で別に解いた。価格 $(2\eta,2\theta)$ は $(1,1),(0,0),(2,0),(0,2),(1,3),(3,2),(8,1)$。各辺で (4) を、各価格で (5) の非厳密部分を検査した。

~~~text
graphs 27475 roots 164030 arcs 436988 rigidity 62 prices 1148210 price equality 64
~~~

[枝の費用の検査](../../lean/edge-loss/ChargeSides.md#5再現と検証範囲)も通常版で再実行し、57 段目で零状態、直接照合 95,368 件、近傍の検査 164,030 根を確認した。有限盤の列挙から一般不等式を推測して採用した箇所はない。対不等式の功績は公開元に帰する。指定根と価格に対する応用の初出は未確認。AI による導出・再検査で、人による査読は未了。$\gamma=5$ はこの評価だけでは決まらない。
