# 問題13　全ての指定根で $34d+10\le9n$

2027年1月1日。[自由な一穴からの原問](https://dwest.web.illinois.edu/regs/foolsol.html)の派生である[指定根の費用](../../lean/edge-loss/Slope.md)を扱う。[接点数の制限を除いた結果](AnyPorts.md)で、[六接点までの評価](SixContacts.md)に残っていた出口数の見積もりを省ける。

## 1　定理

$n\ge2$ 点の有限単純無向連結グラフ $G$ と任意の根 $x$ を取る。全点に駒を一つずつ置く。相異なる三点の道での跳躍 O は $110\to001$。根では穴への補給 C、単独除去 D、隣駒との同時除去 U、隣の穴への移動 L も許す。独立配置までに必要な C 以外の手数の最小値を $m$ とし、独立数を $\alpha$、最小頂点被覆数を $\tau=n-\alpha$、超過を $d=m-\tau$ とする。

根だけ、または根と一つの隣点を空けた後、O だけで独立配置にして残せる最大駒数を順に $F,M$ とする。後者は隣点の選択も最大化する。次の量は二つの初手を対等に数える。
$$
 z=2\alpha-1-F-M,\qquad
 2d\le 2\min(\alpha-F,\alpha-1-M)\le z .
$$
最初は D または U の後で O だけを使うと手数がそれぞれ $n-F,n-1-M$ だからである。

**定理（計算機援用）。**
$$
 \boxed{8z+1\le9\tau,\qquad 17z+10\le9n.}                          \tag{1}
$$
従って $16d+1\le9\tau$、**$34d+10\le9n$**。この二式は初手 D または U の後に O だけを使う制約を課しても成り立つ。元の $d$ では[二例外](../../research-round-29/half/TwinEnd.md)以外で $34d+19\le9n$。$1/\gamma=\sup_{G,x}d/n$ に対して[五点例](../../lean/edge-loss/BinarySquares.md)と合わせ
$$
                         \boxed{34/9\le\gamma\le5}.
$$
前稿の $113/30$ との差は $1/90$ である。

## 2　同じ分解から得る三式

[成分の選択](Charges.md#1独立数による分類)と[木への入口の選び直し](Exchange.md#3木の入口から対応を選び直す)を一回行う。通常と分数の最大マッチング数を $\nu,\nu^*$ として
$$
 t=\tau-\nu,\quad c=2\nu-\tau,\quad u=n-2\nu,\quad r=2(\nu^*-\nu),
 \qquad\Delta=u-r,\quad \tau=c+2t,\quad\alpha=c+u .
$$
$|I|-|N(I)|$ を最大にする独立集合の共通部分を $T$、$S=N(T)$、$s=|S|$ とする。$\Delta=|T|-s$。$G-T-S$ の最大濃度の障壁 $B$ の各点を、$B$ 全体を除いてできる互いに異なる隣接因子臨界成分に対応させ、一点成分は全て使う。自由な成分（対応なし）は $r$ 個である。$e$ は対応させた組のうち $B$ の点から入る個数。

三点以上の成分 $Q$ で $\rho_Q=4\alpha(Q)-3(|Q|-1)/2\le1$ のものと、非完全五点を対象とする。自由な対象の数を最小にし、自由な対象から交互にたどれる三点以上の成分を全て取り出す。$A$ は自由な対象に二、ただし非完全五点に一を付けた和。$W$ は取り出した全成分での $\max(0,1-\rho_Q)$ の和。$\beta$ は取り出したうち対応先である個数で、入口の選び直しにより $\beta\le e$ である。自由な完全グラフの個数を $K$ と置く。全て $\rho_Q\le1$ なので $2K\le A$。

$\delta_2=\max_I(|I|-2|N(I)|)$ を空集合を含む独立集合で取り、$\varepsilon=\delta_2-\Delta+s$ とする。$I=T$ を使えば $\varepsilon\ge0$ である。

次の三式が同時に成り立つ。各式で実際に使う二局は別々でよい。
$$
 \begin{aligned}
 z&\le c+3t-A-W+2\beta,\\
 z&\le 2c-s-e-r+K,\\
 z&\le c+r+s-1-\varepsilon .                                     \tag{2}
 \end{aligned}
$$

* 第一式は[対応先の五点を全て使う評価](../paired/FanPort.md#4全体の表へ戻す)を、二局の平均に丸める直前で使う。[途中得点 (6)](../counter/Port.md#4木の型と得点) の記号で $2w+4(g_1+g_2-2(h_0+a+\beta))\ge-4$ かつ $g_1+g_2\le F+M$。整理すると $2z\le w+4(\alpha-h_0-a-\beta)$。よって同稿 (7) から (9) までで $4d$ を $2z$ に替えられる。非完全五点の全数を使い $Y=0$ とする。
* 第二式は[任意の出口数に対する印](AnyPorts.md)から $F+M\ge2u+s+e+(r-K)-1$ を使う。ここで全ての自由成分を完全か否かだけで分けた。
* 第三式は[近傍数の係数二の定理](../paired/Delta.md)の $F+M\ge\alpha+\delta_2$。特に $z+1\le\alpha$ である。

## 3　重みと余り

(2) を上から一、二、二倍して加えると $s,r$ が消え、
$$
 5z+2+H\le7c+3t,\qquad H=A-2K+W+2(e-\beta)+2\varepsilon\ge0 .      \tag{3}
$$
一方、[奇閉路の定理 (1)](../../research-round-32/matching/Odd.md) より $z\le c+3t$。十一倍して (3) に加えると
$$
              16z+2+H\le18(c+2t)=18\tau .
$$
二で割り、$z+1\le\alpha$ の九倍も使えば (1) を得る。$2d+2\le\alpha$ のときは $16d+1\le9\tau$ にその九倍を加える。$\square$

また $(\mathrm P):F+M\ge\alpha+\Delta-1$ は $z\le c+r$ と同値である。(3) と整数性から $2c+3t-5r\le6+H$ なら (P) が従う。一般の (P) には届いていない。

## 4　追試

[Lean の検証](AnyBound.lean)は (2) を含む不等式を仮定した整数の恒等式と合成を扱う。第2節のグラフ分解、二局の手順、有限表の帰納は上の各リンク先の証明と検算に依存する。Lean 4.37.0-rc1 でリポジトリ直下から実行する。

~~~sh
python3.12 -B research-round-34/root/check_any_ports.py
cd lean/edge-loss
lake env lean -DwarningAsError=true ../../research-round-34/root/AnyBound.lean
~~~

前者の末尾は `verified all splits and the nine vertices`。後者の `account` と `bound` の依存公理は `propext`、`Classical.choice`、`Quot.sound` で未証明項はない。
