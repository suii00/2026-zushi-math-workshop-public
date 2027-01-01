# 問題13　完全な自由成分と非完全な自由成分を分けて数える

2027年1月1日。[初めの穴を選べる原問](https://dwest.web.illinois.edu/regs/foolsol.html)の[指定根に関する派生](../../lean/edge-loss/Slope.md)。[対応済みの三角形](Triangle.md)では完全グラフを対象にすると親の係数を一にできる。[非完全な自由成分](FiveBoth.md)では一成分につき二局で二駒を数えられる。これを一度ずつ使うと、自由成分の種類を問わない余りが得られる。

## 1　結論

二点以上の有限単純無向連結グラフ $G$ に一点 $x$ を指定する。満杯から、相異なる三点の道に沿う通常跳躍 O（$110\to001$）、根の穴の補給 C、根での単独除去 D、隣駒との同時除去 U、隣の穴への移動 L を使う。独立配置に至るまでの C 以外の最少手数を $m$ とし、独立数 $\alpha$、被覆数 $\tau=n-\alpha$ に対して $d=m-\tau$ とする。D または U から始め、以後 O だけを使って独立にして残せる最大駒数を $F,M$ とする。U の相手は選べる。通常と分数の最大マッチング数を $\nu,\nu^*$ として
$$
 z=2\alpha-1-F-M,\quad t=\tau-\nu,\quad
 c=\tau-2t,\quad u=n-2\nu,\quad r=2(\nu^*-\nu),\quad
 \Delta=u-r.
$$
$\alpha=c+u$ であり、二手順の有料手数がそれぞれ $n-F,n-1-M$ なので $2d\le z$ である。

**定理（計算機援用）。** どの指定根でも
$$
 \boxed{3z+1+r+H\le 4\tau-5t}                                      \tag{1}
$$
が成り立つ。$H$ は第2節で定める非負の整数である。従って
$$
 \boxed{8z+1+r+H\le9\tau,\qquad17z+10+r+H+9\delta_2\le9n},           \tag{2}
$$
$$
       16d+1+r+H\le9\tau,\qquad34d+10+r+H+9\delta_2\le9n .
$$
ここで $\delta_2=\max_I(|I|-2|N(I)|)$ は空集合を含む独立集合での最大値である。[第34巡の完全マッチング成分数](../../research-round-34/root/PerfectParts.md#1強化)を $p$ とすると $H\ge p$ となるように選べる。特に分数マッチングによる利得 $r$ がそのまま加わる。

## 2　三つの評価

$|I|-|N(I)|$ を最大にする独立集合の共通部分を $T$、$S=N(T),s=|S|$ とする。[臨界独立集合の性質](../../research-round-32/matching/Stable.md#共通部分の性質)により $\Delta=|T|-s$。$\varepsilon=\delta_2-\Delta+s$ は $I=T$ を使って非負である。

[三角形の評価](Triangle.md#1結論と使う分解)の通り $G-T-S$ の最大濃度の障壁を除き、障壁の各点を相異なる隣接成分に対応させ、一点成分は全て使う。$r$ 個の自由成分のうち、完全グラフの数 $K$ を最小にする。自由な完全グラフから交互に到達する三点以上の対応先は全て完全グラフで、個数を $\beta$ とする。入口の選び直しの後、$K,\beta$ のうち五点以上の個数を順に $L_0,L_1$ とする。

$e$ は順方向の手順に用いる木で、対応した部分に障壁側から入る個数とする。$e\ge\beta+p$ としてよい。実際、完全マッチングのある連結成分には自由成分がなく、交互路の森もない。そこで[入口を保って障壁を替える構成](../../research-round-34/root/PerfectParts.md#2入口を先に決めてから障壁を替える)をこれらの成分にだけ使えば、各々の入口に一つずつ障壁側からの進入を作れる。$K,\beta,L_0,L_1$ は変わらず、三角形の評価を得た手順を作り直す必要はない。

次の三式が得られる。各式の $F,M$ の下界には別の手順を使ってよい。
$$
\begin{aligned}
 z&\le \tau+t-2K+\beta-3L_0-2L_1,\\
 z&\le 2c-s-e-2(r-K),\\
 z&\le c+r+s-1-\varepsilon .
\end{aligned}
$$
一行目は [Triangle の (1)](Triangle.md#1結論と使う分解)。二行目は同じ自由成分について [FiveBoth の (1)](FiveBoth.md#1結論) により $F+M\ge2u+s+e+2(r-K)-1$。特にこれには非完全な成分の入口と出口の制限がない。三行目は[近傍数を二倍する定理](../../research-round-34/paired/Delta.md)の $F+M\ge\alpha+\delta_2$ による。

一度ずつ加えると $s$ と $K$ が消える。
$$
                   H=e-\beta+3L_0+2L_1+\varepsilon
$$
と置けば (1) を得る。[奇閉路の評価](../../research-round-32/matching/Odd.md#1一般評価) $z\le\tau+t$ の五倍を足し、さらに $z+1+\delta_2\le\alpha$ の九倍を足して (2) が従う。$\square$

## 3　適用範囲と検算

$2d>\tau$ なら (1) から $\tau\ge5t+r+4+H$ が必要である。また $\tau+t\le4r+3+H$ なら (1) と整数性から $z\le c+r$、すなわち (P) の $F+M\ge\alpha+\Delta-1$ が従う。(2) だけでは $r+H$ が小さい場合が残る。全域での $2d\le\tau$ はここでは示していない。

[Lean 検算](CliqueBound.lean)は、前節のグラフ分解と得点の不等式を仮定する。triangle は [Triangle 第3節](Triangle.md#3重みを戻す)の組数から一行目への計算で、変数 b は $\beta$、h は $h_0$。three は三式の加算、global は (2) と $d$ の評価、sufficient は (P) の十分条件を扱う。Lean 4.37.0-rc1 で次を実行した。

~~~sh
cd lean/edge-loss
lake env lean -DwarningAsError=true ../../research-round-35/root/CliqueBound.lean
~~~

四命題とも依存公理は propext、Classical.choice、Quot.sound のみで、未証明項はない。グラフ分解、操作、有限表の閉性は Lean の対象外で、[三角形](Triangle.md#4追試)、[七点以上](LongEars.md#6追試と範囲)、[五点](FiveBoth.md#5検算と範囲)の証明と検算を使う。AI による研究であり、初出の確認、人による査読は未了である。
