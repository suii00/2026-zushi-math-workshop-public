# 問題13　黒黒の組の本数から被覆数と点数の範囲へ

2027年1月1日。[自由に初期穴を選ぶ原問](https://dwest.web.illinois.edu/regs/foolsol.html)の[指定根での派生問題](../../lean/edge-loss/Slope.md)。被覆数を二つずつ増やして木を作り直す代わりに、黒黒の組が一本増えると最初の候補の被覆数がどれだけ増えるかを求める。

## 1　結論

$n\ge2$ 点の有限単純無向連結グラフに根を指定する。満杯から相異なる三点道の $110\to001$ で両端の隣接を許す通常跳躍 O、根での補給 C、単独除去 D、隣駒との同時除去 U、隣の穴への移動 L を許す。独立配置にするまでの C 以外の最小手数を $m$、独立数、被覆数、通常と分数のマッチング数を $\alpha,\tau,\nu,\nu^*$ とし、
$$
 d=m-\tau,\qquad t=\tau-\nu,\qquad r=2(\nu^*-\nu),\qquad
 h=t-r,\qquad c=\tau-2t
$$
と書く。[白黒の組と奇閉路の分解](WhitePairs.md)で $h$ は奇閉路に含まれない黒黒の組の本数である。

**定理。** $k\ge0$ を整数とする。全ての盤と指定根で
$$
                h\le k\quad\Longrightarrow\quad 2d\le\tau
$$
が成り立つとする。このとき、次のいずれか一方だけでも $2d\le\tau$ が成立する。
$$
           \boxed{\tau\le6k+10 \qquad\text{または}\qquad n\le12k+24.}       \tag{1}
$$
特に [黒黒の組が一本までの結果](OnePairCycles.md)から $k=1$ を使える。従って **被覆数十六以下、または三十六点以下** では中間予想が成り立つ。後者は五倍評価の主張ではない。

## 2　二つの得点をそのまま加える

D または U を初手とし、以後 O だけで独立配置に残せる最大駒数を順に $F,M$ とする。U の隣点を選んでよい。$z=2\alpha-1-F-M$ とすれば、二手順の手数は $n-F,n-1-M$ だから $2d\le z$ である。

$|I|-|N(I)|$ が最大の独立集合全体の共通部分を $T$、$S=N(T)$、$s=|S|$、$R=G-T-S$ とする。$\Delta=n-2\nu^*=|T|-s$、$\delta_2=\max_I(|I|-2|N(I)|)$ と置けば、$\varepsilon=\delta_2-\Delta+s$ は $I=T$ を使って非負である。$R$ の連結成分で完全マッチングを持つものの数を $p$ とする。

[完全な自由成分と非完全な自由成分の合成](../root/CliqueBound.md#2三つの評価)に使った三式のうち二つを使う。$R$ に障壁を取り、対応させなかった自由成分 $r$ 個のうち完全グラフの個数を $K$、障壁側から入る対応の個数を $e$ とする。$e\ge p$ としてよい。すると
$$
 \begin{aligned}
       z+s+e+2(r-K)&\le2c,\\
       z+1+\varepsilon&\le c+r+s .
 \end{aligned}                                                     \tag{2}
$$
一つ目は[非完全な自由成分で二局に計二駒を加える評価](../root/FiveBoth.md)、二つ目は[近傍数の評価](../../research-round-34/paired/Delta.md)から従う。五点までを含む最初の評価に、点数による例外はない。

$w=2d-\tau>0$ と仮定する。$h\ge k+1$ が必要である。(2) の二行を足し $z\ge\tau+w$ とすれば
$$
 \boxed{6h+5r+1+2w+e+\varepsilon+2(r-K)\le\tau.}                    \tag{3}
$$
ここで次の二つに分ける。

* $r=0$ なら $R$ に完全マッチングがある。[臨界独立集合の性質](../../research-round-32/matching/Stable.md#共通部分の性質)より $|V(R)|-2\nu(R)=r$ だからである。$h>0$ のため $R$ は空でない。従って $e\ge p\ge1$、ゆえに $\tau\ge6h+2+2w$ となる。$w=1$ なら $\tau$ は奇数なので $\tau\ge6h+5$、$w\ge2$ なら $\tau\ge6h+6$ である。
* $r\ge1$ なら $\tau\ge6h+6+2w$。同様に偶奇を使えば $\tau\ge6h+9$ である。

特に $\tau\ge6k+11$。[二つの例外以外での対不等式](../../research-round-29/half/TwinEnd.md#5例外と根付き超過への帰結)から $\alpha\ge2d+2$ を使える。実際、二点盤と四角形に一葉を付けた盤は今の被覆数に達しない。従って
$$
          n=\alpha+\tau\ge2\tau+w+2\ge12h+13\ge12k+25.
$$
これで (1) が従う。$\square$

## 3　最初の被覆数で何が残るか

$\tau=6k+11$ で $2d>\tau$ が成立したと仮定する。上の証明から
$$
       h=k+1,\quad r=0,\quad w=1,\quad \tau=6h+5,\quad d=3h+3.
$$
(2) で $z$ を $2d$ まで下げれば
$$
              2h+2+\varepsilon\le s\le2h+4-e .
$$
$p\ge1$、$e\ge p$ より $e+\varepsilon\le2$。もし $z\ge2d+1$ なら左端がさらに一増え右端が一減り、矛盾する。従って $z=2d$、すなわち初手から得る二上界はともに等号
$$
                   F=\alpha-d,\qquad M=\alpha-1-d
$$
である。$|V(R)|=2\nu+r-2s$、$\alpha(R)=c+r-s$ なので、残部の候補は次の二通りとなる。

|$s$|頂点数 $\lvert V(R)\rvert$|$\alpha(R)$|追加の必要条件|
|---|---|---|---|
|$2h+2$|$6h+6$|$2h+3$|$\varepsilon=0,\ e\le2$|
|$2h+3$|$6h+4$|$2h+2$|$p=e=1,\ \varepsilon\le1$|

従って $k=1$ の次の被覆数十七では、$d=9,\ t=2,\ \nu=15,\ n\ge37$、$(s,|V(R)|,\alpha(R))=(6,18,7),(7,16,6)$ である。ここで十八点、十六点に制限されたのは $R$ のみである。これらは違反に必要な条件であり、達成例があるとは限らない。

## 4　検算

[Lean の計算](Width.lean)では、(2) を仮定して (3) と $s$ の範囲を出す width、完全マッチングの寄与と偶奇を使う threshold、$k$ から被覆数に移す propagation、最初の被覆数での等号 first、点数の下界 size、表の二行 residual、二局の等号 noSlack を調べた。変数 i は残部の独立数、l は残部の点数である。Lean 4.37.0-rc1。リポジトリ直下から実行する。

~~~sh
cd lean/edge-loss
lake env lean -DwarningAsError=true ../../research-round-35/cover/Width.lean
~~~

七命題とも依存公理は propext、Classical.choice、Quot.sound のみ。未証明項はない。分解と (2) および黒黒の組が一本の場合の有限表の検査はこのファイルで形式化していない。AI による研究であり、人による査読と初出確認は未了である。
