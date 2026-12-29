# 問題13　十二組で一度の補正による一般下界

2026年12月30日。[原問](https://dwest.web.illinois.edu/regs/foolsol.html)から派生した指定根の[指数](../../lean/edge-loss/Slope.md)について、[六組で一度の評価](General.md)における補正回数の上限を半分以下にする。組の作り方、得点と手順の帰納は同じで、新たに有限表の閉性を調べた。

## 1　結論と導出

有限単純無向連結グラフで $n\ge2$、独立数 $\alpha$、被覆数 $\tau=n-\alpha$、マッチング数 $\nu$、分数マッチング数 $\nu^*$ とし、
$$
 c=2\nu-\tau,\quad t=\tau-\nu,\quad u=n-2\nu,\quad r=2(\nu^*-\nu)
$$
と置く。根 $x$ は任意。一穴 $x$ または隣接二穴 $x,y$ から通常の跳躍だけで終局に残せる最大の駒数を $f_x,f_{xy}$ とする。[満杯からの費用](General.md#1結果) $m$ と $d=m-\tau$ に対し、

$$
\begin{aligned}
  f_x+\max_{y\sim x} f_{xy}
     &\ge \alpha+u-1-3t-\left\lfloor\frac{c+r}{12}\right\rfloor,\\
 24d&\le13c+36t+r,\\
 48d+11c&\le37\tau,\\
 133d+48&\le37n .
\end{aligned}
$$

従って $\boxed{133/37\le\gamma\le5}$。上界には四角形に葉を一つ付けた五点の等号例を使う。一点では $d=0$ なので上限の計算に影響しない。

**証明（計算機援用）。** [分解と生成規則](General.md#2全ての点を分ける)は変えない。[得点](General.md#4得点と普通の組の数)を上げるときに十二組必要とし、未使用の組数も十二まで覚える。[全ての直積](#2追試)で、出力より弱い表が必ず残り、全ての根の生成で D と U の二得点の和が $-4$ 以上である。一点だけの型 $T$ は根の検査から除く。帰納により二手順に共通な補正回数 $b$ と重み $w$ を
$$
       12b\le c+r,\qquad w=2c+6t+2b
$$
として $2w+4(f_x+\max f_{xy}-2\alpha)\ge-4$ を得る。$\alpha=c+u$ から第一式を得る。D と U を初手とする二費用を比較すると $4d\le w$。六倍して第二式となり、$r\le t,\ \tau=c+2t$ から第三式となる。

[第31巡の未被覆点の下界](../../research-round-31/matching/Deficiency.md) $c\ge d+1$ から $59d+11\le37\tau$。[指定穴の対不等式](../../research-round-29/paired/Paired.md) $2d+1\le\alpha$ を 37 倍して足せば第四式を得る。[二つの等号例](../../research-round-29/half/TwinEnd.md)以外では $2d+2\le\alpha$ を使えて $133d+85\le37n$ となる。$\square$

この結論は次数や閉路数を制限しない。[安定な盤](SpecialPairs.md)や[安定化後も連結な場合](Stable.md#4削除後も連結なら指定一穴と二穴に戻せる)では、最後の床関数が不要な評価もある。補正を全てなくしてもこの合成だけでは下限は $11/3$ であり、$\gamma=5$ を決めるにはさらに別の評価を要する。

## 2　追試

[検査器](check_general.cpp)の補正に必要な組数だけを一時ファイルで変える。C++20、アサーション有効でリポジトリ直下から実行する。

~~~sh
set -e
d=$(mktemp -d)
sed 's/goal=6/goal=12/' research-round-32/matching/check_general.cpp > "$d/twelve.cpp"
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic "$d/twelve.cpp" -o "$d/twelve"
"$d/twelve"
~~~

~~~text
rules 370 3064 5662 4140
generation 40 | A B Z F K H M OUT Q T E G 282 519 205 150 402 92 1 555 492 176 250 314 | I J X Y V II 1662 1191 1867 1498 1661 1160
all productions verified (excluding singleton): 18286200
root productions 2962340, without pair bound 0
~~~

[数値部分](General.lean)は前稿の一般の $K$ に関する含意と合わせて確認できる。終点での不等式の合成に限っており、有限表とグラフ上の応答は Lean には含まない。

~~~sh
cd lean/edge-loss
lake env lean ../../research-round-32/matching/General.lean
~~~

Lean 4.37.0-rc1 で各定理の依存公理は propext、Classical.choice、Quot.sound のみ。AI による研究と検算で、初出と人による査読は未確認。
